# Citation-checked ground (the curator, 2026-12-09: "make the grounder attach links to confirmed data").
# The grounder (any AI) proposes ZFL rows, each with  source_url + a VERBATIM quote that contains the value.
# This checker is the deterministic half: it fetches the source itself (allow-listed domains only), extracts its text,
# and marks a row VERIFIED only when (1) the quote occurs in the source verbatim (after a fixed normalisation of
# whitespace, dashes, minus signs and Unicode compatibility forms) and (2) the row's value is one of the numbers in that
# quote. Anything else stays UNVERIFIED with the reason - and ZFL then reads it ON CREDIT.
# What it CANNOT see (said before the measurement): a true quote applied out of its context (conditions, typ vs max).
import hashlib, html, json, os, re, subprocess, sys, unicodedata, urllib.parse, urllib.request
from decimal import Decimal, InvalidOperation
from html.parser import HTMLParser

ALLOW = ("ti.com", "analog.com", "onsemi.com", "microchip.com", "st.com", "nxp.com", "olimex.com",
         "hepdata.net", "arxiv.org", "doi.org", "nist.gov", "esa.int", "gea.esac.esa.int", "exoplanetarchive.ipac.caltech.edu",
         "ipac.caltech.edu", "cds.unistra.fr", "iopscience.iop.org", "aanda.org", "academic.oup.com", "nature.com",
         "pdg.lbl.gov", "iau.org", "bipm.org", "aps.org", "journals.aps.org")
CACHE = os.environ.get("CITE_CACHE", "/media/vitaly/HDD_6000GB/Projects/ground_cite/cache")

def allowed(url):
    h = urllib.parse.urlparse(url).hostname or ""
    return any(h == d or h.endswith("." + d) for d in ALLOW)

class _Text(HTMLParser):
    def __init__(self):
        super().__init__(); self.out = []; self.skip = 0
    def handle_starttag(self, t, a):
        if t in ("script", "style", "noscript", "annotation", "annotation-xml"): self.skip += 1
        if t in ("br", "p", "div", "tr", "li", "td", "th", "h1", "h2", "h3", "h4", "table", "sup", "sub", "span", "math", "mi", "mn", "mo"):
            self.out.append(" ")
    def handle_endtag(self, t):
        if t in ("script", "style", "noscript", "annotation", "annotation-xml") and self.skip: self.skip -= 1
    def handle_data(self, d):
        if not self.skip: self.out.append(d)

def fetch(url):
    """-> (text, sha256 of the raw bytes, kind). Cached by URL."""
    os.makedirs(CACHE, exist_ok=True)
    key = hashlib.sha256(url.encode()).hexdigest()[:24]
    raw_p = f"{CACHE}/{key}.raw"
    if not os.path.exists(raw_p):
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (citation-check research client)"})
        with urllib.request.urlopen(req, timeout=60) as r:
            open(raw_p, "wb").write(r.read())
    raw = open(raw_p, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    if raw[:5] == b"%PDF-":
        # three extractions, the quote may sit in any: reading order scrambles table rows ("50 100 uA" left its label,
        # 2026-12-09, TI LM317), -layout keeps a table row on one line, -raw keeps the content stream's order
        txt = "\n\f\n".join(subprocess.run(["pdftotext", *f, raw_p, "-"], capture_output=True, text=True).stdout
                             for f in ([], ["-layout"], ["-raw"]))
        kind = "pdf"
    else:
        s = raw.decode("utf-8", "replace")
        if "<html" in s[:2000].lower() or "<!doctype html" in s[:2000].lower():
            p = _Text(); p.feed(s); txt = html.unescape("".join(p.out)); kind = "html"
        else:
            txt, kind = s, "text"
    return txt, sha, kind

def squash(s):
    """The form quotes are MATCHED in: norm() minus all whitespace, zero-width characters and '^' (a superscript the
    source renders as raised text, a quoter types as ^). Characters, digits and their order must still agree."""
    return re.sub(r"[\s\u200b\u200c\u200d\u2060^]", "", norm(s))

def norm(s):
    s = unicodedata.normalize("NFKC", s)
    s = s.replace("−", "-").replace("–", "-").replace("—", "-").replace("‐", "-").replace("‑", "-")
    s = s.replace(" ", " ").replace(" ", " ").replace(" ", " ").replace("­", "")
    s = re.sub(r"-\s*\n\s*", "-", s)                  # a hyphen broken across a PDF line
    s = re.sub(r"\s+", " ", s)
    return s.strip()

_NUM = re.compile(r"[-+]?\d{1,3}(?: \d{3})+(?:\.\d+)?|[-+]?\d*\.?\d+(?:\s*[x×]\s*10\s*\^?\s*[-+]?\d+|[eE][-+]?\d+)?")

def numbers(s):
    out = set()
    for m in _NUM.finditer(norm(s)):
        t = m.group(0).replace(" ", "")
        mm = re.match(r"^([-+]?\d*\.?\d+)[x×]10\^?([-+]?\d+)$", t)
        try:
            out.add(Decimal(mm.group(1)) * (Decimal(10) ** int(mm.group(2))) if mm else Decimal(t))
        except InvalidOperation:
            pass
        if t.startswith("-"):
            try: out.add(Decimal(t[1:]))           # "-0.480" also offers 0.480 (a sign the row may carry apart)
            except InvalidOperation: pass
    # metrology style "1.380 649 x 10^-23" (NIST): digit groups joined, '10' followed by its raised exponent
    g = re.sub(r"(?<=\d) (?=\d)", "", norm(s).replace("^", ""))
    for m in re.finditer(r"([-+]?\d*\.?\d+)\s*[x×]\s*10\s*([-+]?\d+)", g):
        out.add(Decimal(m.group(1)) * (Decimal(10) ** int(m.group(2))))
        out.add(Decimal(m.group(1)))
    # a space is ambiguous: "299 792 458" is one number, "50 100" (a table row: typ, max) two - both readings offered
    for m in re.finditer(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?", norm(s)):
        try:
            out.add(Decimal(m.group(0))); out.add(abs(Decimal(m.group(0))))
        except InvalidOperation:
            pass
    return out

def check_row(row):
    """row: {name, value, source_url, quote, ...} -> dict(status, why, sha256)."""
    url, quote, val = row.get("source_url", ""), row.get("quote", ""), row.get("value", "")
    if not url or not quote:
        return {"status": "unverified", "why": "no source_url or no quote"}
    if not allowed(url):
        return {"status": "unverified", "why": f"source not on the allow-list: {urllib.parse.urlparse(url).hostname}"}
    try:
        txt, sha, kind = fetch(url)
    except Exception as e:
        return {"status": "unverified", "why": f"source not fetched: {type(e).__name__}: {str(e)[:120]}"}
    nt, nq = squash(txt), squash(quote)
    if not nq or (nq not in nt and nq.lower() not in nt.lower()):
        return {"status": "unverified", "why": f"quote not found verbatim in the source ({kind}, {len(nt)} chars)", "sha256": sha}
    vals = []
    for part in re.findall(r"[-+]?[\d.]+(?:[eE][-+]?\d+)?", str(val)):
        try: vals.append(Decimal(part))
        except InvalidOperation: pass
    qn = numbers(quote)
    def rounds_to(v):
        e = v.as_tuple().exponent
        return next((q for q in qn if q.as_tuple().exponent < e and q.quantize(Decimal(1).scaleb(e)) == v), None)
    missing, rounded = [], []
    for v in vals:
        if v in qn or -v in qn: continue
        q = rounds_to(v) or rounds_to(-v)
        (rounded.append(f"{v} = {q} rounded") if q is not None else missing.append(str(v)))
    if not vals or missing:
        return {"status": "unverified", "why": f"value {val} not among the quote's numbers {sorted(map(str, qn))[:12]}", "sha256": sha}
    return {"status": "verified", "why": f"quote found in the source ({kind}); value in the quote" + (f" ({'; '.join(rounded)})" if rounded else ""), "sha256": sha}

if __name__ == "__main__":
    rows = json.load(open(sys.argv[1]))
    out = []
    for r in rows:
        c = check_row(r)
        out.append(dict(r, check=c))
        print(f"{c['status']:10} {r.get('name','?'):28} {str(r.get('value'))[:22]:22} {c['why'][:110]}")
    json.dump(out, open(sys.argv[2], "w"), indent=1, ensure_ascii=False)
    print("verified", sum(1 for x in out if x["check"]["status"] == "verified"), "of", len(out))
