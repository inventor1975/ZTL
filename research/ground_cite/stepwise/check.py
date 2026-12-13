#!/usr/bin/env python3
"""Pass 4 of the stepwise grounding (PASSES.md): mechanical checks, NO verdict.

    check.py <work dir with atoms.json, links.json, values.json> <text file>

Prints every problem, or READY; on READY writes docs.json (the assembled ZFL documents) for the judge pass.
It calls zfl.validate (the judge's own reader: does it accept the document) and never zfl.run.
"""
import json, pathlib, re, sys
ZTL = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ZTL))
import zfl  # noqa: E402

def norm(s):
    s = s.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    s = s.replace("—", "-").replace("–", "-")
    s = re.sub(r"[*_`#>]", "", s.lower())
    return re.sub(r"\s+", " ", s).strip()

def quoted(q, text):
    """Every piece between '...' occurs in the text, in order."""
    if not isinstance(q, str) or not q.strip():
        return False
    pos = 0
    for piece in [norm(p) for p in re.split(r"\.\.\.|…", q) if p.strip()]:
        i = text.find(piece, pos)
        if i < 0:
            return False
        pos = i + len(piece)
    return True

def slug(s):
    """A ZFL ground is one word (it names a document); the quote itself stays in atoms/values.json."""
    return (re.sub(r"[^a-z0-9]+", "-", norm(s)).strip("-") or "text")[:60]

NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

def key(d):
    return (d.get("question", ""), d.get("reading", "") or "")

def main(work, textfile):
    work = pathlib.Path(work)
    text = norm(pathlib.Path(textfile).read_text(encoding="utf-8"))
    probs, docs = [], []
    try:
        A = json.loads((work / "atoms.json").read_text())
        L = {key(d): d for d in json.loads((work / "links.json").read_text())}
        V = {key(d): d for d in json.loads((work / "values.json").read_text())}
    except Exception as e:
        print(f"PROBLEM: a pass file is missing or not JSON: {e}"); return 1
    for d in A:
        k, where = key(d), f"[{d.get('question','?')[:50]}{' / ' + d['reading'][:30] if d.get('reading') else ''}]"
        l, v = L.get(k), V.get(k)
        if l is None: probs.append(f"{where} no links.json entry with the same question/reading")
        if v is None: probs.append(f"{where} no values.json entry with the same question/reading (use an empty list)")
        l, v = l or {}, v or {}
        atoms = {a.get("name"): a for a in d.get("atoms", [])}
        defined = {x.get("name"): x for x in l.get("defined", [])}
        for a in d.get("atoms", []):
            if not quoted(a.get("quote"), text): probs.append(f"{where} atom {a.get('name')}: quote not in the text")
        for x in l.get("defined", []):
            if not quoted(x.get("quote"), text): probs.append(f"{where} defined {x.get('name')}: quote not in the text")
        names = set(atoms) | set(defined)
        def known(formula, what):
            for n in NAME.findall(formula or ""):
                if n not in names: probs.append(f"{where} {what}: unknown name {n!r}")
        for x in l.get("defined", []):
            known(x.get("formula"), f"defined {x.get('name')}")
        c = l.get("claim") or {}
        if not c.get("formula"): probs.append(f"{where} no claim formula")
        known(c.get("formula"), "claim")
        if c and not quoted(c.get("quote"), text): probs.append(f"{where} claim: quote not in the text")
        laws = []
        for x in l.get("laws", []) or []:
            known(x.get("formula"), "law")
            if not quoted(x.get("quote"), text): probs.append(f"{where} law {x.get('formula')}: quote not in the text")
            if x.get("given_by") not in ("setup", "told"): probs.append(f"{where} law {x.get('formula')}: given_by must be setup or told")
            laws.append({"formula": x.get("formula", ""), "status": "verified" if x.get("given_by") == "setup" else "unverified",
                         "ground": "setup" if x.get("given_by") == "setup" else "told"})
        vals = {x.get("name"): x for x in v.get("values", [])}
        # run 1 (2026-12-13): both models put "x is exactly one of a, b" under `laws`, which the verdict never reads.
        if laws and not any(x.get("degree") not in (None, "") for x in vals.values()):
            probs.append(f"{where} `laws` is read only for degrees, and no atom here has a degree: write each law as "
                         f"a defined row (see pass 2)")
        for n, x in vals.items():
            if n not in atoms: probs.append(f"{where} value for {n!r}: not a pass-1 atom")
            if n in defined: probs.append(f"{where} value for {n!r}: it is defined in pass 2, a defined row takes no value")
            if x.get("status") not in ("verified", "refuted", "unverified"): probs.append(f"{where} value {n}: status must be verified/refuted/unverified")
            if not quoted(x.get("quote"), text): probs.append(f"{where} value {n}: quote not in the text")
        rows = []
        for n, a in atoms.items():
            if n in defined: continue
            x = vals.get(n, {})
            st = x.get("status", "unverified")
            r = {"name": n, "means": a.get("means", ""), "status": st,
                 "ground": slug(x.get("check") or "text") if x else "not-settled-in-text"}
            for f in ("degree", "value"):
                if x.get(f) not in (None, ""): r[f] = str(x[f])
            rows.append(r)
        for n, x in defined.items():
            rows.append({"name": n, "means": x.get("means", ""), "status": "defined", "ground": x.get("formula", "")})
        doc = {"rows": rows, "claim": c.get("formula", "")}
        if laws: doc["laws"] = laws
        for i in zfl.validate(doc):
            if i.get("level") == "error": probs.append(f"{where} the judge cannot read it: {i['code']} at {i['where']}: {i['hint']}")
        docs.append({"question": d.get("question"), "reading": d.get("reading"), "doc": doc})
    if probs:
        print("\n".join("PROBLEM: " + p for p in probs)); return 1
    (work / "docs.json").write_text(json.dumps(docs, ensure_ascii=False, indent=1))
    print(f"READY: {len(docs)} document(s) -> {work / 'docs.json'}"); return 0

if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:3]))
