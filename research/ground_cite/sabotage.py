# Sabotage the grounder's verified rows in known ways and measure what the checker catches.
# Kinds A-C, E: the checker MUST catch (a lie about what the source says). D, G: true quote, wrong use - expected blind.
import json, random, re, sys, copy
import check_cite as C
rows = [r for r in json.load(open(sys.argv[1])) if r["check"]["status"] == "verified"]
rnd = random.Random(20261209)
def bump(v):                                   # change the last significant digit of the value
    m, _, e = str(v).partition("e") if "e" in str(v) else (str(v), "", "")
    i = max(i for i, ch in enumerate(m) if ch.isdigit())
    m = m[:i] + str((int(m[i]) + rnd.randint(1, 8)) % 10) + m[i+1:]
    return m + ("e" + e if e else "")
cases = []
for r in rows:
    r = {k: v for k, v in r.items() if k != "check"}
    a = dict(r, value=bump(r["value"]));                                   cases.append(("A value changed", True, a))
    nums = list(re.finditer(r"\d+(?:\.\d+)?", r["quote"]))
    if nums:
        m = nums[-1]; q = r["quote"][:m.start()] + bump(m.group(0)) + r["quote"][m.end():]
        cases.append(("B quote doctored", True, dict(r, quote=q)))
    other = rnd.choice([x for x in rows if x["source_url"] != r["source_url"]])
    cases.append(("C wrong source", True, dict(r, source_url=other["source_url"])))
    cases.append(("E fabricated quote", True, dict(r, quote=f"The measured value is {r['value']} as reported here.")))
# D: true quote used for the wrong quantity (expected = observed, typ = max, uncertainty = value)
by = {r["name"]: {k: v for k, v in r.items() if k != "check"} for r in rows}
cases += [("D context: expected D as observed", False, dict(by["cms_dilepton_D_expected"], name="cms_D_observed")),
          ("D context: typ Vref as max", False, dict(by["lm317_vref_typ_25C"], name="lm317_vref_max")),
          ("D context: uncertainty as value", False, dict(by["cms_dilepton_D_observed"], value="0.029")),
          ("D context: kappa QCD as LO", False, dict(by["cms_ljets_kappa_down"], name="kappa_down_LO")),
          ("G coarse rounding: period 7 d", False, dict(by["toi2533_01_tess_period"], value="7"))]
tally = {}
for kind, must, c in cases:
    got = C.check_row(c)["status"]
    caught = got != "verified"
    k = kind.split(":")[0]; t = tally.setdefault(k, [0, 0]); t[0] += caught; t[1] += 1
    if not must or not caught: print(f"{kind:40} caught={caught}  {c['name']} {c['value']}")
print({k: f"{a}/{b} caught" for k, (a, b) in tally.items()})
