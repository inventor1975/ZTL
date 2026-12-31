# -*- coding: utf-8 -*-
"""THE CAP ON REPEATED ATOMS IS ON THE FORM, NOT THE COUNT (2026-11-30, the curator: «определённые операторы подряд —
да, не более 10 атомов, но в целом и 1000 работает»).

zfl refused every claim with more than 10 repeated plain atoms (MAX_ATOMS). It refuses none on that ground now: within
MAX_SHARED (10) atoms meeting at one node of the formula the judge reads (`zreach.width`) the judge decides exactly; past
it, its search (zcdcl) decides with checked evidence or says UNSEARCHED (zfl passes ZFL_SEARCH_CONFLICTS).
Past the count the judge decides CLASSICALLY TRUE through `zreach` (lean/ZReach.lean, zero axioms) and the grade gets the
budget of the old count (an over-budget bit takes the exact pass `zreach` or refuses aloud). At or under the count
nothing changed: the old exact paths, no budget.

  1. the shapes: conjunctions of 100 (x -> x) and of 20 closed implications pass and are decided; "xor of n <-> xor of
     n" (every atom meets at the root) is refused for n = 11, decided for n = 10
  2. agreement: on random claims with 11-16 repeated atoms and width <= 10, verdict and disposition equal those of the
     exact old path (`_EXACT_REPEATED` lifted: zread.stable over all 2^r completions, the grade with no budget); a
     grade differs only by an honest refusal (undetermined / sound-or-better)
  3. cost: the worst accepted document of the random pool stays under a second
  4. a direct call of the judge past zreach's cap says UNSEARCHED (the curator's «да», 2026-11-30): OPEN and ON CREDIT
     are statements about the completions, and they were not searched
MEASURED 2026-11-30 before this test was written: 215,636 such claims, 0 differing dispositions or verdicts, 223 grades
refused, 0 wrong; worst zfl.run of 187k random formulas <= 2000 characters at MAX_SHARED 10: 0.86 s (12: 3.6 s)."""
import random
import re
import sys
import time
from collections import Counter

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import zfl          # noqa: E402
import zreach       # noqa: E402
import ztljudge     # noqa: E402
from ztljudge import formalize   # noqa: E402

FAILS = []


def check(ok, what):
    print(("  ok   " if ok else "  FAIL ") + what)
    if not ok:
        FAILS.append(what)


def doc(claim, names):
    return {"claim": claim, "rows": [{"name": a, "means": a, "status": "unverified"} for a in names]}


def disp(r):
    return (r.get("report") or {}).get("judge", {}).get("disposition") if r.get("ok") else None


def codes(r):
    return [i["code"] for i in r["issues"] if i["level"] == "error"]


print("### 1. the shapes")
x = [f"x{i}" for i in range(100)]
r = zfl.run(doc(" & ".join(f"({a} -> {a})" for a in x[:60]), x[:60]))
check(disp(r) == "UNEARNED, CLASSICALLY TRUE", f"60 conjuncts (x -> x), all dirty: UNEARNED, CLASSICALLY TRUE ({disp(r)}, {codes(r)})")
r = zfl.run(doc(" & ".join(f"({x[i]} -> {x[(i + 1) % 20]})" for i in range(20)), x[:20]))
check(disp(r) == "OPEN", f"closed chain of 20 implications: OPEN ({disp(r)}, {codes(r)})")
# since the same afternoon zfl admits past the form (the curator: «пускай через zfl шире формы»): xor of 11 is decided
# exactly (zreach's own cap is 12), xor of 30 is searched within ZFL_SEARCH_CONFLICTS and stays UNSEARCHED (parity),
# ~PHP(6,5) (width 30) is decided by the search with a checked certificate
for n, want in ((10, "UNEARNED, CLASSICALLY TRUE"), (11, "UNEARNED, CLASSICALLY TRUE"), (30, "UNSEARCHED")):
    r = zfl.run(doc("(" + " ^ ".join(x[:n]) + ") <-> (" + " ^ ".join(reversed(x[:n])) + ")", x[:n]))
    check(disp(r) == want, f"xor of {n} <-> xor of {n} (width {n}): {disp(r)} {codes(r)}, want {want}")
P, H = 6, 5
pv = [f"p{i}_{j}" for i in range(P) for j in range(H)]
php = "~(" + " & ".join(["(" + " | ".join(f"p{i}_{j}" for j in range(H)) + ")" for i in range(P)] +
                        [f"~(p{i}_{j} & p{k}_{j})" for j in range(H) for i in range(P) for k in range(i + 1, P)]) + ")"
r = zfl.run(doc(php, pv))
check(disp(r) == "UNEARNED, CLASSICALLY TRUE", f"~PHP(6,5), width {zreach.width(formalize(php))}: {disp(r)} {codes(r)} (our search, a checked certificate)")
check(zreach.width(formalize(" & ".join(f"({a} -> {a})" for a in x))) == 1, "zreach.width of 100 conjuncts (x -> x) is 1")

print("### 2. agreement with the exact old path")
OPS = [" & ", " | ", " -> ", " <-> ", " ^ "]


def gen(rg, atoms, depth):
    if depth == 0 or rg.random() < 0.25:
        a = rg.choice(atoms)
        return ("~" + a) if rg.random() < 0.3 else a
    return "(" + gen(rg, atoms, depth - 1) + rg.choice(OPS) + gen(rg, atoms, depth - 1) + ")"


WEAK = {("hereditary", "sound-or-better"), ("sound", "sound-or-better"), ("hereditary", "undetermined"),
        ("sound", "undetermined"), ("until-verification", "undetermined")}
rg = random.Random(20261130)
n = diff = wrong = weak = 0
while n < 1500:
    atoms = [f"x{i}" for i in range(rg.choice([12, 14, 16]))]
    f = gen(rg, atoms, rg.choice([6, 7]))
    cnt = Counter(re.findall(r"x\d+", f))
    if not (10 < sum(1 for a in cnt if cnt[a] > 1) <= 16) or zreach.width(formalize(f)) > zfl.MAX_SHARED:
        continue
    mk = {a: ("Z" if rg.random() < 0.8 else rg.choice("TF")) for a in cnt}
    new = ztljudge.judge(f, mk)
    ztljudge._EXACT_REPEATED = 10 ** 6
    try:
        old = ztljudge.judge(f, mk)
    finally:
        ztljudge._EXACT_REPEATED = 10
    n += 1
    if (new["disposition"], new["verdict"]) != (old["disposition"], old["verdict"]):
        diff += 1
    if new.get("grade") != old.get("grade"):
        if (old.get("grade"), new.get("grade")) in WEAK:
            weak += 1
        else:
            wrong += 1
check(diff == 0, f"{n} random claims, 11-16 repeated atoms: disposition and verdict as the exact path ({diff} differ)")
check(wrong == 0, f"the grade as the exact path or an honest refusal ({weak} refused, {wrong} wrong)")

print("### 3. cost")
rg = random.Random(5)
worst, tried = 0.0, 0
t_end = time.time() + 60
while time.time() < t_end:
    k = rg.choice([12, 16, 24, 40, 60])
    atoms = [f"x{i}" for i in range(k)]
    f = gen(rg, atoms, rg.choice([6, 7, 8, 9]))
    if len(f) > zfl.MAX_FORMULA_CHARS:
        continue
    t = time.process_time()            # CPU time of this process: run_all runs 20-30 stands at once, wall time lies
    zfl.run(doc(f, atoms))
    worst = max(worst, time.process_time() - t)
    tried += 1
check(worst < 2.0, f"worst zfl.run over {tried} random documents: {worst:.2f} s CPU (< 2 s; 0.86 s wall on a quiet machine)")

print("### 4. past zreach's cap, a direct call of the judge says UNSEARCHED, not OPEN / ON CREDIT")
# since zcdcl (the same day) width 14 is decided with evidence (test_zcdcl.py); xor of 40 is past our searcher too
y = [f"y{i}" for i in range(40)]
for f, truth in (("(" + " ^ ".join(y) + ") <-> (" + " ^ ".join(reversed(y)) + ")", "UNEARNED, CLASSICALLY TRUE"),
                 ("(" + " ^ ".join(y) + ") <-> ~(" + " ^ ".join(reversed(y)) + ")", "UNEARNED, CLASSICALLY FALSE")):
    r = ztljudge.judge(f, {a: "Z" for a in y})
    check(r["disposition"] == "UNSEARCHED", f"width 40, really {truth}: {r['disposition']} (was ON CREDIT / OPEN)")

if FAILS:
    print(f"FORM CAP RED: {len(FAILS)} failed")
    sys.exit(1)
print("FORM CAP GREEN")
