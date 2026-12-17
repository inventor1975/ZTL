# -*- coding: utf-8 -*-
"""test_znumjoint — comparisons that share quantities, read together (draft 2026-12-17; written with AI).
Both sides of every bracket, the checker tested apart from the search, and two sabotages.
Run where znumjudge.py (with the hook), znumjoint.py and the ZTL kernel are importable."""
import random, sys
from fractions import Fraction as Fr
from itertools import product
import znumjoint as Z
import znumjudge as J
import zfl

N = [0]
def ok(cond, what):
    N[0] += 1
    if not cond:
        print(f"FAIL {N[0]}: {what}"); sys.exit(1)

BOX = "dA=[0,10] earned:d, dB=[0,10] earned:d, dC=[0,10] earned:d"
CREDIT = "dA=[0,10] credit, dB=[0,10] credit, dC=[0,10] credit"
def sheet(claim, s=BOX):
    q, m = J.parse_quantities(s)
    return J.judge_sheet_claim(claim, q, m)
def disp(claim, s=BOX):
    r = sheet(claim, s); return r["disposition"], r["polarity"], r["core"]["verdict"]

# 1. THE CHECKER, apart from any search: rows are (const, {x: coef}, strict) for  const + sum coef*x  < / <= 0
a_lt_b, b_lt_a = (Fr(0), {"a": Fr(1), "b": Fr(-1)}, True), (Fr(0), {"a": Fr(-1), "b": Fr(1)}, True)
a_le_b, b_le_a = (Fr(0), {"a": Fr(1), "b": Fr(-1)}, False), (Fr(0), {"a": Fr(-1), "b": Fr(1)}, False)
ok(Z.check([a_lt_b, b_lt_a], [Fr(1), Fr(1)]), "a < b and b < a: the two add to 0 < 0")
ok(not Z.check([a_le_b, b_le_a], [Fr(1), Fr(1)]), "a <= b and b <= a add to 0 <= 0: no contradiction (a = b)")
ok(Z.check([a_le_b, b_lt_a], [Fr(1), Fr(1)]), "one strict sign is enough")
ok(not Z.check([a_lt_b, b_lt_a], [Fr(1), Fr(2)]), "multipliers that do not cancel a quantity are refused")
ok(not Z.check([a_lt_b, b_lt_a], [Fr(-1), Fr(-1)]), "a negative multiplier is refused")
ok(not Z.check([a_lt_b, b_lt_a], [Fr(0), Fr(0)]), "all zero: nothing is said, refused")
ok(not Z.check([a_lt_b, b_lt_a], [Fr(1)]), "one multiplier a row")
ok(not Z.check([a_lt_b, b_lt_a], [1, 1]), "multipliers are exact fractions, nothing else")
ok(Z.check([(Fr(3), {}, False)], [Fr(1)]) and not Z.check([(Fr(-3), {}, False)], [Fr(1)]) and not Z.check([(Fr(0), {}, False)], [Fr(1)]),
   "a constant row: 3 <= 0 is a contradiction, -3 <= 0 and 0 <= 0 are not")

# 2. THE SEARCH AGAINST BRUTE FORCE: random small systems over a grid of points. Sound both ways on the grid:
#    a certificate -> no grid point satisfies the system; a grid point that satisfies it -> no certificate
random.seed(20261217); found = 0; none = 0
GRID = [Fr(i, 2) for i in range(-6, 7)]
def holds(row, pt):
    c, r, s = row; v = c + sum(k * pt[x] for x, k in r.items())
    return v < 0 if s else v <= 0
for _ in range(1500):
    rows = []
    for _ in range(random.randint(2, 5)):
        co = {x: Fr(random.randint(-3, 3)) for x in random.sample(["x", "y", "z"], random.randint(1, 3))}
        rows.append((Fr(random.randint(-6, 6)), {k: v for k, v in co.items() if v}, random.random() < 0.5))
    rows += [(Fr(-3), {x: Fr(1)}, False) for x in "xyz"] + [(Fr(-3), {x: Fr(-1)}, False) for x in "xyz"]   # the box [-3, 3]
    ys = Z.impossible(rows)
    sat = any(all(holds(r, dict(zip("xyz", p))) for r in rows) for p in product(GRID, repeat=3))
    if ys is not None:
        found += 1
        ok(not sat, f"a certificate was accepted for a system a grid point satisfies: {rows}")
        ok(Z.check(rows, ys), "what the search returns is what the checker accepts")
    else:
        none += 1
ok(found > 200 and none > 200, f"the sample has both kinds: {found} impossible, {none} not shown impossible")
# ... and completeness on this sample, measured (not relied on): a system with no REAL solution always gets a certificate
# (Fourier-Motzkin is complete); a system that only misses the grid is not counted against it

# 3. THE PENROSE TRIANGLE AND ITS NEIGHBOURS, through the judge of a sheet
ok(disp("(dA < dB) & (dB < dC) & (dC < dA)") == ("REFUTED", None, "F"), "three corners each above the next: false for every value - REFUTED")
ok(disp("(dA < dB) & (dB < dA)") == ("REFUTED", None, "F"), "a < b and b < a: REFUTED")
ok(disp("(dA < dB) | (dB <= dA)") == ("EARNED", None, "T"), "a < b or b <= a: true for every value - EARNED")
ok(disp("(dA < dB) -> (dA <= dB)") == ("EARNED", None, "T"), "a < b implies a <= b: EARNED")
ok(disp("(dA != dB) | (dA == dB)")[0] == "EARNED", "a != b or a == b: EARNED (the two alternatives of != are both struck out)")
# the other side: claims some value makes true and some value makes false stay OPEN, with their orders
for c in ("dA < dB", "(dA < dB) & (dB < dC)", "(dA <= dB) & (dB <= dA)", "(dA < dB) | (dB < dA)", "(dA < dB) & (dB < dC) & (dC <= dA + 30)"):
    r = sheet(c)
    ok(r["disposition"] == "OPEN" and "joint" not in r and any(x.startswith("measure") for x in r["next_check"]),
       f"{c}: OPEN as before, measure orders kept ({r['disposition']}, {r['next_check']})")
# the atoms' own verdicts do not move, and the certificate is in the report
r = sheet("(dA < dB) & (dB < dC) & (dC < dA)")
ok(all(a["verdict"] == "Z" for a in r["numeric_atoms"].values()), "each comparison alone is still Z")
ok(len(r["joint"]["struck"]) == 1 and r["joint"]["struck"][0]["way"] == {"nc1": "T", "nc2": "T", "nc3": "T"}
   and len(r["joint"]["left"]) == 7 and r["joint"]["bounds_used"] == [] and r["next_check"] == [],
   f"one way struck out (all three true), seven left, no bound of the box used, no order issued: {r['joint']['struck'][0]['way']}")
ok(r["joint"]["struck"][0]["certificates"][0]["multipliers"][:3] == ["1", "1", "1"], "the certificate: the three comparisons added, 0 < 0")

# 4. PROVENANCE. A verdict that needs the box's bounds rides them; one that holds for all numbers does not
c = "(dA + dB > 15) & (dA - dB > 8)"                     # adds to 2*dA > 23, against dA <= 10
ok(disp(c) == ("REFUTED", None, "F") and sheet(c)["joint"]["bounds_used"] == ["dA"], f"needs dA's upper bound: REFUTED on earned bounds ({sheet(c)['joint']['bounds_used']})")
r = sheet(c, CREDIT)
ok((r["disposition"], r["polarity"]) == ("ON CREDIT", "toward F") and r["bearing_credit"] == ["dA"] and r["next_check"] == ["document dA"],
   f"the same on credit bounds: ON CREDIT toward F, document dA ({r['disposition']}, {r['next_check']})")
ok(disp("(dA < dB) & (dB < dA)", CREDIT) == ("REFUTED", None, "F"), "false for all numbers whatever the box: REFUTED on credit rows too (as `x < x` always was)")
ok(disp("x < x", "x=? credit")[0] == "REFUTED", "the precedent itself: one comparison, x < x, x unknown - REFUTED")

# 5. WHAT IS NOT READ TOGETHER stays as it was: a typed lattice, a sample, a convention, a product of two quantities
for s, why in (("dA=[0,10] int earned:d, dB=[0,10] int earned:d", "integers"),
               ("dA=[0,10] earned:d sample, dB=[0,10] earned:d sample", "samples: each occurrence another measurement"),
               ("dA=[0,10] earned:d convention, dB=[0,10] earned:d", "a convention has no value yet")):
    r = sheet("(dA < dB) & (dB < dA)", s)
    ok(r["disposition"] == "OPEN" and "joint" not in r, f"{why}: not read together, OPEN ({r['disposition']})")
r = sheet("(dA * dB < dC) & (dC < dA * dB)")
ok(r["disposition"] == "OPEN" and "joint" not in r, "a product of two open quantities is not linear: OPEN as before")
ok(disp("(2 * dA < dB + dB) & (dB < dA)")[0] == "REFUTED", "... while a product with a number is linear")
r = sheet("(dA < dB) & (dB < dA) & ok", BOX + ", ok=Z")
ok(r["disposition"] == "REFUTED", "a plain open atom beside them does not hide the refutation")
r = sheet("((dA < dB) | (dB <= dA)) & ok", BOX + ", ok=Z")
ok(r["disposition"] == "OPEN" and "joint" not in r, "... and does keep the claim OPEN where it bears (the comparisons are settled, `ok` is not)")

# 6. THROUGH ZFL, rows as a person writes them
def zf(claim, status="verified"):
    rows = [{"name": n, "means": n, "status": status, "ground": "drawing" if status == "verified" else "", "value": "[0,10]"}
            for n in ("dA", "dB", "dC")]
    r = zfl.run({"rows": rows, "claim": claim}); return r["report"]["numeric"]
n = zf("(dA < dB) & (dB < dC) & (dC < dA)")
ok((n["disposition"], n["verdict"], n["grade"]) == ("REFUTED", "F", "hereditary"), f"ZFL: the Penrose triangle is REFUTED, hereditary ({n['disposition']})")
n = zf("dA < dB")
ok((n["disposition"], n["verdict"]) == ("OPEN", "Z"), "ZFL: one comparison alone is OPEN as before")

# 7. SABOTAGE, both must be caught by the checks above
Z.MUTANT_CHECK = True
ok(disp("(dA < dB) & (dB < dC)")[0] == "OPEN", "a checker that accepts anything changes nothing where the search finds nothing")
bad = Z.check([a_le_b, b_le_a], [Fr(1), Fr(1)])
Z.MUTANT_CHECK = False
ok(bad is True, "sabotage 1 (the checker accepts anything): check 2 of section 1 would fail")
Z.MUTANT_STRICT = True
got = disp("(dA < dB) & (dB < dA)")[0]
Z.MUTANT_STRICT = False
ok(got == "OPEN", f"sabotage 2 (strict read as non-strict): the Penrose refutation is lost ({got}) - section 3 would fail")
# 7. LOGIC2'S REVIEW (2026-12-17). A quantity pinned to a point is read as a number: the verdict that uses it rides
# its provenance. MEASURED before the fix: the first line below came out REFUTED outright, bearing_credit [].
PIN = "dA=[5,5] %s, dB=[0,10] earned:d, dC=[0,10] earned:d"
r = sheet("(dB < dC) & (dC + 5 < dB + dA)", PIN % "credit")
ok((r["disposition"], r["polarity"], r["bearing_credit"], r["next_check"]) == ("ON CREDIT", "toward F", ["dA"], ["document dA"]),
   f"a pinned quantity on credit: ON CREDIT toward F, document dA ({r['disposition']}, {r['bearing_credit']})")
r = sheet("(dB < dC) & (dC + 5 < dB + dA)", PIN % "earned:d")
ok(r["disposition"] == "REFUTED" and r["bearing_credit"] == [], "the other side: the same pin earned - REFUTED, nothing on credit")
r = sheet("(dB < dC) & (dC < dB)", PIN % "credit")
ok(r["disposition"] == "REFUTED" and r["bearing_credit"] == [],
   f"a pin on credit that no comparison read lends nothing ({r['disposition']}, {r['bearing_credit']})")
# CONSERVATIVE, said aloud (MEASURED): bounds are gathered over EVERY way struck out, not only those the verdict
# needs - here the refutation needs none of dA, yet a struck way of the last two comparisons read it, so: ON CREDIT.
r = sheet("(dB < dC) & (dC < dB) & ((dA < dB) | (dB <= dA))", PIN % "credit")
ok((r["disposition"], r["bearing_credit"]) == ("ON CREDIT", ["dA"]),
   f"the coarse side of it: any struck way that read the pin puts the verdict on credit ({r['disposition']})")
# every way struck out cannot happen for a non-empty box; a broken search-and-checker is planted to reach the branch
_keep = Z.impossible
Z.impossible = lambda rows: [Fr(1)] * len(rows)
r = sheet("(dA < dB) & (dB < dA)")
Z.impossible = _keep
ok(r["disposition"] == "OPEN" and "joint" not in r and "contradictory" in r.get("joint_note", ""),
   f"every way struck out: said in joint_note, no verdict drawn ({r['disposition']})")
ok("joint_note" not in sheet("(dA < dB) & (dB < dA)"), "and no note where the reading is sound")
print(f"ZNUMJOINT: all {N[0]} checks hold; search against brute force: {found} systems proved impossible, {none} not")
