# -*- coding: utf-8 -*-
"""test_znumjointsearch — comparisons read together past znumjoint's cap, by search with checked evidence
(2026-12-24; written with AI). Both sides of every bracket, each checker tested apart from its search, three sabotages.

Run:  python3 test_znumjointsearch.py
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

import zcdcl
import znumjoint as ZJ
import znumjointsearch as S
import znumjudge as J
from ztl import ev
from ztljudge import formalize

N = [0]


def ok(cond, what):
    N[0] += 1
    if not cond:
        print(f"FAIL {N[0]}: {what}")
        sys.exit(1)


def sheet(claim, box):
    q, m = J.parse_quantities(box)
    return J.judge_sheet_claim(claim, q, m)


EARNED4 = ", ".join(f"{x}=[0,10] earned:d" for x in "abcd")
CREDIT4 = ", ".join(f"{x}=[0,10] credit" for x in "abcd")

# 1. THE LINEAR SEARCH against znumjoint's own (Fourier-Motzkin), and each answer against its checker
random.seed(20261224)
cert = point = 0
for _ in range(1500):
    xs = "abcd"[:random.randint(1, 4)]
    rows = []
    for _ in range(random.randint(1, 6)):
        co = {x: Fr(random.randint(-3, 3)) for x in xs if random.random() < 0.7}
        rows.append((Fr(random.randint(-4, 4)), {x: v for x, v in co.items() if v}, random.random() < 0.5))
    rows += [(Fr(-5), {x: Fr(1)}, False) for x in xs] + [(Fr(-5), {x: Fr(-1)}, False) for x in xs]
    kind, got = S.farkas(rows)
    fm = ZJ.impossible(rows)
    if kind == "CERT":
        cert += 1
        ok(ZJ.check(rows, got), "multipliers the linear search returns pass znumjoint's checker")
        ok(fm is not None, "what the linear search calls impossible, Fourier-Motzkin calls impossible")
    else:
        point += 1
        ok(kind == "POINT" and S.holds(rows, got), "a point the linear search returns satisfies every row")
        ok(fm is None, "a system with a point has no certificate")
ok(cert > 300 and point > 300, "both answers occur often")
ok(not S.holds([(Fr(0), {"a": Fr(1)}, True)], {"a": Fr(0)}), "the witness check: a strict row is not met with equality")
ok(S.holds([(Fr(0), {"a": Fr(1)}, False)], {"a": Fr(0)}), "the witness check: a non-strict row is")
ok(S.farkas([(Fr(0), {"a": Fr(1)}, True)] * 3, max_pivots=0)[0] == "UNKNOWN", "a limit of the linear search is said, not guessed")

# 2. THE SOLVER SHOWN ITS MODELS (zcdcl.solve(on_model=...)): forbidding every model one by one ends in UNSAT exactly
#    when the formula plus the clauses given has no model - the same answer as solving it plainly
for _ in range(60):
    nv = random.randint(3, 7)
    cnf = zcdcl.normalize([[random.choice((1, -1)) * random.randint(1, nv) for _ in range(random.randint(1, 3))]
                           for _ in range(random.randint(2, 12))])
    keep = random.randint(0, 3)                    # how many models are let through before the search is stopped
    given, seen = [], []

    def on_model(model, given=given, seen=seen, keep=keep):
        seen.append(dict(model))
        if len(seen) > 40 + keep:
            return None
        c = [(-v if model[v] else v) for v in sorted(model)]
        given.append(c)
        return [c]
    r = zcdcl.solve(cnf, on_model=on_model)
    plain = zcdcl.solve(zcdcl.normalize(cnf + given))
    ok(r[0] == plain[0] or (r[0] == "SAT" and len(seen) > 40 + keep),
       "with on_model the search ends as the formula plus the given clauses does")
    for mdl in seen:
        ok(all(any((mdl[abs(x)] if x > 0 else not mdl[abs(x)]) for x in c) for c in cnf), "every model shown satisfies the formula")
    ok(len({tuple(sorted(m.items())) for m in seen}) == len(seen), "a forbidden model is never shown again")
ok(zcdcl.solve([[1, 2], [-1, 2]])[0] == "SAT" and zcdcl.solve([[1], [-1]])[0] == "UNSAT", "without on_model nothing is different")

# 3. THE SEARCH AGAINST THE WALK IT REPLACES: random claims over 7 comparisons of 4 quantities. Expected, computed here
#    with nothing of the search: every one of the 2^7 ways, struck out by Fourier-Motzkin or kept, the claim's value on
#    each way kept. And against a grid of points, which knows nothing of certificates at all.
TEMPLATES = [("{x} < {y}", lambda p, x, y, z: p[x] < p[y]), ("{x} <= {y}", lambda p, x, y, z: p[x] <= p[y]),
             ("{x} + {y} <= {z}", lambda p, x, y, z: p[x] + p[y] <= p[z]), ("{x} + {y} < {z} + 3", lambda p, x, y, z: p[x] + p[y] < p[z] + 3),
             ("2*{x} >= {y} + {z}", lambda p, x, y, z: 2 * p[x] >= p[y] + p[z]), ("{x} >= {y} + 1", lambda p, x, y, z: p[x] >= p[y] + 1),
             ("{x} > {y}", lambda p, x, y, z: p[x] > p[y]), ("{x} + {y} + {z} <= 12", lambda p, x, y, z: p[x] + p[y] + p[z] <= 12)]


def random_claim(k):
    atoms = {}
    while len(atoms) < k:
        text, fn = random.choice(TEMPLATES)
        x, y, z = random.sample("abcd", 3)
        atoms[text.format(x=x, y=y, z=z)] = (fn, x, y, z)
    texts = list(atoms)
    # a claim leans one way (mostly `&`: often impossible; mostly `|`: often unavoidable) or neither, so that forced
    # verdicts of both signs and mixed claims all occur
    ops = random.choice((["&"] * 5 + ["|"], ["|"] * 5 + ["&"], ["&", "|", "|", "->"]))

    def tree(items):
        if len(items) == 1:
            return ("~" if random.random() < 0.3 else "") + f"({items[0]})"
        cut = random.randint(1, len(items) - 1)
        return f"({tree(items[:cut])} {random.choice(ops)} {tree(items[cut:])})"
    return tree(texts), atoms


GRID = [dict(zip("abcd", p)) for p in itertools.product((Fr(0), Fr(3), Fr(7), Fr(10)), repeat=4)]
forced = mixed = on_credit = 0
signs = set()
quantities, marks = J.parse_quantities(EARNED4)
for trial in range(70):
    claim, atoms = random_claim(7)
    core_formula, natoms = J.extract_comparisons(claim, quantities)
    phi = formalize(core_formula)
    names = sorted(natoms)
    lins = {}
    for n in names:
        kind, e1, e2, _ = natoms[n]
        a, b = ZJ.linear(e1, quantities), ZJ.linear(e2, quantities)
        co = dict(a[1])
        for x, v in b[1].items():
            co[x] = co.get(x, Fr(0)) - v
        lins[n] = (kind, (a[0] - b[0], co))
    box = [r for r, _ in ZJ.box_rows("abcd", quantities)]
    values = set()
    for way in itertools.product((True, False), repeat=len(names)):
        rows = [r for n, v in zip(names, way) for r in ZJ.atom_rows(lins[n][0], lins[n][1], v)[0]] + box
        if ZJ.impossible(rows) is None:
            values.add(ev(phi, {n: ("T" if v else "F") for n, v in zip(names, way)}))
    expected = "EARNED" if values == {"T"} else "REFUTED" if values == {"F"} else None
    got = sheet(claim, EARNED4)
    if expected:
        forced += 1
        signs.add(expected)
        ok(got["disposition"] == expected, f"forced by the ways left ({expected}): {claim} -> {got['disposition']}")
        want = (expected == "EARNED")
        for p in GRID:
            env = {t: fn(p, x, y, z) for t, (fn, x, y, z) in atoms.items()}
            val = ev(phi, {n: ("T" if env[natoms[n][3]] else "F") for n in names})
            ok((val == "T") == want, f"the forced verdict holds at every grid point: {claim} at {p}")
        credit = sheet(claim, CREDIT4)
        ok(credit["disposition"] in (expected, "ON CREDIT"), "on unearned bounds the same verdict, or ON CREDIT when it rides them")
        on_credit += credit["disposition"] == "ON CREDIT"
    else:
        mixed += 1
        ok(got["disposition"] not in ("EARNED", "REFUTED"), f"both answers possible, no forced verdict: {claim} -> {got['disposition']}")
        w = got.get("joint_witnesses")
        if w:                                      # a witness each way, re-read here with nothing of the search
            for side, pt in w.items():
                p = {x: Fr(pt.get(x, "0")) for x in "abcd"}
                ok(all(0 <= p[x] <= 10 for x in "abcd"), "a witness lies in the box")
                env = {t: fn(p, x, y, z) for t, (fn, x, y, z) in atoms.items()}
                ok(ev(phi, {n: ("T" if env[natoms[n][3]] else "F") for n in names}) == side, f"the witness for {side} gives {side}: {claim}")
ok(forced >= 8 and mixed >= 8 and signs == {"EARNED", "REFUTED"}, f"forced verdicts of both signs and mixed claims occur ({forced} forced {sorted(signs)}, {mixed} mixed)")

# 4. WHOLE CLAIMS, both sides
ok(sheet("(a >= b & b >= c) -> (a >= c)", CREDIT4)["disposition"] == "EARNED",
   "transitivity uses no bound of the box: EARNED even on unearned bounds (it was ON CREDIT, 'until verification')")
ok(sheet("(a >= b & b >= c) -> (a > c)", EARNED4)["disposition"] not in ("EARNED", "REFUTED"), "false at a = b = c: not forced")
chain = "(a <= b) & (b <= c) & (c <= d) & (d + 1 <= a + b) & (b + 1 <= c) & (c + 1 <= d) & (d <= b + 1)"
ok(sheet(chain, EARNED4)["disposition"] == "REFUTED", "seven comparisons that cannot hold together: REFUTED (past the walk's cap of 6)")
ok(sheet("~(" + chain + ")", EARNED4)["disposition"] == "EARNED", "and their negation EARNED")
r = sheet("(a + b <= 20) & (a + c <= 20) & (a + d <= 20) & (b + c <= 20) & (b + d <= 20) & (c + d <= 20) & (a + b + c <= 30)", CREDIT4)
ok(r["disposition"] == "ON CREDIT" and r["polarity"] == "toward T" and r["bearing_credit"],
   "true only by the box's bounds, and they are unearned: ON CREDIT toward T, the bounds named")
ok(sheet(chain + " & ok", EARNED4).get("joint") is None, "another dirty atom in the claim: outside the search's scope, nothing changes")

# the question this was built for: 2 agents, 3 goods - some allocation is envy-free up to any good, for EVERY valuation
def efx_claim(n, m):
    tot = lambda i, goods: " + ".join(f"v{i}{g}" for g in goods) if goods else "0"
    out = []
    for owners in itertools.product(range(n), repeat=m):
        B = [[g for g in range(m) if owners[g] == i] for i in range(n)]
        c = [f"({tot(i, B[i])} >= {tot(i, [h for h in B[j] if h != g])})" for i in range(n) for j in range(n) if i != j
             for g in B[j] if len(B[j]) > 1]
        out.append("(" + " & ".join(c) + ")" if c else "(0 >= 0)")
    return " | ".join(out), ", ".join(f"v{i}{g}=[0,1] earned:d" for i in range(n) for g in range(m))


claim, box = efx_claim(2, 3)
r = sheet(claim, box)
ok(r["disposition"] == "EARNED" and r["joint"]["search"]["learned"] > 0, "2 agents, 3 goods: an EFX allocation exists for every valuation - EARNED")
several = " & ".join(claim.split(" | ")[1:7])       # SIX fixed allocations all EFX at once: true for some valuations only
r = sheet(several, box)
ok(r["disposition"] not in ("EARNED", "REFUTED") and set(r.get("joint_witnesses") or {}) == {"T", "F"},
   "six fixed allocations all fair: so for some valuations and not for others - no verdict, a witness each way")

# 5. THE LIMITS are said, never a verdict
keep = S.MAX_LEMMAS
S.MAX_LEMMAS = 2
r = sheet(claim, box)
S.MAX_LEMMAS = keep
ok(r["disposition"] not in ("EARNED", "REFUTED") and "limit" in (r.get("joint_note") or ""), "a limit of learned combinations: said, and no verdict")

# 6. SABOTAGE: each checker is what stands between a broken search and a wrong verdict
real = S.farkas
S.farkas = lambda rows, max_pivots=0: ("CERT", [Fr(1)] * len(rows))          # a search that calls every way impossible
contingent = "(a < b) | (b < c) | (c < d) | (d < a + 1) | (a + b < c) | (b + c < d) | (c + d < a)"
r = sheet("~(" + contingent + ")", EARNED4)
ok(r["disposition"] not in ("EARNED", "REFUTED") and "rejected by the checker" in (r.get("joint_note") or ""),
   "garbage multipliers are rejected by znumjoint.check: no verdict")
S.MUTANT_NO_CHECK = True
r = sheet("~(" + contingent + ")", EARNED4)
S.MUTANT_NO_CHECK = False
ok(r.get("joint_note") or r["disposition"] in ("EARNED", "REFUTED"),
   "with the checker switched off the same garbage is believed (a verdict, or 'every way struck out'): the check is what guards")
S.farkas = real

real_solve = zcdcl.solve
armed = [False]
def lying_last(cnf, max_conflicts=None, proof=True, on_model=None):
    """the search itself is honest; the certificate run that follows its "no way left" returns a "no" with no proof"""
    if on_model is not None:
        r = real_solve(cnf, max_conflicts, proof, on_model)
        armed[0] = (r[0] == "UNSAT")
        return r
    if armed[0]:
        armed[0] = False
        return ("UNSAT", [])
    return real_solve(cnf, max_conflicts, proof)
zcdcl.solve = lying_last
r = sheet(claim, box)
ok(r["disposition"] not in ("EARNED", "REFUTED") and "LRAT" in (r.get("joint_note") or ""), "a 'no' without a valid certificate is rejected by the LRAT check")
S.MUTANT_NO_LRAT = True
r = sheet(claim, box)
S.MUTANT_NO_LRAT = False
zcdcl.solve = real_solve
ok(r["disposition"] == "EARNED", "with the LRAT check switched off the unproved 'no' is believed: the check is what guards")

real_holds = S.holds
S.holds = lambda rows, point: False
r = sheet(several, box)
S.holds = real_holds
ok(r["disposition"] not in ("EARNED", "REFUTED") and "re-reading" in (r.get("joint_note") or ""), "a point that fails its re-reading is not a witness")

print(f"ZNUMJOINTSEARCH: all {N[0]} checks hold; linear search {cert} impossible / {point} with a point; "
      f"claims against the walk: {forced} forced ({on_credit} of them ON CREDIT on unearned bounds), {mixed} mixed")
