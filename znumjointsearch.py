# -*- coding: utf-8 -*-
"""
znumjointsearch — COMPARISONS READ TOGETHER, PAST THE CAP OF znumjoint: a search that brings its evidence
(2026-12-24, Logic2; written with AI).

WHY (the curator, 2026-12-24: «судья сам всё вычислит и выдаст. Всё, что нужно, — спросить его»; MEASURED the same
day on research/efx/ask_judge.py). `znumjoint` reads the open comparisons of a claim together by walking all 2^k ways
they could fall, k <= 6. "Some allocation of 3 goods between 2 agents is envy-free up to any good" has 18 comparisons;
it is true for every valuation, and the judge said OPEN: past six comparisons nothing linked them.

WHAT IS ADDED, and nothing else. The same reading, the same certificates, without the walk:

    our solver (zcdcl) proposes a way the comparisons could fall on which the claim is NOT the target value;
    an exact linear search proposes nonnegative multipliers that add the comparisons of that way and the box's own
        bounds into a contradiction (Farkas) — `znumjoint.check` accepts or rejects them;
    an accepted combination is learned as a clause ("these comparisons cannot fall like this together"), and the
        solver is asked again.

It ends in one of three ways:
    * the solver has no way left: its "no" is an LRAT certificate, checked by `zlrat` — the claim has the target
      value on EVERY way that is not proved impossible. That is znumjoint's own conclusion ("the core gives one
      forced disposition on every way left"), reached without listing the ways;
    * a way is found that CAN happen: the linear search returns a point of the box, and the point is re-read here
      exactly, row by row — the claim does not have the target value there. Nothing is concluded for that target
      (and the point is kept as a witness);
    * a limit is met (clauses learned, conflicts, pivots): nothing is concluded, and it is said.

NOTHING HERE IS TRUSTED. The solver's "no" stands only with the checked LRAT certificate; every learned clause only
with multipliers `znumjoint.check` accepts; every witness only after its rows are re-evaluated in exact fractions.
A bug in the searches can make this module say nothing; it cannot make a wrong verdict pass.

SCOPE, said aloud. Only claims whose EVERY dirty atom is a comparison znumjoint can read (linear in quantities that
denote one thing with a value). With any other dirty atom the claim is left exactly as it was. On a complete way every
atom is then T or F, where the core's disposition is EARNED for T and REFUTED for F — so "the claim is T on every way
left" is "EARNED on every way left".

THE LINEAR SEARCH (`farkas`). Rows are  c_i + a_i.x  <= 0  (or < 0). By Motzkin's transposition theorem they have no
solution iff some y >= 0 has  sum y_i a_i = 0,  K = sum y_i c_i >= 0  and  (K > 0 or a strict row is used). That is a
linear programme with the origin feasible (maximise sum y_i (c_i + s_i) under those equalities, K >= 0, sum y_i <= 1),
solved by a plain tableau simplex in exact fractions with Bland's rule. Optimum > 0: y is the certificate. Optimum 0:
the programme's dual values give a point x that satisfies every row — the witness.
"""
from fractions import Fraction
from itertools import product

import znumjoint as ZJ

MAX_ATOMS = 600          # open comparisons a search may read together
MAX_LEMMAS = 20000       # impossible combinations learned for one claim
MAX_PER_WAY = 12         # combinations learned from one way the solver proposes
MAX_CONFLICTS = 20000    # the solver's limit per question (the SEARCHER's limit, never a verdict)
MAX_PIVOTS = 4000        # the linear search's limit per way
MAX_ALTERNATIVES = 16    # a false `==` is "less OR greater": a way with many of them splits; past this, nothing is said
MUTANT_NO_CHECK = False  # TEST-ONLY sabotage: a combination is learned without znumjoint.check
MUTANT_NO_LRAT = False   # TEST-ONLY sabotage: the solver's "no" is believed without its certificate

_0, _1 = Fraction(0), Fraction(1)


def farkas(rows, max_pivots=MAX_PIVOTS):
    """rows: [(const, {x: coef}, strict)], each saying const + sum coef*x <= 0 (strict: < 0).
    -> ("CERT", ys) multipliers for znumjoint.check | ("POINT", {x: value}) satisfying every row | ("UNKNOWN", why).
    Neither answer is trusted by the caller: ys go to `check`, the point is re-read by `holds`."""
    names = sorted({x for _, r, _ in rows for x in r})
    m, k = len(rows), 2 * len(names) + 2
    # the tableau: k constraint rows over the columns y_1..y_m, slack_1..slack_k, right side
    tab = []
    for x in names:
        col = [r.get(x, _0) for _, r, _ in rows]
        tab.append(col + [_0] * k + [_0])
        tab.append([-v for v in col] + [_0] * k + [_0])
    tab.append([_1] * m + [_0] * k + [_1])                               # sum y <= 1
    tab.append([-c for c, _, _ in rows] + [_0] * k + [_0])               # -K <= 0
    for i in range(k):
        tab[i][m + i] = _1
    obj = [-(c + (_1 if s else _0)) for c, _, s in rows] + [_0] * k + [_0]   # maximise sum y (c + s)
    basis = [m + i for i in range(k)]
    for _ in range(max_pivots):
        col = next((j for j in range(m + k) if obj[j] < 0), None)        # Bland: the first improving column
        if col is None:
            break
        best, row = None, None
        for i in range(k):
            a = tab[i][col]
            if a > 0:
                q = tab[i][-1] / a
                if best is None or q < best or (q == best and basis[i] < basis[row]):
                    best, row = q, i
        if row is None:
            return "UNKNOWN", "the linear search is unbounded (cannot happen under sum y <= 1)"
        p = tab[row][col]
        tab[row] = [v / p for v in tab[row]]
        pr = tab[row]
        nz = [j for j, v in enumerate(pr) if v != 0]
        for i in range(k):
            f = tab[i][col]
            if i != row and f != 0:
                ti = tab[i]
                for j in nz:
                    ti[j] -= f * pr[j]
        f = obj[col]
        if f != 0:
            for j in nz:
                obj[j] -= f * pr[j]
        basis[row] = col
    else:
        return "UNKNOWN", f"the linear search stopped at its limit of {max_pivots} pivots"
    if obj[-1] > 0:
        ys = [_0] * m
        for i, b in enumerate(basis):
            if b < m:
                ys[b] = tab[i][-1]
        return "CERT", ys
    w = obj[m:m + k]                                                     # the dual values, one a constraint
    mu = w[k - 1]
    point = {x: -(w[2 * j] - w[2 * j + 1]) / (1 + mu) for j, x in enumerate(names)}
    return "POINT", point


def _at(kind_lin, point):
    """a comparison's truth at a point, exactly: lin = e1 - e2;  lt: < 0,  le: <= 0,  eq: == 0"""
    kind, (c, co) = kind_lin
    v = c + sum(k * point.get(x, _0) for x, k in co.items())
    return v < 0 if kind == "lt" else v <= 0 if kind == "le" else v == 0


def holds(rows, point):
    """THE WITNESS CHECK: every row is satisfied at the point, exactly."""
    for c, r, strict in rows:
        v = c + sum(co * point.get(x, _0) for x, co in r.items())
        if v > 0 or (strict and v == 0):
            return False
    return True


def _compile(phi):
    """the formula as a list of nodes, children first (no recursion: a chain of two thousand `|` is a lawful claim)"""
    nodes, index, stack = [], {}, [(phi, False)]
    while stack:
        p, seen = stack.pop()
        if id(p) in index or (isinstance(p, str) and p in index):
            continue
        if isinstance(p, str):
            index[p] = len(nodes)
            nodes.append(("atom", p))
        elif not seen:
            stack.append((p, True))
            for sub in p[1:]:
                stack.append((sub, False))
        else:
            index[id(p)] = len(nodes)
            nodes.append((p[0],) + tuple(index[c] if isinstance(c, str) else index[id(c)] for c in p[1:]))
    return nodes


def _three(nodes, env):
    """THE SEARCH'S OWN GUIDE, not a verdict: the formula's value when some atoms are unknown (None), by the strong
    three-valued tables - a value it gives is the value under every way the unknown atoms fall. It only chooses WHICH
    comparisons of a way are handed to the linear search; what comes back is checked whatever was chosen."""
    val = [None] * len(nodes)
    for i, nd in enumerate(nodes):
        op = nd[0]
        if op == "atom":
            a = nd[1]
            val[i] = True if a == "T" else False if a == "F" else env.get(a)
        elif op == "not":
            v = val[nd[1]]
            val[i] = None if v is None else not v
        else:
            a, b = val[nd[1]], val[nd[2]]
            if op == "and":
                val[i] = False if (a is False or b is False) else (None if (a is None or b is None) else True)
            elif op == "or":
                val[i] = True if (a is True or b is True) else (None if (a is None or b is None) else False)
            elif op == "imp":
                val[i] = True if (a is False or b is True) else (None if (a is None or b is None) else False)
            elif a is None or b is None:
                val[i] = None
            else:
                val[i] = (a != b) if op == "xor" else (a == b)
    return val[-1]


def search(natoms, quantities, marking, core_formula):
    """READ THE OPEN COMPARISONS TOGETHER BY SEARCH.
    natoms: {name: (kind, e1, e2, text)}; marking: {atom: T/F/Z}; core_formula: the claim over those atoms.
    -> None when it does not apply or nothing is gained;
       {"disposition": "EARNED"/"REFUTED", ...} when the claim has one value on every way not proved impossible;
       {"disposition": None, "note": ...} when a limit was met or the box contradicts itself (said, no verdict)."""
    import zcdcl
    import zlrat
    from ztl import ev, T, F
    from ztljudge import formalize, _atoms

    lins, pins = {}, {}
    for n, (kind, e1, e2, _text) in natoms.items():
        if marking.get(n) != "Z" or kind not in ("lt", "le", "eq"):
            continue
        pins[n] = set()
        a, b = ZJ.linear(e1, quantities, pins[n]), ZJ.linear(e2, quantities, pins[n])
        if a is None or b is None:
            continue
        co = dict(a[1])
        for x, v in b[1].items():
            co[x] = co.get(x, _0) - v
        co = {x: v for x, v in co.items() if v != 0}
        if co:
            lins[n] = (kind, (a[0] - b[0], co))
    if len(lins) <= ZJ.MAX_JOINT:
        return None                                   # znumjoint's own walk covers it
    try:
        phi = formalize(core_formula)
    except Exception:
        return None
    atoms = _atoms(phi)
    if any(marking.get(a, "Z") == "Z" and a not in lins for a in atoms):
        return None                                   # another dirty atom: outside this module's scope
    names = sorted(n for n in lins if n in atoms)
    if len(names) <= ZJ.MAX_JOINT:
        return None
    if len(names) > MAX_ATOMS:
        return {"disposition": None, "atoms": names,
                "note": f"{len(names)} open comparisons share quantities; the joint search reads at most {MAX_ATOMS}"}
    used = sorted({x for n in names for x in lins[n][1][1]})
    box = ZJ.box_rows(used, quantities)
    fixed = {a: marking[a] for a in atoms if marking.get(a) in (T, F)}
    base, root, av = zcdcl.tseitin(phi, fixed)
    nodes = _compile(phi)
    known = {a: (v == T) for a, v in fixed.items()}

    def needed(way, target):
        """the comparisons of the way that ALONE keep the claim off the target, whatever the others do: a way the
        solver proposes fixes every comparison, most of them idle. Fewer rows to contradict, and a combination
        learned from them forbids every way that shares them."""
        env = dict(known, **way)
        want = (target != T)
        if _three(nodes, env) is not want:
            return list(names)
        keep = []
        for n in names:
            v = env.pop(n)
            if _three(nodes, env) is not want:
                env[n] = v
                keep.append(n)
        return keep
    lemmas, certs, rides = [], [], set()
    stats = {"asked": 0, "learned": 0, "pivot_searches": 0}

    def strike(way, sub):
        """the comparisons `sub` of the way, read together
        -> ("LEMMA", clause, the comparisons it names) | ("POINT", point) | ("STOP", why)"""
        alts = [ZJ.atom_rows(lins[n][0], lins[n][1], way[n]) for n in sub]
        count = 1
        for a in alts:
            count *= len(a)
        if count > MAX_ALTERNATIVES:
            return "STOP", f"a way with {count} readings of its false equalities; at most {MAX_ALTERNATIVES} are read"
        core_atoms, mine, mine_rides = set(), [], set()
        for pick in product(*alts):
            owner = [n for n, part in zip(sub, pick) for _ in part]
            rows = [r for part in pick for r in part] + [r for r, _ in box]
            stats["pivot_searches"] += 1
            kind, got = farkas(rows)
            if kind == "UNKNOWN":
                return "STOP", got
            if kind == "POINT":
                if not holds(rows, got):
                    return "STOP", "the linear search's point failed its re-reading (a searcher bug: nothing is said)"
                return "POINT", got
            if not (MUTANT_NO_CHECK or ZJ.check(rows, got)):
                return "STOP", "the linear search's multipliers were rejected by the checker (a searcher bug: nothing is said)"
            nb = len(rows) - len(box)
            core_atoms |= {owner[i] for i in range(nb) if got[i] != 0}
            mine_rides |= {box[i][1] for i in range(len(box)) if got[nb + i] != 0}
            mine_rides |= {q for i in range(nb) if got[i] != 0 for q in pins[owner[i]]}
            mine.append({"rows": [ZJ._show(rows[i]) for i in range(len(rows)) if got[i] != 0],
                         "multipliers": [str(y) for y in got if y != 0]})
        if not core_atoms:
            return "STOP", "the box's own bounds contradict each other; nothing is concluded"
        clause = sorted((-av[n] if way[n] else av[n]) for n in core_atoms)
        certs.append({"way": {n: ("T" if way[n] else "F") for n in sorted(core_atoms)}, "certificates": mine})
        rides.update(mine_rides)
        return "LEMMA", clause, core_atoms

    def prove(target):
        """is the claim `target` on every way not proved impossible? -> ("YES", (cnf, steps)) | ("NO", point, way) | ("STOP", why)"""
        goal = [[-root] if target == T else [root]]
        state = {}

        def on_model(model):
            # the solver shows a way on which the claim is not the target; it is answered with the combinations of
            # its comparisons that cannot happen (several from one way: after each, the comparisons it named are set
            # aside and the rest is read again), or the way CAN happen and the search for this target is over
            stats["asked"] += 1
            way = {n: bool(model.get(av[n], False)) for n in names}
            if ev(phi, dict(fixed, **{n: (T if v else F) for n, v in way.items()})) == target:
                state["stop"] = "the solver's way failed its re-evaluation (a searcher bug: nothing is said)"
                return None
            sub, new = needed(way, target), []
            while sub and len(new) < MAX_PER_WAY:
                got = strike(way, sub)
                if got[0] == "STOP":
                    state["stop"] = got[1]
                    return None
                if got[0] == "POINT":
                    if new:
                        break                      # what is left of the way can happen; the way itself is already forbidden
                    # the point satisfies the needed comparisons only; the claim is re-read at the point itself
                    at = {n: _at(lins[n], got[1]) for n in names}
                    if ev(phi, dict(fixed, **{n: (T if v else F) for n, v in at.items()})) == target:
                        state["stop"] = "the witness point failed its re-reading (a searcher bug: nothing is said)"
                    else:
                        state["no"] = (got[1], at)
                    return None
                new.append(got[1])
                sub = [n for n in sub if n not in got[2]]
            lemmas.extend(new)
            stats["learned"] += len(new)
            if len(lemmas) > MAX_LEMMAS:
                state["stop"] = f"the joint search stopped at its limit of {MAX_LEMMAS} learned combinations"
                return None
            return new

        r = zcdcl.solve(zcdcl.normalize(base + goal + lemmas), MAX_CONFLICTS, on_model=on_model)
        if state.get("stop"):
            return "STOP", state["stop"]
        if state.get("no"):
            return ("NO",) + state["no"]
        if r[0] != "UNSAT":
            return "STOP", f"our solver (zcdcl) stopped at its limit of {MAX_CONFLICTS} conflicts"
        # the search's "no way left" is not evidence. The claim plus the learned combinations, solved once more
        # plainly: THAT "no" comes with a certificate, and the certificate is checked
        cnf = zcdcl.normalize(base + goal + lemmas)
        r = zcdcl.solve(cnf, MAX_CONFLICTS)
        if r[0] != "UNSAT":
            return "STOP", ("our solver (zcdcl) stopped at its limit of %d conflicts on the final question" % MAX_CONFLICTS
                            if r[0] == "UNKNOWN" else "the final question found a way the search had not (a searcher bug: nothing is said)")
        if not (MUTANT_NO_LRAT or zlrat.check_formula(cnf, r[1])):
            return "STOP", "the solver's certificate was rejected by the LRAT check (a searcher bug: nothing is said)"
        return "YES", (cnf, r[1])

    witnesses = {}
    for target, word in ((T, "EARNED"), (F, "REFUTED")):
        got = prove(target)
        if got[0] == "STOP":
            return {"disposition": None, "atoms": names, "quantities": used, "search": dict(stats), "note": got[1]}
        if got[0] == "NO":
            witnesses["F" if target == T else "T"] = {x: str(v) for x, v in sorted(got[1].items())}
            continue
        # a "no way left" is a verdict only if some way IS left: for a non-empty box one way is always the true one
        left = zcdcl.solve(zcdcl.normalize(base + lemmas), MAX_CONFLICTS)
        if left[0] != "SAT":
            return {"disposition": None, "atoms": names, "quantities": used, "search": dict(stats),
                    "note": "every way the comparisons could fall was struck out: the box is contradictory; nothing is concluded"
                            if left[0] == "UNSAT" else f"our solver (zcdcl) stopped at its limit of {MAX_CONFLICTS} conflicts"}
        return {"disposition": word, "atoms": names, "quantities": used, "bounds_used": sorted(rides),
                "struck": certs, "left": "every way not struck out, by the solver's checked certificate",
                "search": dict(stats, lrat_steps=len(got[1][1]), clauses=len(got[1][0]))}
    # a point each way: the claim really can turn either way — said with its two witnesses, and no verdict
    return {"disposition": None, "atoms": names, "quantities": used, "search": dict(stats), "witnesses": witnesses,
            "note": "the comparisons read together leave both answers possible: a value of every quantity is given for each"}
