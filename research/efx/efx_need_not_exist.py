# -*- coding: utf-8 -*-
"""
"EFX Need Not Exist" (Akrami, Mackenzie, Mayorov, Mehlhorn, Srinivas, Suzuki, Weidenbach, arXiv 2604.18216v4,
Theorem 3.4): three agents a, b, c, eight goods A1 A2 B1 B2 C1 C2 x y, MONOTONE (not additive) valuations, and no
EFX allocation. Recounted here by brute force over all 3^8 = 6561 allocations.

The valuations, as the paper's equations (2) and (3) give them (read through a reader agent, sections 3.1.1-3.1.2
verbatim; the bundle rule below is that reading, the paper prints no table of all bundles). For agent i with own
type T and the other two types U, V:
  the empty bundle 0, a single good 1;
  a pair: T with y 6; U with V 5; T with x 4; U with y, V with y 3; T with U, T with V 2; every other pair 1;
  u_i(S) = the best pair inside S;      v_i(S) = 7 if S holds a U-good, a V-good and x, else u_i(S).
EFX: v_i(X_i) >= v_i(X_j - g) for every i, j and EVERY good g of X_j; all goods allocated, empty bundles allowed.

What the paper states and this file checks:
  Theorem 3.4      under v no allocation is EFX;
  Proposition 3.2  under u the EFX allocations are exactly Ay | BCCx | AB up to relabelling;
  quoted values    v_a(BCx) = 7, v_a(Ay) = 6, b gives 4 for BCCx and for BCx, u_a(xy) = 1.
The valuations are plain arithmetic here; the judge (zfl.run, numeric floor) confirms the comparison that breaks
each allocation.

Run:  python3 research/efx/efx_need_not_exist.py
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import zfl                                                      # noqa: E402

GOODS = ["A1", "A2", "B1", "B2", "C1", "C2", "x", "y"]
TYPE = {g: g[0] for g in GOODS}                                 # A, B, C, x, y
AGENTS = {"a": "A", "b": "B", "c": "C"}


def pair_value(own, p, q):
    s = frozenset((p, q)) if p != q else frozenset((p,))
    others = {"A", "B", "C"} - {own}
    if s == {own, "y"}: return 6
    if s == others: return 5
    if s == {own, "x"}: return 4
    if "y" in s and s & others: return 3
    if own in s and s & others: return 2
    return 1


def u(agent, S):
    if len(S) < 2: return len(S)
    own = AGENTS[agent]
    return max(pair_value(own, TYPE[p], TYPE[q]) for p, q in itertools.combinations(S, 2))


def v(agent, S):
    types = {TYPE[g] for g in S}
    return 7 if ({"A", "B", "C"} - {AGENTS[agent]}) | {"x"} <= types else u(agent, S)


def violation(val, X):
    for i in AGENTS:
        for j in AGENTS:
            if i != j:
                for g in X[j]:
                    rest = [h for h in X[j] if h != g]
                    if val(i, X[i]) < val(i, rest): return i, j, g, val(i, X[i]), val(i, rest)
    return None


def allocations():
    for owners in itertools.product("abc", repeat=len(GOODS)):
        yield {k: [g for g, o in zip(GOODS, owners) if o == k] for k in AGENTS}


def shape(X):
    return " | ".join("".join(sorted(TYPE[g] for g in X[k])) for k in "abc")


if __name__ == "__main__":
    q = {"v_a(BCx)": (v("a", ["B1", "C1", "x"]), 7), "v_a(Ay)": (v("a", ["A1", "y"]), 6), "v_b(BCCx)": (v("b", ["B1", "C1", "C2", "x"]), 4),
         "v_b(BCx)": (v("b", ["B1", "C1", "x"]), 4), "u_a(xy)": (u("a", ["x", "y"]), 1)}
    print("the paper's quoted values:", {k: f"{got} (paper {want})" for k, (got, want) in q.items()},
          "ALL EQUAL" if all(a == b for a, b in q.values()) else "MISMATCH")
    mono = all(v(k, S) <= v(k, S + (g,)) and u(k, S) <= u(k, S + (g,)) for k in AGENTS
               for r in range(8) for S in itertools.combinations(GOODS, r) for g in GOODS if g not in S)
    print("monotone (adding a good never lowers u or v), all 3 x 1024 steps:", mono)
    efx_u = [X for X in allocations() if violation(u, X) is None]
    print("under u: EFX allocations:", len(efx_u), "| shapes (a | b | c):", sorted({shape(X) for X in efx_u}))
    efx_v, tally, by = [], {}, {}
    for n, X in enumerate(allocations()):
        w = violation(v, X)
        if w is None: efx_v.append(X); continue
        i, j, g, own, rest = w
        r = zfl.run({"rows": [{"name": "own", "value": str(own), "status": "verified", "ground": "the-valuation", "means": f"what {i} gives for its own bundle"},
                              {"name": "rest", "value": str(rest), "status": "verified", "ground": "the-valuation", "means": f"what {i} gives for {j}'s bundle without {g}"}],
                     "claim": "own < rest"})
        d = r["report"]["numeric"]["disposition"] if r.get("ok") else "REFUSED"; tally[d] = tally.get(d, 0) + 1
        by[f"{own}<{rest}"] = by.get(f"{own}<{rest}", 0) + 1
        if n % 1500 == 0: print(f"  {n}/6561", flush=True)
    print("under v: EFX allocations:", len(efx_v), "of 6561 | the judge on the breaking comparison of each other one:", tally)
    print("   the breaking comparisons by values:", dict(sorted(by.items())))
    json.dump({"quoted": {k: list(x) for k, x in q.items()}, "monotone": mono, "efx_under_u": len(efx_u), "shapes_u": sorted({shape(X) for X in efx_u}),
               "efx_under_v": len(efx_v), "judge": tally}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "efx_need_not_exist_results.json"), "w"), indent=1)
