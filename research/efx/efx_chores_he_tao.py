# -*- coding: utf-8 -*-
"""
EFX for additive CHORES need not exist (W. He, B. Tao, arXiv 2606.08872v3, Theorem 1, Table 1), recounted.

Four agents, 13 chores in three groups: A (3 chores), B (5), C (5). The cost of every chore of a group:
    agents 1, 2:   A 20,  B 1,  C 7          agents 3, 4:   A 20,  B 7,  C 1
(read through a reader agent, section 3 verbatim). EFX for chores: for every agent i with a non-empty bundle and
every other agent j, the cost to i of its own bundle WITHOUT its cheapest chore is at most the cost to i of j's bundle.

Chores of one group cost every agent the same, so an allocation matters only through HOW MANY chores of each group
each agent holds: 20 x 56 x 56 = 62 720 count-allocations stand for all 4^13 = 67 108 864 allocations (the
multiplicities are counted and must add up). The judge does the sums itself: counts are rows, costs are in the claim.

Run:  python3 research/efx/efx_chores_he_tao.py
"""
import itertools
import json
import os
import sys
from math import comb, factorial

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import zfl                                                      # noqa: E402

SIZE = {"A": 3, "B": 5, "C": 5}
COST = [{"A": 20, "B": 1, "C": 7}, {"A": 20, "B": 1, "C": 7}, {"A": 20, "B": 7, "C": 1}, {"A": 20, "B": 7, "C": 1}]


def splits(total, parts=4):
    if parts == 1:
        yield (total,); return
    for k in range(total + 1):
        for rest in splits(total - k, parts - 1):
            yield (k,) + rest


def multinomial(c):
    out = factorial(sum(c))
    for k in c: out //= factorial(k)
    return out


def violation(cnt):
    """cnt[group][agent]. The first (i, j) where i's bundle without its cheapest chore costs i more than j's bundle."""
    for i in range(4):
        held = [g for g in "ABC" if cnt[g][i]]
        if not held: continue
        own = sum(COST[i][g] * cnt[g][i] for g in "ABC") - min(COST[i][g] for g in held)
        for j in range(4):
            if j != i and own > sum(COST[i][g] * cnt[g][j] for g in "ABC"):
                return i, j, min(held, key=lambda g: COST[i][g])
    return None


if __name__ == "__main__":
    efx, tally, stood_for, n = [], {}, 0, 0
    for a, b, c in itertools.product(list(splits(3)), list(splits(5)), list(splits(5))):
        cnt = {"A": a, "B": b, "C": c}; n += 1
        mult = multinomial(a) * multinomial(b) * multinomial(c); stood_for += mult
        w = violation(cnt)
        if w is None: efx.append(cnt); continue
        i, j, cheapest = w
        rows = [{"name": f"{who}{g}", "value": str(cnt[g][k]), "status": "verified", "ground": "the-allocation",
                 "means": f"how many chores of group {g} agent {k+1} holds"} for who, k in (("i", i), ("j", j)) for g in "ABC"]
        ci = COST[i]
        claim = (f"{ci['A']}*iA + {ci['B']}*iB + {ci['C']}*iC - {ci[cheapest]} > {ci['A']}*jA + {ci['B']}*jB + {ci['C']}*jC")
        r = zfl.run({"rows": rows, "claim": claim})
        d = r["report"]["numeric"]["disposition"] if r.get("ok") else "REFUSED"; tally[d] = tally.get(d, 0) + 1
        if n % 10000 == 0: print(f"  {n}/62720", tally, flush=True)
    print("count-allocations:", n, "| they stand for", stood_for, "allocations; 4^13 =", 4 ** 13, "| equal:", stood_for == 4 ** 13)
    print("EFX count-allocations:", len(efx), "| the judge on the comparison that breaks each other one:", tally)
    json.dump({"count_allocations": n, "stand_for": stood_for, "efx": len(efx), "judge": tally},
              open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "efx_chores_he_tao_results.json"), "w"), indent=1)
