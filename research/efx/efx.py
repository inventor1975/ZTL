# -*- coding: utf-8 -*-
"""
EFX - envy-freeness up to any good: the open problem of fair division, step 1: REPEAT WHAT IS KNOWN.

n agents, m indivisible goods, agent i values a bundle by the sum of its values v[i][g] (additive). An allocation
(every good to exactly one agent) is EFX when for every ordered pair i, j and EVERY good g in j's bundle
    v_i(A_i) >= v_i(A_j without g)            (the strong form, zero-valued goods included).
KNOWN: with additive valuations an EFX allocation exists for 3 agents (Chaudhury, Garg, Mehlhorn) and for 4 agents
with at most 10 goods (arXiv 2608.08590, 2612.36871); for 4 or more agents in general it is OPEN.

The search is plain arithmetic, outside the judge. The judge (zfl.run, the numeric floor, exact) confirms:
  - a FOUND allocation: every EFX inequality of it, one document per ordered pair of agents;
  - a NON-EFX allocation: one strict inequality that breaks it.

Run:  python3 research/efx/efx.py [instances per size] [seed]
"""
import itertools
import json
import os
import random
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import zfl                                                      # noqa: E402


def bundles(alloc, n):
    return [[g for g, a in enumerate(alloc) if a == i] for i in range(n)]


def violation(v, alloc):
    """the first (i, j, g) with v_i(A_i) < v_i(A_j - g), or None when the allocation is EFX"""
    n = len(v); B = bundles(alloc, n)
    own = [sum(v[i][g] for g in B[i]) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and B[j]:
                tot = sum(v[i][g] for g in B[j])
                g = min(B[j], key=lambda h: v[i][h])            # removing the least valued good is the hardest test
                if own[i] < tot - v[i][g]:
                    return i, j, g
    return None


def find_efx(v):
    """the first EFX allocation in lexicographic order, the number of allocations looked at"""
    n, m = len(v), len(v[0])
    for k, alloc in enumerate(itertools.product(range(n), repeat=m)):
        if violation(v, alloc) is None:
            return alloc, k + 1
    return None, n ** m


def rows(v):
    return [{"name": f"v{i+1}_{g+1}", "value": str(v[i][g]), "status": "verified", "ground": "the-instance",
             "means": f"what agent {i+1} gives for good {g+1}"} for i in range(len(v)) for g in range(len(v[0]))]


def total(i, goods):
    return " + ".join(f"v{i+1}_{g+1}" for g in goods) if goods else "0"


def numeric(doc):
    r = zfl.run(doc)
    return r["report"]["numeric"]["disposition"] if r.get("ok") else "REFUSED " + str([x.get("code") for x in r.get("issues", []) if x.get("level") == "error"])


def judge_efx(v, alloc):
    """the judge on every EFX inequality of the allocation: {disposition: number of documents}"""
    n = len(v); B = bundles(alloc, n); R = rows(v); out = {}
    for i in range(n):
        for j in range(n):
            if i != j and B[j]:
                claim = " & ".join(f"({total(i, B[i])} >= {total(i, [h for h in B[j] if h != g])})" for g in B[j])
                d = numeric({"rows": R, "claim": claim}); out[d] = out.get(d, 0) + 1
    return out


def judge_violation(v, alloc, i, j, g):
    B = bundles(alloc, len(v))
    return numeric({"rows": rows(v), "claim": f"{total(i, B[i])} < {total(i, [h for h in B[j] if h != g])}"})


if __name__ == "__main__":
    per = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 20261224)
    summary = []
    for n, m, top in ((2, 4, 5), (2, 6, 9), (3, 4, 5), (3, 6, 9), (3, 8, 20), (4, 5, 9), (4, 7, 20), (4, 9, 50)):
        t = time.time(); none, looked, good, bad = 0, 0, {}, {}
        for k in range(per):
            v = [[rng.randint(0, top) for _ in range(m)] for _ in range(n)]
            alloc, seen = find_efx(v); looked += seen
            if alloc is None: none += 1; print("NO EFX ALLOCATION:", v, flush=True); continue
            for d, c in judge_efx(v, alloc).items(): good[d] = good.get(d, 0) + c
            # the other side: a random allocation that is NOT EFX, and the judge on the inequality that breaks it
            for _ in range(50):
                a2 = tuple(rng.randrange(n) for _ in range(m)); w = violation(v, a2)
                if w:
                    d = judge_violation(v, a2, *w); bad[d] = bad.get(d, 0) + 1; break
        line = {"agents": n, "goods": m, "values": f"0..{top}", "instances": per, "without_efx": none,
                "allocations_looked_at": looked, "judge_on_found": good, "judge_on_broken": bad, "seconds": round(time.time() - t, 1)}
        summary.append(line); print(json.dumps(line), flush=True)
    json.dump(summary, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "efx_known_results.json"), "w"), indent=1)
