# -*- coding: utf-8 -*-
"""
EFX existence for ALL additive valuations of a given size, searched the ZTL way - a MEASUREMENT of how far it goes.

The curator, 2026-12-24: "У нас есть две теоремы, nogift и обратная ей ... сначала убедись, что ЗТЛ не тянет."

THE CLAIM AS ONE FORMULA. An atom is one comparison of two bundles by one agent, a(i, S, T) = "v_i(S) >= v_i(T)".
"Some allocation is EFX" = OR over the allocations of AND over its EFX comparisons: no negation anywhere.
  UP   (lean/NoGift.lean, no_gift): the claim has no negation over a dirty atom, so a T read on a PARTIAL marking
       survives every refinement. The moment the comparisons known so far make one allocation EFX, the whole family
       of valuations that agree with them is closed - no need to know the remaining comparisons.
  DOWN (zbackward / zreach): the next comparison to ask is taken from the allocation that needs the fewest more.
A marking must be the comparisons of SOME additive valuation: a linear feasibility question per agent (scipy's LP,
floating point - a search, not a certificate; this file COUNTS, it does not prove).

MEASURED per size: nodes of the search, leaves closed by a partial T, branches cut as unrealisable, counterexamples
(a realisable marking under which every allocation is broken). The baseline ("classical": a verdict only when every
comparison is known) is run on the smallest sizes for the ratio. At the smallest sizes every closed leaf is also
handed to the real judge (ztljudge.judge): T with the hereditary grade is expected.

Run:  python3 research/efx/efx_cubes.py
"""
import itertools
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))

NODE_CAP, TIME_CAP = 400000, 150.0


class Search:
    def __init__(self, n, m, partial=True, check_with_judge=False):
        self.n, self.m, self.partial, self.check = n, m, partial, check_with_judge
        self.atoms, self.index = {}, []                  # atom -> id ; id -> list of allocations that use it
        self.alloc_atoms = []
        for owners in itertools.product(range(n), repeat=m):
            B = [0] * n
            for g, o in enumerate(owners): B[o] |= 1 << g
            ids = set()
            for i in range(n):
                for j in range(n):
                    if i != j:
                        for g in range(m):
                            if B[j] >> g & 1 and B[j] ^ (1 << g):
                                ids.add(self.atom(i, B[i], B[j] ^ (1 << g)))
            self.alloc_atoms.append(sorted(ids))
        for k, ids in enumerate(self.alloc_atoms):
            for a in ids: self.index[a].append(k)
        self.key = [None] * len(self.atoms)
        for kk, a in self.atoms.items(): self.key[a] = kk
        self.val = [None] * len(self.atoms)
        self.nF = [0] * len(self.alloc_atoms); self.nZ = [len(x) for x in self.alloc_atoms]
        self.by_agent = [[] for _ in range(n)]           # decided atoms per agent
        self.stat = {"nodes": 0, "closed_T": 0, "unrealisable": 0, "counterexamples": 0, "lp": 0, "judge_agrees": 0, "judge_differs": 0}
        self.t0 = time.time(); self.stopped = None

    def atom(self, i, S, T):
        k = (i, S, T)
        if k not in self.atoms: self.atoms[k] = len(self.atoms); self.index.append([])
        return self.atoms[k]

    def set(self, a, value, trail):
        self.val[a] = value; trail.append(a); self.by_agent[self.key[a][0]].append(a)
        for k in self.index[a]:
            self.nZ[k] -= 1
            if not value: self.nF[k] += 1

    def undo(self, trail):
        for a in reversed(trail):
            for k in self.index[a]:
                self.nZ[k] += 1
                if not self.val[a]: self.nF[k] -= 1
            self.val[a] = None; self.by_agent[self.key[a][0]].pop()

    def realisable(self, i):
        """is there an additive valuation of agent i with every decided comparison of i? (floating-point LP)"""
        dec = self.by_agent[i]
        if all(self.val[a] for a in dec): return True     # only ">=": all goods equal will do
        self.stat["lp"] += 1
        A, b = [], []
        for a in dec:
            _, S, T = self.key[a]
            row = [((T >> g & 1) - (S >> g & 1)) for g in range(self.m)]
            if self.val[a]: A.append(row + [0.0]); b.append(0.0)                 # v(T) - v(S) <= 0
            else: A.append([-x for x in row] + [1.0]); b.append(0.0)             # v(S) - v(T) + eps <= 0
        r = linprog(c=[0.0] * self.m + [-1.0], A_ub=np.array(A, dtype=float), b_ub=np.array(b), bounds=[(0, 1)] * (self.m + 1), method="highs")
        return r.status == 0 and -r.fun > 1e-7

    def verdict(self):
        best, all_broken = None, True
        for k in range(len(self.alloc_atoms)):
            if self.nF[k] == 0:
                all_broken = False
                if self.nZ[k] == 0: return "T", k
                if best is None or self.nZ[k] < self.nZ[best]: best = k
        return ("F", None) if all_broken else ("Z", best)

    def ask_judge(self):
        from ztljudge import judge
        name = lambda a: f"c{a}"
        text = " | ".join("(" + " & ".join(name(a) for a in ids) + ")" if ids else "(c_true)" for ids in self.alloc_atoms)
        marking = {name(a): ("T" if v else "F") for a, v in enumerate(self.val) if v is not None}; marking["c_true"] = "T"
        r = judge(text, marking)
        ok = r["verdict"] == "T" and r["disposition"] == "EARNED"
        self.stat["judge_agrees" if ok else "judge_differs"] += 1

    def run(self):
        self.stat["nodes"] += 1
        if self.stat["nodes"] > NODE_CAP or time.time() - self.t0 > TIME_CAP:
            self.stopped = "cap"; return
        v, k = self.verdict()
        if self.partial or all(x is not None for x in self.val):
            if v == "T":
                self.stat["closed_T"] += 1
                if self.check: self.ask_judge()
                return
            if v == "F": self.stat["counterexamples"] += 1; return
        if v == "T" or v == "F":                         # the baseline: a verdict is there, but it waits for every comparison
            a = next(x for x in range(len(self.val)) if self.val[x] is None)
        else:
            a = next(x for x in self.alloc_atoms[k] if self.val[x] is None)
        i, S, T = self.key[a]
        for value in (True, False):
            trail = []; self.set(a, value, trail)
            if not value:                                # v(S) < v(T) settles the opposite comparison
                rev = self.atoms.get((i, T, S))
                if rev is not None and self.val[rev] is None: self.set(rev, True, trail)
            if self.realisable(i): self.run()
            else: self.stat["unrealisable"] += 1
            self.undo(trail)
            if self.stopped: return


if __name__ == "__main__":
    out = []
    plan = [(2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 0), (2, 6, 0), (2, 7, 0), (2, 8, 0),
            (3, 3, 1), (3, 4, 0), (3, 5, 0), (3, 6, 0), (4, 4, 0), (4, 5, 0), (4, 6, 0)]
    for n, m, chk in plan:
        s = Search(n, m, partial=True, check_with_judge=bool(chk)); s.run()
        line = {"agents": n, "goods": m, "allocations": n ** m, "comparisons": len(s.atoms), **s.stat,
                "seconds": round(time.time() - s.t0, 1), "finished": s.stopped is None}
        out.append(line); print(json.dumps(line), flush=True)
    for n, m in ((2, 2), (2, 3), (2, 4), (3, 3)):
        s = Search(n, m, partial=False); s.run()
        line = {"baseline": "verdict only when every comparison is known", "agents": n, "goods": m, **s.stat,
                "seconds": round(time.time() - s.t0, 1), "finished": s.stopped is None}
        out.append(line); print(json.dumps(line), flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "efx_cubes_results.json"), "w"), indent=1)
