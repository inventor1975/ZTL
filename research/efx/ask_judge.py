# -*- coding: utf-8 -*-
"""
THE WHOLE QUESTION, ASKED OF THE JUDGE AS ONE DOCUMENT (the curator, 2026-12-24: «судья сам всё вычислит и выдаст.
Всё, что нужно, - спросить его»).

Rows: what each agent gives for each good - a number nobody has fixed: any value in [0, 1] (status unverified).
One defined row per allocation: "this allocation is EFX" (its comparisons joined by &).
Claim: some allocation is EFX (the rows joined by |).  The judge is asked nothing else; its whole report is printed.

Run:  python3 research/efx/ask_judge.py N M
"""
import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import zfl                                                      # noqa: E402


def document(n, m, status="unverified", value="[0,1]"):
    rows = [dict({"name": f"v{i+1}_{g+1}", "value": value, "status": status, "means": f"what agent {i+1} gives for good {g+1}"},
                 **({"ground": "given"} if status == "verified" else {})) for i in range(n) for g in range(m)]
    tot = lambda i, goods: " + ".join(f"v{i+1}_{g+1}" for g in goods) if goods else "0"
    names = []
    for k, owners in enumerate(itertools.product(range(n), repeat=m)):
        B = [[g for g in range(m) if owners[g] == i] for i in range(n)]
        cmp = [f"({tot(i, B[i])} >= {tot(i, [h for h in B[j] if h != g])})" for i in range(n) for j in range(n) if i != j for g in B[j] if len(B[j]) > 1]
        name = "efx_" + "".join(str(o + 1) for o in owners); names.append(name)
        rows.append({"name": name, "status": "defined", "ground": " & ".join(cmp) if cmp else "0 >= 0",
                     "means": "the allocation " + "".join(str(o + 1) for o in owners) + " (good by good: who gets it) is EFX"})
    return {"rows": rows, "claim": " | ".join(names)}


if __name__ == "__main__":
    n, m = int(sys.argv[1]), int(sys.argv[2])
    doc = document(n, m); t = time.time()
    r = zfl.run(doc); dt = time.time() - t
    print(f"{n} agents, {m} goods: {len(doc['rows'])} rows, claim of {len(doc['claim'])} characters, {dt:.2f} s")
    if not r.get("ok"):
        print("REFUSED:", [(i.get("code"), (i.get("message") or "")[:200]) for i in r.get("issues", []) if i.get("level") == "error"][:4])
    else:
        rep = r["report"]; print("sections:", list(rep.keys()))
        for k, v in rep.items():
            if k != "receipt": print(f"--- {k}:", json.dumps(v, ensure_ascii=False, default=str)[:900])
