# The yeast cell-cycle network of Li et al. 2004 through the ZTL judge (ZFL documents). What is known for certain first:
# the paper's 7 fixed points with their basins (Table 1) and the 13-step pathway (Table 2).
#   A. the network as ONE document of names defined through each other -> the passport: how many classical models.
#   B. every one of the 2048 states as a document (the state = verified / refuted rows): the judge is asked whether the
#      next state is the one plain arithmetic of eq. 1 gives. The judge reads formulas, the plain code reads sums.
#   C. both sides of the bracket: for the 13 states of the pathway, every one-bit-wrong next state must be refused.
#   D. Tables 1 and 2 from the transitions the judge confirmed.
# Run:  ~/bin/heavy -m 2G --cores 1 python3 research/genenet/yeast_cycle.py
import itertools, json, pathlib, sys, time
from collections import Counter
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import zfl

D = json.load(open(HERE / "yeast_li2004.json"))
N, Y = D["nodes"], set(D["yellow"])
W = {n: {} for n in N}
for e in D["green"]: a, b = e.split(">"); W[b][a] = 1
for e in D["red"]: a, b = e.split(">"); W[b][a] = -1

def plain_step(s):
    """eq. 1 by arithmetic"""
    v = dict(zip(N, s)); out = []
    for n in N:
        t = sum(w * v[a] for a, w in W[n].items())
        out.append(1 if t > 0 else 0 if t < 0 else (0 if n in Y else v[n]))
    return tuple(out)

def formula(n):
    """eq. 1 for node n as a formula over the names: a disjunction of full terms over its inputs (None = never on)"""
    ins = sorted(W[n]); keep = n not in Y
    names = ins + ([n] if keep and n not in ins else [])
    terms = []
    for bits in itertools.product((0, 1), repeat=len(names)):
        v = dict(zip(names, bits)); t = sum(W[n][a] * v[a] for a in ins)
        if t > 0 or (t == 0 and keep and v[n]): terms.append("(" + " & ".join(a if v[a] else "~" + a for a in names) + ")")
    return " | ".join(terms) if terms else None

F = {n: formula(n) for n in N}

def judge(doc):
    r = zfl.run(doc)
    if not r.get("ok"): raise SystemExit(f"ZFL refused: {r.get('issues')}")
    return r["report"]

def state_rows(s):
    return [{"name": n, "status": "verified" if b else "refuted", "ground": "the-state-under-test", "means": f"{n} is on now"}
            for n, b in zip(N, s)]

# the next value of every node is its own row, DEFINED by the node's formula over the present state (a claim is capped
# at 2000 characters; a definition is where a formula belongs)
NEXT = [{"name": "next_" + n, "status": "defined", "ground": F[n], "means": f"{n} is on at the next step"} if F[n] else
        {"name": "next_" + n, "status": "refuted", "ground": "no-arrow-in-and-self-degradation", "means": f"{n} is on at the next step"}
        for n in N]

def confirmed(s, nxt):
    """does the judge EARN 'the next state is nxt'?"""
    claim = " & ".join(("next_" + n) if b else ("~next_" + n) for n, b in zip(N, nxt))
    j = judge({"rows": state_rows(s) + NEXT, "claim": claim})["judge"]
    return j["verdict"] == "T" and j["disposition"] == "EARNED"

out = {}
# A
rows = [{"name": n, "status": "defined", "ground": F[n], "means": f"{n} is on"} if F[n] else
        {"name": n, "status": "refuted", "ground": "no-arrow-in-and-self-degradation", "means": f"{n} is on"} for n in N]
rep = judge({"rows": rows, "claim": "Cln3 | ~Cln3"})
out["A_passport"] = rep["passport"]; print("A. passport:", json.dumps(rep["passport"]))
# B
t0 = time.time(); step = {}; bad = []
states = list(itertools.product((0, 1), repeat=len(N)))
for i, s in enumerate(states):
    nxt = plain_step(s)
    if confirmed(s, nxt): step[s] = nxt
    else: bad.append("".join(map(str, s)))
    if i == 15 or (i + 1) % 256 == 0: print(f"B. {i + 1}/{len(states)} states, {round(time.time() - t0)} s, not confirmed so far {len(bad)}", flush=True)
out["B_transitions_confirmed"] = len(step); out["B_not_confirmed"] = bad
# C
P = [tuple(map(int, r)) for r in D["table2_pathway"]]
wrong_accepted = 0; wrong_total = 0
for s in P:
    nxt = plain_step(s)
    for k in range(len(N)):
        w = list(nxt); w[k] = 1 - w[k]; wrong_total += 1
        if confirmed(s, tuple(w)): wrong_accepted += 1
out["C_wrong_next_states_tried"] = wrong_total; out["C_wrong_accepted"] = wrong_accepted
print(f"C. one-bit-wrong next states tried {wrong_total}, accepted by the judge {wrong_accepted}")
# D
if not bad:
    basin = Counter(); cyc = 0
    for s in states:
        seen = set()
        while s not in seen: seen.add(s); s = step[s]
        if step[s] == s: basin[s] += 1
        else: cyc += 1
    got = sorted(([b, "".join(map(str, s))] for s, b in basin.items()), reverse=True)
    want = sorted(D["table1_fixed_points"], reverse=True)
    path = all(step[P[k]] == P[k + 1] for k in range(len(P) - 1)) and step[P[-1]] == P[-1]
    out.update({"D_fixed_points": got, "D_table1_equal": got == want, "D_states_ending_in_a_cycle": cyc, "D_table2_equal": path})
    print("D. fixed points and basins:", got); print("D. Table 1 equal:", got == want, "| states ending in a cycle:", cyc, "| Table 2 equal:", path)
json.dump(out, open(HERE / "yeast_cycle_results.json", "w"), indent=1)
