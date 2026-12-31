# -*- coding: utf-8 -*-
"""
Backward induction: the centipede (Rosenthal 1981) and the traveler's dilemma (Basu 1994).

The reasoning "from the end to the start": the last mover takes, so the one before takes, ... so the first mover
takes at once and both get almost nothing; two travelers who may claim 2..100 both claim 2. Every step is sound and
the result is disputed (Aumann 1995 for; Reny, Bicchieri, Binmore, Stalnaker against or qualifying).

The laying and the prediction were written and frozen first: induction.PREDICTION.md (+ .sha256). The stand asks the
corpus's question - WHO PAID for each step - with the premise "the players are rational" laid as rows of its own.

MEASURED 2026-12-24 (prediction frozen first; 13 lines, 11 hold, 2 half-misses):
  A   rational at every node, four separate premises all granted: `t1` EARNED, "node 2 is reached" REFUTED.
  A'  any ONE of the four left dirty: `t1` OPEN (4 of 4).
  B   rational as a property of the player (one name for nodes 1 and 3, one for 2 and 4), both dirty:
      "node 2 is reached -> the premise is false" is UNEARNED, CLASSICALLY TRUE - true classically, not earned.
  C   at node 2, B's own ledger (rB granted, rA refuted by what B has just seen): `t2`, the induction's own step,
      is OPEN; it rests on w3 alone (X: w3 granted -> t2 EARNED, w3 refused -> ~t2 EARNED, w2 and w4 still dirty).
      HALF-MISS (L4): I predicted the "why" line would name w3; it lists every dirty name present (w2, w3, w4).
      The minimal answer is the report's own section `what_to_check`: asked with the definitions substituted it
      says [w3]; asked through defined rows it stops at the defined name ([t2]) and does not go down to w3.
  C'  the same moment with rationality per node (r1 refuted, r2..r4 granted): `t2` EARNED.
  No PARADOX or UNDERDETERMINED component anywhere: unlike the surprise examination, there is no liar here. One
  word, "rational", with two grounds - per node or per player; each side's conclusion is earned on its own ground.
  N1  "take exactly when the next mover takes": 10 of 10 comparisons EARNED (HALF-MISS: I had counted nine).
  N2  doubling centipede: push and take are worth the same when the other takes with chance exactly 6/7 (solved).
  N3  traveler: 99 never worse than 100: 99 of 99 EARNED.
  N4  every later step: EARNED against the claims the earlier steps left (97 of 97), REFUTED against the one
      claim just removed (97 of 97). Each step is paid by the step before it: 98 receipts in a chain.
  N5  of 4950 pairs of claims only (2, 2) has no gainful move; the gainful move of each other pair: 4949 EARNED.
  N6  claiming 100 pays more than claiming 2 against every claim 7..99; equal at 6 (solved).
  N7  the step for all claims at once, the claim written twice: EARNED.

WHAT THIS IS NOT: a verdict for either side. The search for equilibria is plain arithmetic; the judge checks.

Run:  python3 dilemmas/induction.py
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import zfl                                                      # noqa: E402

OUT = []

def logic(tag, rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):
        a = {"refused": [i.get("code") for i in r.get("issues", []) if i.get("level") == "error"]}
    else:
        rep = r["report"]; j = rep["judge"]
        a = {"disposition": j["disposition"], "why": j.get("why"),
             "kinds": sorted({c["kind"] for c in (rep.get("passport") or [])})}
    OUT.append({"tag": tag, "claim": claim, **a}); return a

def number(tag, rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):
        a = {"refused": [i.get("code") for i in r.get("issues", []) if i.get("level") == "error"]}
    else:
        n = r["report"]["numeric"]
        a = {"disposition": n["disposition"],
             "solved": {k: (v["lo"] if v.get("pinned") else [v.get("lo"), v.get("hi")]) for k, v in (n.get("solved") or {}).items()}}
    OUT.append({"tag": tag, "claim": claim, **a}); return a

def known(n, v, means): return {"name": n, "value": str(v), "means": means, "status": "verified", "ground": "the-rules"}
def unknown(n, means): return {"name": n, "value": "?", "means": means, "status": "unverified"}

# ---------------------------------------------------------------- the centipede, logic
M = {"r": "the mover at node %s is rational", "w": "a mover who is not rational takes at node %s", "t": "at node %s the mover takes"}
def fact(n, yes, means, g): return {"name": n, "status": "verified" if yes else "refuted", "ground": g, "means": means}
def dirty(n, means): return {"name": n, "status": "unverified", "means": means}

def centipede(r):
    """r: the four names of the rationality premise at nodes 1..4 (rows for them are supplied by the caller)."""
    rows = [dirty(f"w{k}", M["w"] % k) for k in (1, 2, 3, 4)]
    rows.append({"name": "t4", "status": "defined", "ground": f"{r[3]} | (~{r[3]} & w4)", "means": M["t"] % 4})
    for k in (3, 2, 1):
        rows.append({"name": f"t{k}", "status": "defined", "ground": f"({r[k-1]} & t{k+1}) | (~{r[k-1]} & w{k})", "means": M["t"] % k})
    return rows

NODE = ["r1", "r2", "r3", "r4"]; PLAYER = ["rA", "rB", "rA", "rB"]
def rr(n, status):
    means = (M["r"] % n[1]) if n[1].isdigit() else f"player {n[1]} is rational"
    return dirty(n, means) if status is None else fact(n, status, means, "granted" if status else "seen-at-node-2")

def run_logic():
    A = [rr(n, True) for n in NODE] + centipede(NODE)
    print("A   node by node, all granted:      t1 ->", logic("A", A, "t1")["disposition"], "| ~t1 ->", logic("A", A, "~t1")["disposition"])
    for miss in NODE:
        a = logic("A'-" + miss, [rr(n, None if n == miss else True) for n in NODE] + centipede(NODE), "t1")
        print(f"A'  {miss} is a missing receipt:          t1 ->", a["disposition"], "|", (a["why"] or "")[:110])
    B = [rr("rA", None), rr("rB", None)] + centipede(PLAYER)
    a = logic("B", B, "~t1 -> ~(rA & rB)")
    print("B   player by player, both dirty:   'node 2 reached -> the premise is false' ->", a["disposition"], "|", (a["why"] or "")[:150])
    C = [rr("rA", False), rr("rB", True)] + centipede(PLAYER)
    a = logic("C", C, "t2"); print("C   at node 2, B's ledger:          t2 ->", a["disposition"], "|", (a["why"] or "")[:150])
    a3 = logic("C", C, "t3"); print("                                    t3 ->", a3["disposition"], "|", (a3["why"] or "")[:150])
    C2 = [rr("r1", False), rr("r2", True), rr("r3", True), rr("r4", True)] + centipede(NODE)
    print("C'  at node 2, node by node:        t2 ->", logic("C'", C2, "t2")["disposition"])
    # EXTRA, added after the predicted runs were read: is w3 alone what C's t2 rests on (w2, w4 left dirty)?
    for yes in (True, False):
        X = [rr("rA", False), rr("rB", True)] + [r for r in centipede(PLAYER) if r["name"] != "w3"] + [fact("w3", yes, M["w"] % 3, "stipulated")]
        print(f"X   C with w3 {'granted' if yes else 'refused'}, w2 and w4 dirty:  {'t2' if yes else '~t2'} ->",
              logic("X", X, "t2" if yes else "~t2")["disposition"])
    kinds = sorted({k for o in OUT for k in o.get("kinds", [])})
    print("    component kinds seen in the logic documents:", kinds)

# ---------------------------------------------------------------- the centipede, numbers
def run_centipede_numbers():
    pay = {"take1": (1, 0), "take2": (0, 2), "take3": (3, 1), "take4": (2, 4), "none": (4, 3)}
    # (node, mover index, what the mover gets by taking, what by pushing in each continuation, pushing must be: worse/better)
    cmp = [(4, 1, "take4", "none", "<"), (3, 0, "take3", "take4", "<"), (3, 0, "take3", "none", ">"),
           (2, 1, "take2", "take3", "<"), (2, 1, "take2", "take4", ">"), (2, 1, "take2", "none", ">"),
           (1, 0, "take1", "take2", "<"), (1, 0, "take1", "take3", ">"), (1, 0, "take1", "take4", ">"), (1, 0, "take1", "none", ">")]
    # the prediction counted nine: at node 1 the frozen text lists t2, ~t2&t3, ~t2&~t3&t4, none = four; ten in all
    tally = {}
    for node, who, take, cont, sign in cmp:
        a = number("N1", [known("push", pay[cont][who], f"what the mover at node {node} gets by pushing, the game ending by {cont}"),
                          known("take", pay[take][who], f"what the mover at node {node} gets by taking")], f"push {sign} take")
        tally[a["disposition"]] = tally.get(a["disposition"], 0) + 1
    print("N1  'take exactly when the next mover takes', the comparisons:", tally, f"of {len(cmp)}")
    a = number("N2", [unknown("p", "the chance that the other takes at the next node")], "2*p + 16*(1 - p) == 4")
    b = number("N2", [{"name": "p", "value": "[0,0.85]", "means": "the chance that the other takes", "status": "verified", "ground": "a-belief"}],
               "2*p + 16*(1 - p) > 4")
    print("N2  doubling centipede: the chance at which push = take:", a["disposition"], a["solved"], "| push better for p in [0, 0.85]:", b["disposition"])

# ---------------------------------------------------------------- the traveler's dilemma
def F(x, y): return x if x == y else (x + 2 if x < y else y - 2)
def Ftext(xn, yn, x, y): return xn if x == y else (f"{xn} + 2" if x < y else f"{yn} - 2")

def no_worse(lo, hi, y):
    """the judge on: claiming lo pays no less than claiming hi, against the claim y"""
    return number("T", [known("lo", lo, "the lower claim"), known("hi", hi, "the higher claim"), known("y", y, "the other's claim")],
                  f"{Ftext('lo', 'y', lo, y)} >= {Ftext('hi', 'y', hi, y)}")["disposition"]

def run_traveler():
    t = {}
    for y in range(2, 101): d = no_worse(99, 100, y); t[d] = t.get(d, 0) + 1
    print("N3  99 never worse than 100, against 2..100:", t)
    inside, edge = {}, {}
    for j in range(2, 99):
        lo, hi = 100 - j, 101 - j
        ds = {no_worse(lo, hi, y) for y in range(2, hi + 1)}
        k = "all EARNED" if ds == {"EARNED"} else str(sorted(ds)); inside[k] = inside.get(k, 0) + 1
        d = no_worse(lo, hi, hi + 1); edge[d] = edge.get(d, 0) + 1
    print("N4  step j = 2..98, against the claims the earlier steps left:", inside, "| against the one claim just removed:", edge)
    eq, tally = [], {}
    for x, y in itertools.combinations_with_replacement(range(2, 101), 2):
        move = next(((i, z) for i in (0, 1) for z in range(2, 101)
                     if F(z, (x, y)[1 - i]) > F((x, y)[i], (x, y)[1 - i])), None)
        if move is None: eq.append((x, y)); continue
        i, z = move; mine, other = (x, y)[i], (x, y)[1 - i]
        a = number("N5", [known("mine", mine, "my claim"), known("other", other, "the other's claim"), known("z", z, "my new claim")],
                   f"{Ftext('z', 'other', z, other)} > {Ftext('mine', 'other', mine, other)}")
        tally[a["disposition"]] = tally.get(a["disposition"], 0) + 1
    print("N5  pairs with no gainful move (plain arithmetic):", eq, "| the judge on the gainful move of each other pair:", tally)
    a = number("N6", [{"name": "y", "value": "[7,99]", "means": "the other's claim", "status": "verified", "ground": "a-belief"}], "y - 2 > 4")
    b = number("N6", [unknown("y", "the other's claim at which claiming 100 and claiming 2 pay the same")], "y - 2 == 4")
    print("N6  claiming 100 pays more than claiming 2 against 7..99:", a["disposition"], "| equal at:", b["disposition"], b["solved"])
    a = number("N7", [{"name": "y", "value": "[3,100]", "means": "the other's claim", "status": "verified", "ground": "the-rules"}], "(y - 1) + 2 > y")
    print("N7  the step for all claims at once, the claim written twice:", a["disposition"])

if __name__ == "__main__":
    run_logic(); run_centipede_numbers(); run_traveler()
    json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "induction.results.json"), "w"), indent=0)
    print("documents judged:", len(OUT))
