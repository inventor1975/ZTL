# -*- coding: utf-8 -*-
"""ZFL, 2026-12-24: two hints of the report, no verdict moved (the curator: "если шероховатость, то подправь судью").
1. A claim that rests on an UNDERDETERMINED component stays OPEN, and the report now gives the answer under each
   stipulation (each classical model of the component), as it does for a row marked `choice`.
2. `what_to_check` reads the claim the judge read: asked through defined rows it names the inputs, not the formula.
MEASURED on dilemmas/toxin.py (R2) and dilemmas/induction.py (C). Both sides of every bracket tested."""
import zfl

N = 0


def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1


def rep(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    check(f"accepted: {claim}", r["ok"])
    return r["report"]


def D(n, g): return {"name": n, "status": "defined", "ground": g, "means": n}
def Z(n): return {"name": n, "status": "unverified", "means": n}
def fact(n, yes): return {"name": n, "status": "verified" if yes else "refuted", "ground": "book", "means": n}
def answers(j): return {tuple(a["stipulation"].items()): a["disposition"] for a in j["stipulation"]["answers"]}


# ---- 1. the answer under each stipulation
PAIR = [D("d", "i"), D("i", "d"), D("m", "i")]                       # a truth-teller pair and a name downstream of it
j = rep(PAIR, "m <-> d")["judge"]
check("the disposition does not move", j["disposition"] == "OPEN")
check("the component is named", j["stipulation"]["components"] == [["d", "i"]])
check("the same under either stipulation", answers(j) == {(("d", "T"), ("i", "T")): "EARNED", (("d", "F"), ("i", "F")): "EARNED"})
check("the reason says it", "under each stipulation: d & i gives EARNED, ~d & ~i gives EARNED" in j["why"])
j = rep(PAIR, "m")["judge"]
check("the other side: the stipulations disagree", j["disposition"] == "OPEN"
      and answers(j) == {(("d", "T"), ("i", "T")): "EARNED", (("d", "F"), ("i", "F")): "REFUTED"})
j = rep(PAIR + [Z("k")], "m & k")["judge"]
check("a dirty input beside it is not settled by a stipulation",
      answers(j) == {(("d", "T"), ("i", "T")): "OPEN", (("d", "F"), ("i", "F")): "REFUTED"})
j = rep([D("a", "~a")], "a")["judge"]
check("a paradox has no stipulation: no section", "stipulation" not in j)
j = rep([Z("k"), D("m", "k")], "m")["judge"]
check("no underdetermined name: no section", "stipulation" not in j and j["disposition"] == "OPEN")
j = rep([fact("k", True), D("d", "i & k"), D("i", "d")], "d")["judge"]
check("a settled surrounding leaves the pair underdetermined", len(j["stipulation"]["answers"]) == 2)
j = rep([fact("k", False), D("d", "i & k"), D("i", "d")], "~d")["judge"]
check("the surrounding refuted: grounded, nothing to stipulate", j["disposition"] == "EARNED" and "stipulation" not in j)
two = PAIR + [D("p", "q"), D("q", "p")]
j = rep(two, "d & p")["judge"]
check("two components: every pair of models", len(j["stipulation"]["answers"]) == 4
      and sorted(a["disposition"] for a in j["stipulation"]["answers"]) == ["EARNED", "REFUTED", "REFUTED", "REFUTED"])
j = rep(two, "d")["judge"]
check("only the components the claim rests on", j["stipulation"]["components"] == [["d", "i"]])
many = [r for k in range(4) for r in (D(f"a{k}", f"b{k}"), D(f"b{k}", f"a{k}"))]          # 2^4 = 16 stipulations
j = rep(many, " & ".join(f"a{k}" for k in range(4)))["judge"]
check("past the cap: counted, not listed", "answers" not in j["stipulation"] and "16 stipulations" in j["stipulation"]["not_listed"]
      and 16 > zfl.STIPULATION_CAP)

# ---- 2. the reverse pass reads the claim the judge read
ROWS = [fact("ra", False), fact("rb", True), Z("w2"), Z("w3"), Z("w4"),
        D("t4", "rb | (~rb & w4)"), D("t3", "(ra & t4) | (~ra & w3)"), D("t2", "(rb & t3) | (~rb & w2)")]
r = rep(ROWS, "t2")
check("still OPEN", r["judge"]["disposition"] == "OPEN")
check("through defined rows: the one input that decides", r["what_to_check"]["SETTLED"]["guaranteed"] == [["w3"]])
check("no defined name is offered for checking", all("t2" not in s for k in r["what_to_check"].values() for s in k["guaranteed"] + k["possible"]))
flat = rep([x for x in ROWS if x["status"] != "defined"], r["judge"]["claim_inlined"])
check("the same sets as the written-out claim gives", flat["what_to_check"] == r["what_to_check"])
r = rep(ROWS, "t2 & w2")
check("the other side: an input the claim does read is kept", r["what_to_check"]["SETTLED"]["guaranteed"] == [["w2", "w3"]])
r = rep(PAIR, "m")
check("a cycle is not written out: the section is as before", "claim_inlined" not in r["judge"])
print(f"ZFL STIPULATION GREEN — {N} checks")
