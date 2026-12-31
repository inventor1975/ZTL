# -*- coding: utf-8 -*-
"""ZFL, 2026-12-22: OPEN for want of a CHOICE is told from OPEN for want of a CHECK (the curator: "Да, добавь").
'choice' marks a statement one stipulates (which rules, which universe), so nobody is sent to verify it; the disposition does not
move, and the report gives the answer under each choice.  Both sides of every bracket tested."""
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


def answers(j):
    return {tuple(a["choice"].values()): a["disposition"] for a in j["choice"]["answers"]}


U = {"name": "u", "means": "we play by the rules of L", "status": "unverified", "choice": True}
FACT = dict(U, choice=False)
L = {"name": "l", "means": "under L it holds", "status": "refuted", "ground": "book"}
C = {"name": "c", "means": "under C it holds", "status": "verified", "ground": "book"}
H = {"name": "h", "means": "a fact", "status": "unverified"}
G = {"name": "g", "means": "the record is gone", "status": "unverified", "uncheckable": True}
CLAIM = "(u & l) | (~u & c)"

plain, marked = rep([FACT, L, C], CLAIM), rep([U, L, C], CLAIM)
check("a fact: sent to be checked, no choice named", "choice" not in plain["judge"] and "what_to_check" in plain
      and "verify ['u']" in plain["judge"]["why"])
check("a choice: the disposition does not move", marked["judge"]["disposition"] == plain["judge"]["disposition"] == "OPEN")
check("a choice: not sent to be checked", "what_to_check" not in marked and "verify ['u']" not in marked["judge"]["why"]
      and "a choice to make" in marked["judge"]["why"])
check("the answer under each choice", answers(marked["judge"]) == {("T",): "REFUTED", ("F",): "EARNED"})
check("not on credit for good", marked["judge"].get("credit") is None)
for mark, ground, want in (("verified", "chosen", "REFUTED"), ("refuted", "chosen", "EARNED")):
    made = rep([dict(U, status=mark, ground=ground, choice=False), L, C], CLAIM)
    check(f"the choice made ({mark}): the promised answer", made["judge"]["disposition"] == want)
j = rep([U], "u | ~u")["judge"]
check("a choice that does not matter: EARNED under both", j["disposition"] == "UNEARNED, CLASSICALLY TRUE"
      and set(answers(j).values()) == {"EARNED"})
r = rep([U, H], "u & h")
check("beside a fact: only the fact is to be checked", "verify ['h']" in r["judge"]["why"] and "verify ['h', 'u']" not in r["judge"]["why"])
check("beside a fact: chosen T still waits for it, chosen F refutes", answers(r["judge"]) == {("T",): "OPEN", ("F",): "REFUTED"})
j = rep([U, G], "u & g")["judge"]
check("beside a closed row: a choice can still settle it", j.get("credit") is None)
j = rep([U, G], "u <-> g")["judge"]
check("beside a closed row no choice gets around: UNREDEEMABLE", j.get("credit") == "UNREDEEMABLE")
j = rep([U, L, C, {"name": "d", "status": "defined", "ground": CLAIM, "means": "it holds by the rules chosen"}], "d")["judge"]
check("through a definition", answers(j) == {("T",): "REFUTED", ("F",): "EARNED"})
check("the string 'false' is no", "choice" not in rep([dict(U, choice="false"), L, C], CLAIM)["judge"])
many = [dict(U, name=f"u{i}") for i in range(zfl.CLOSED_CAP + 1)]
j = rep(many, " & ".join(x["name"] for x in many))["judge"]
check("past the cap: the choices named, no answers claimed", len(j["choice"]["rows"]) == zfl.CLOSED_CAP + 1 and "answers" not in j["choice"])
for bad in (dict(U, status="verified", ground="book"), dict(U, uncheckable=True)):
    r = zfl.run({"rows": [bad], "claim": "u"})
    check("refused by name", not r["ok"] and any(i["code"] == "E_CHOICE" for i in r["issues"]))
print(f"ZFL CHOICE GREEN — {N} checks")
