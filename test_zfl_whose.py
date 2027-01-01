# -*- coding: utf-8 -*-
"""ZFL, 2027-01-01: W, somebody's will (the curator: "it belongs not in the tables but in the judge").  The cell `whose` names who decides a statement that is
still dirty because nobody has done it yet.  Nobody is sent to check it, no verdict moves, and the report says what each deed would settle and whether a
promise is enough.  Both sides of every bracket."""
import itertools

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


def deeds(j):
    return {tuple(v for k, v in d.items() if k != "then"): d["then"] for d in j["will"]["deeds"]}


W = {"name": "d", "means": "the supplier delivers on Friday", "status": "unverified", "whose": "the supplier"}
FACT = {k: v for k, v in W.items() if k != "whose"}
P = {"name": "p", "means": "it is paid", "status": "verified", "ground": "inv-17"}
H = {"name": "h", "means": "a fact", "status": "unverified"}
G = {"name": "g", "means": "the record is gone", "status": "unverified", "uncheckable": True}
C = {"name": "c", "means": "we play by these rules", "status": "unverified", "choice": True}

plain, r = rep([FACT, P], "p & d"), rep([W, P], "p & d")
check("a fact: sent to be checked, no will named", "will" not in plain["judge"] and "verify ['d']" in plain["judge"]["why"] and "what_to_check" in plain)
check("a will: no verdict moves", all(r["judge"][k] == plain["judge"][k] for k in ("verdict", "disposition")) and r["judge"]["disposition"] == "OPEN")
check("a will: nobody is sent to check it", "what_to_check" not in r and "verify ['d']" not in r["judge"]["why"] and "the supplier" in r["judge"]["why"])
check("what each deed settles", deeds(r["judge"]) == {("T",): "EARNED", ("F",): "REFUTED"})
for mark, want in (("verified", "EARNED"), ("refuted", "REFUTED")):
    done = rep([dict(FACT, status=mark, ground="delivery-note"), P], "p & d")
    check(f"the deed done ({mark}): what the report foretold", done["judge"]["disposition"] == want and "will" not in done["judge"])
j = rep([W, P], "p | d")["judge"]
check("a fact binds it: EARNED whatever is decided", j["disposition"] == "EARNED" and j["will"]["powerless"] and j["will"]["deeds"] is None)
j = rep([W], "d -> d")["judge"]
check("a promise is enough", j["disposition"] == "UNEARNED, CLASSICALLY TRUE" and j["will"]["promise"] == ["d"] and set(deeds(j).values()) == {"EARNED"})
j = rep([dict(W, whose="the crocodile")], "d <-> ~d")["judge"]
check("the crocodile: whatever he does, his word is broken", set(deeds(j).values()) == {"REFUTED"})
j = rep([W, H], "(d -> h) & (~d -> h) -> h")["judge"]
check("another name must hold too, and it is said", j["will"]["promise"] == ["d"] and "provided ['h']" in j["why"])
r = rep([W, H], "d & h")
check("beside a fact: only the fact is to be checked", "verify ['h']" in r["judge"]["why"] and "verify ['d', 'h']" not in r["judge"]["why"])
check("beside a fact: done, it still waits for the fact", deeds(r["judge"]) == {("T",): "still open", ("F",): "REFUTED"})
j = rep([W, G], "d & g")["judge"]
check("beside a closed row: a deed can still settle it", j.get("credit") is None)
j = rep([W, G], "d <-> g")["judge"]
check("beside a closed row no deed gets around: UNREDEEMABLE", j.get("credit") == "UNREDEEMABLE")
j = rep([W, C], "d & c")["judge"]
check("beside a choice: both named, each in its own words", j["choice"]["rows"] == ["c"] and j["will"]["owners"] == {"d": "the supplier"})
j = rep([W, P, {"name": "k", "status": "defined", "ground": "p & d", "means": "the deal is done"}], "k")["judge"]
check("through a definition", deeds(j) == {("T",): "EARNED", ("F",): "REFUTED"})
j = rep([W, {"name": "L", "status": "defined", "ground": "~Tr(L) & d", "means": "a loop"}], "L | d")["judge"]
check("beside a loop it answers and does not crash", j["will"]["owners"] == {"d": "the supplier"})
check("an empty cell is no will", "will" not in rep([dict(W, whose="  "), P], "p & d")["judge"])
two = [dict(W, name=n, whose=w) for n, w in (("a", "Anna"), ("b", "Boris"))]
check("two wills", deeds(rep(two, "a & b")["judge"]) == {("T", "T"): "EARNED", ("T", "F"): "REFUTED", ("F", "T"): "REFUTED", ("F", "F"): "REFUTED"})
many = [dict(W, name=f"u{i}") for i in range(8)]
j = rep(many, " & ".join(x["name"] for x in many))["judge"]
check("past the cap: the owners named, no deeds claimed", len(j["will"]["owners"]) == 8 and j["will"]["deeds"] is None and "not examined" in j["why"])
for bad in (dict(W, status="verified", ground="book"), dict(W, uncheckable=True), dict(W, choice=True), dict(W, value="5"), dict(W, status="defined", ground="p")):
    r = zfl.run({"rows": [bad, P], "claim": "p | d"})
    check("refused by name", not r["ok"] and any(i["code"] == "E_WHOSE" for i in r["issues"]))
# the owner's name changes nothing but the words, over every small claim
claims = [f"{x} {o} {y}" for x in ("d", "~d", "(d & h)", "(d -> p)") for y in ("h", "p", "~h", "(h | d)") for o in ("&", "|", "->", "<->")]
for c in claims:
    a, b = rep([FACT, P, H], c)["judge"], rep([W, P, H], c)["judge"]
    check(f"no verdict moves: {c}", all(a.get(k) == b.get(k) for k in ("verdict", "disposition", "grade", "credit", "if_stable")))
print(f"ZFL WHOSE GREEN — {N} checks")
