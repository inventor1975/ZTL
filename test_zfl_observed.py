# -*- coding: utf-8 -*-
"""ZFL, 2027-01-01: the document's `observed` field - the claim's result is already known, so what were its dirty inputs?
(zdetective.py; the curator's question.) Both sides: what is said, and what must not move or be said."""
import json

import zfl

N = 0


def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1


def row(name, status="unverified", **k):
    return dict({"name": name, "means": f"{name} holds", "status": status,
                 "ground": "" if status == "unverified" else "log"}, **k)


def run(rows, claim, observed=None, **doc):
    d = dict({"rows": rows, "claim": claim}, **doc)
    return zfl.run(d if observed is None else dict(d, observed=observed))


def back(rows, claim, observed, **doc):
    r = run(rows, claim, observed, **doc)
    check(f"accepted: {claim} {observed}", r["ok"])
    return r["report"]["inputs_from_result"]


DOOR = [row("key", "refuted"), row("pick")]
b = back(DOOR, "key | pick", "world:T")
check("the door is open, no key: the pick", b["outcome"] == "RECOVERED" and b["inputs"]["pick"]["could_be"] == ["T"])
check("said in words, and said not to be a check", "pick was T" in b["read_as"] and "do not mark them verified" in b["not_a_check"])
AB = [row("a", "verified"), row("b")]
check("a fact F is sharp", back(AB, "a & b", "world:F")["inputs"]["b"]["could_be"] == ["F"])
check("a verdict F is blurred", back(AB, "a & b", "judge:F")["inputs"]["b"]["could_be"] == ["F", "Z"])
check("caught moving", back([row("b")], "b & ~b", "world:T")["moved"]["surely"] == ["b"])
check("a clean input against the fact", back([row("a", "refuted"), row("b")], "a & b", "world:T")["outcome"] == "IMPOSSIBLE")

plain, seen = run(DOOR, "key | pick"), run(DOOR, "key | pick", "world:T")
check("without the field there is no section", "inputs_from_result" not in plain["report"])
check("nothing else in the report moves", {k: v for k, v in seen["report"].items() if k != "inputs_from_result"} == plain["report"])
check("read, so not reported as unread", not any(i["code"] == "W_UNREAD_FIELD" for i in seen["issues"]))

b = back(DOOR + [row("open", "defined", ground="key | pick")], "open", "world:T")
check("through a definition: the input is named, not the defined row", list(b["inputs"]) == ["pick"])
b = back([row("l", "defined", ground="~l"), row("p")], "l | p", "world:T")
check("a self-referential row is no input: refused, said", "refused" in b and "'l'" in b["refused"])
check("a claim about numbers: refused, said",
      "refused" in back([row("x", "verified", value="3"), row("y", value="4")], "x < y", "world:T"))
b = back([row("a", "refuted"), row("g", uncheckable=True)], "a | g", "world:T")
check("what can no longer be checked can still be found from the result", b["inputs"]["g"]["could_be"] == ["T"])

ROOF = [row("roof", check_cost="50"), row("log", check_cost="1")]
b = back(ROOF, "roof <-> log", "world:T")["still_to_check"]
check("the cheap one is checked, the dear one computed", b["worst_case"]["cost"] == "1" and b["worst_case"]["plan"]["check"] == "log"
      and b["never_asked"] == ["roof"] and b["without_the_result"]["cost"] == "51" and "no check needed: roof" in b["worst_case"]["read_as"])
b = back([row("roof", uncheckable=True), row("log")], "roof | log", "world:T")["still_to_check"]
check("one that can not be checked and not computed is not asked for", b["worst_case"]["plan"]["check"] == "log")
b = back([row("a", uncheckable=True), row("b", uncheckable=True)], "a | b", "world:T")["still_to_check"]
check("nothing that can be checked: both stay unknown, neither is called computed", b["never_asked"] == [] and b["left_unknown"] == ["a", "b"]
      and "stays unknown: a, b" in b["worst_case"]["read_as"])
check("the premise stands in the plan's own words", "one value of each input" in b["worst_case"]["read_as"])
BCD = [row("b"), row("c"), row("d")]
check("an input moved: no plan is made for it", back(BCD, "(b & ~b) & (c | d)", "world:T")["outcome"] == "CHANGED BETWEEN READS"
      and "still_to_check" not in back(BCD, "(b & ~b) & (c | d)", "world:T"))
check("the judge's F of a bare input leaves the mark", back([row("a")], "a", "judge:F")["inputs"]["a"]["could_be"] == ["F", "Z"])
for dear in ("1e4300", "1e30000000", "9" * 60):
    r = run([row("a", check_cost=dear), row("b")], "a | b", "world:T")
    check(f"a monstrous cost is refused at the door: {dear[:12]}", not r["ok"])
check("a large one is read", back([row("a", check_cost="1e30"), row("b")], "a | b", "world:T")["still_to_check"]["worst_case"]["plan"]["check"] == "b")
check("everything recovered: nothing to check, no plan", "still_to_check" not in back(DOOR, "key | pick", "world:T"))
check("a verdict is no fact about the inputs: no plan", "still_to_check" not in back(ROOF, "roof | log", "judge:F"))

for bad in ("T", "world", "world:Z", "me:T", "world:T:F", True):
    r = run(DOOR, "key | pick", bad)
    check(f"refused at the door: {bad!r}", not r["ok"] and [i["code"] for i in r["issues"] if i["level"] == "error"] == ["E_OBSERVED"])
check("no claim, no result of it", any(i["code"] == "E_OBSERVED" for i in run([row("a")], "", "world:T")["issues"]))
check("case and spaces are forgiven", back(DOOR, "key | pick", " World : t ")["outcome"] == "RECOVERED")
check("empty means absent", all("inputs_from_result" not in run(DOOR, "key | pick", e)["report"] for e in ("", None, False)))
field = [c for c in zfl.form_spec("en")["document"] if c["key"] == "observed"]
check("the language page shows it", len(field) == 1 and "inputs_from_result" in field[0]["help"])
json.dumps(seen)                                                  # the answer travels as JSON
print(f"ZFL OBSERVED GREEN — {N} checks")
