"""ZFL, 2026-12-09: two things a document could not say, found by an AI grounder on our own articles.
1. LAWS in degrees - formulas that hold with probability 1 (the lottery's "exactly one ticket wins").
2. 'uncheckable' - a statement no act can check any more (Girard: the accused is dead); a claim that no remaining
   check can settle is UNREDEEMABLE. Both sides of every bracket tested."""
import itertools
import zfl

N = 0
def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1

T5 = [{"name": f"t{i}", "status": "verified", "ground": "rules", "degree": "4/5", "means": f"ticket {i} loses"}
      for i in range(1, 6)]
ONE = "~(t1&t2&t3&t4&t5) & " + " & ".join(f"(t{i}|t{j})" for i, j in itertools.combinations(range(1, 6), 2))
def deg(claim, laws=None, **kw):
    d = dict({"rows": T5, "claim": claim, "need": "3/4"}, **kw)
    if laws is not None:
        d["laws"] = laws
    r = zfl.run(d)
    check(f"accepted: {claim}", r["ok"])
    return r["report"]["degree"]

# --- laws
g = deg("t1&t2&t3&t4&t5")
check("no law: all lose [0, 4/5], OPEN", g["interval"] == ["0", "4/5"] and g["verdict"] == "OPEN")
g = deg("t1&t2&t3&t4&t5", [{"formula": ONE, "status": "verified", "ground": "rules"}])
check("verified law: all lose 0, REFUTED", g["interval"] == ["0", "0"] and g["verdict"] == "REFUTED")
g = deg("t1&t2", [{"formula": ONE, "status": "verified", "ground": "rules"}])
check("verified law: tickets 1 and 2 both lose = 3/5", g["interval"] == ["3/5", "3/5"])
g = deg("t1&t2&t3&t4&t5", [ONE])
check("told law: ON CREDIT, the law named", g["verdict"] == "ON CREDIT" and g["rests_on_told"][0].startswith("law "))
g = deg("t1", [ONE])
check("told law that does not bear: EARNED", g["verdict"] == "EARNED" and "rests_on_told" not in g)
g = deg("t1", ["t1|~t1"])
check("a tautology changes nothing", g["interval"] == ["4/5", "4/5"])
r = zfl.run({"rows": T5, "claim": "t1", "laws": ["~t1"]})
check("a law against the degrees is refused by name", "contradict the laws" in r["report"]["degree"]["refused"])
r = zfl.run({"rows": T5, "claim": "t1", "laws": [ONE], "independent": True})
check("laws with independence: refused, not guessed", "independence" in r["report"]["degree"]["refused"])
for bad, word in ((["x | t1"], "no row"), (["V = I*R"], "equation"), ([{"formula": "t1|t2", "status": "verified"}],
                  "ground"), ("nonsense", "list"), ([{"formula": "t1", "status": "maybe"}], "verified")):
    r = zfl.run({"rows": T5, "claim": "t1", "laws": bad})
    check(f"bad law refused: {bad}", not r["ok"] and any(i["code"] == "E_LAW" and word in i["hint"] for i in r["issues"]))
r = zfl.run({"rows": [{"name": "z", "status": "unverified", "means": "z"}], "claim": "z", "laws": ["z"]})
check("a law over a dirty statement: refused by name", "read anew" in r["report"]["degree"]["refused"])
r = zfl.run({"rows": T5, "claim": "t1", "laws": [ONE]})
check("the judge's verdict does not read laws", r["report"]["judge"]["disposition"] ==
      zfl.run({"rows": T5, "claim": "t1"})["report"]["judge"]["disposition"])

# --- uncheckable
G = {"name": "g", "means": "the accused was guilty", "status": "unverified", "uncheckable": True}
H = {"name": "h", "means": "h", "status": "unverified"}
def judge(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    check(f"accepted: {claim}", r["ok"])
    return r["report"]
j = judge([dict(G, uncheckable=False)], "g")["judge"]
check("alive: OPEN, redeemable, sent to be checked", j.get("credit") is None)
rep = judge([G], "g")
check("dead: UNREDEEMABLE, not sent to be checked", rep["judge"].get("credit") == "UNREDEEMABLE"
      and rep["judge"]["unredeemable"] == ["g"] and "what_to_check" not in rep)
check("the receipt carries it", rep["receipt"]["verdict"]["credit"] == "UNREDEEMABLE")
check("through a definition", judge([G, {"name": "p", "status": "defined", "ground": "g", "means": "p"}],
                                    "p")["judge"].get("credit") == "UNREDEEMABLE")
check("g <-> h: no check of h settles it", judge([G, H], "g <-> h")["judge"].get("credit") == "UNREDEEMABLE")
check("g | h: checking h may earn it - redeemable", judge([G, H], "g | h")["judge"].get("credit") is None)
check("g & h: checking h may refute it - redeemable", judge([G, H], "g & h")["judge"].get("credit") is None)
check("the string 'false' is no", judge([dict(G, uncheckable="false")], "g")["judge"].get("credit") is None)
r = zfl.run({"rows": [dict(G, status="verified", ground="trial")], "claim": "g"})
check("only on an unverified row", not r["ok"] and any(i["code"] == "E_UNCHECKABLE" for i in r["issues"]))
print(f"ZFL LAWS AND UNCHECKABLE GREEN — {N} checks")
