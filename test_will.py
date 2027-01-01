#!/usr/bin/env python3
"""W, THE WILL, in the judge (DRAFT, branch `will`): it may change the advice and must not change a verdict.
Every sentence the judge says about a will is checked here against brute force over two-valued logic, which knows nothing of the judge."""
import itertools, sys
import ztljudge as J
from ztl import T, F, Z
B = (T, F); bad = []
def check(ok, what, *more):
    if not ok: bad.append(what); print("  ✗", what, *more)
CL = {"~": lambda a: T if a == F else F, "&": lambda a, b: T if a == b == T else F, "|": lambda a, b: T if T in (a, b) else F,
      "->": lambda a, b: T if a == F or b == T else F, "^": lambda a, b: T if a != b else F, "<->": lambda a, b: T if a == b else F}
def text(f): return f if isinstance(f, str) else f"~({text(f[1])})" if f[0] == "~" else f"({text(f[1])}) {f[0]} ({text(f[2])})"
def names(f): return [f] if isinstance(f, str) else [a for s in f[1:] for a in names(s)]
def reads(f, env, fresh):
    """the values the formula can show: a name in `fresh` is answered anew at every occurrence, any other has its one value"""
    if isinstance(f, str): return frozenset(B) if f in fresh else frozenset([env[f]])
    return frozenset(CL[f[0]](*c) for c in itertools.product(*(reads(s, env, fresh) for s in f[1:])))
d1 = ["p", "q"] + [("~", a) for a in "pq"] + [(o, a, b) for o in ("&", "|", "->", "^", "<->") for a in "pq" for b in "pq"]
POOL = [(o, a, b) for o in ("&", "|", "->", "^", "<->") for a in d1 for b in d1] + [("~", a) for a in d1 if not isinstance(a, str)]
SAME = ("verdict", "grade", "disposition", "forced", "joint", "if_stable", "unverified", "absent", "forgone", "marking")
n = {"cases": 0, "powerless": 0, "promise": 0, "deeds": 0}
for f in POOL:
    t, ns = text(f), names(f); own = sorted(set(ns))
    for c in itertools.product((T, F, Z), repeat=len(own)):
        m = dict(zip(own, c)); dirty = [a for a in own if m[a] == Z]
        if not dirty: continue
        plain = J.judge(t, m)
        for k in range(1, len(dirty) + 1):
            for ws in itertools.combinations(dirty, k):
                r = J.judge(t, m, will={a: "somebody" for a in ws}); w = r["will"]; n["cases"] += 1
                check(all(r[x] == plain[x] for x in SAME), "a verdict moved", t, m, ws)
                check("will" not in plain, "the plain answer has a new field")
                check(w["powerless"] == (len(reads(f, m, dirty)) == 1), "powerless is wrong", t, m, ws)
                check(not (set(ws) & set(w["verify"])), "it sends one to verify a will", t, m, ws)
                check(f"verify {list(ws)}" not in r["why"], "the words still say: verify the will", t, r["why"])
                n["powerless"] += w["powerless"]
                if w["promise"] is not None:
                    # the promise kept: those wills, and the other repeated dirty names, have one value; everything else is read anew
                    steady = r["if_stable"]; got = set()
                    for v in itertools.product(B, repeat=len(steady)):
                        got |= reads(f, {**m, **dict(zip(steady, v))}, [a for a in dirty if a not in steady])
                    check(got == {T if r["disposition"] == J.CLASSICALLY_TRUE else F}, "the promise does not settle it", t, m, ws, got)
                    check(set(w["promise"]) == set(steady) & set(ws), "the wrong people are asked to promise", t, m, ws)
                    others = [a for a in steady if a not in ws]
                    check(all(a in r["why"].split("somebody")[-1] for a in others), "it hides that another name must hold too", t, r["why"])
                    n["promise"] += 1
                if w["deeds"] is not None:
                    check(len(w["deeds"]) == 2 ** len(ws), "a deed is missing", t)
                    for d in w["deeds"]:
                        s = reads(f, {**m, **{a: d[a] for a in ws}}, [a for a in dirty if a not in ws])
                        check(d["then"] == ("EARNED" if s == {T} else "REFUTED" if s == {F} else "still open"), "a deed is misjudged", t, m, d, s)
                        n["deeds"] += 1
print(f"  {n['cases']} cases, two-valued brute force: no verdict moved; powerless in {n['powerless']}, a promise read in {n['promise']}, deeds judged {n['deeds']}")
def refuses(what, *a, **k):
    try: J.judge(*a, **k); check(False, "not refused: " + what)
    except ValueError as e: print("  refused:", what, "|", e)
refuses("a will with no owner", "w", {}, will={"w": " "})
refuses("a deed already done called a will", "w", {"w": T}, will={"w": "Ivan"})
refuses("a name that is not in the claim", "w", {}, will={"v": "Ivan"})
many = " & ".join(f"w{i}" for i in range(7)); r = J.judge(many, {}, will={f"w{i}": "Ivan" for i in range(7)})
check(r["will"]["deeds"] is None and "not examined" in r["why"], "past the cap it must say so")
check(J.judge("a & w", {}) == J.judge("a & w", {}, will=None) == J.judge("a & w", {}, will={}), "no will named: the answer of before, to the letter")
print("WILL GREEN" if not bad else f"WILL RED: {len(bad)}: {sorted(set(bad))}"); sys.exit(bool(bad))
