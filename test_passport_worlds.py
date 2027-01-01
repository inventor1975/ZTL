# -*- coding: utf-8 -*-
"""Stand: what no act can settle (zpassport, 2027-01-01). The office walks the ways the acts can end; the oracle says by definition, with no
walk, which sentences some act settles. And the cases two adversarial readings found, in ZFL's own words."""
import os
import random
import re
import sys
import time

import zfl
from zpassport import passports

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "inventory", "probes"))
import redteam_logic_oracle as O                            # noqa: E402

N = 0


def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1


def grow(rng, n, names):
    if n == 1:
        x = rng.choice(names)
        return ("not", x) if rng.random() < .4 else x
    k = rng.randint(1, n - 1)
    return (rng.choice(("and", "or", "imp", "xor", "xnor")), grow(rng, k, names), grow(rng, n - k, names))


def compare(system):
    """the office against the oracle that says by definition what an act can settle (inventory/probes/redteam_logic_oracle.py), sentence by
    sentence; and the values said to break a component against plain trying. -> the kinds met, or what differs"""
    lfp, reports, kinds = passports(system)
    lfp2, want = O.passports(system)
    if lfp != lfp2:
        return "the fixed point"
    for s, k in want.items():
        if kinds[s] != k and not (k == ("PARADOX", None) and kinds[s][0] == "PARADOX"):
            return f"{s}: {kinds[s]} for {k}"
    met = []
    for comp, kind, detail in reports:
        ks = {kinds[s] if kinds[s][0] == "DOWNSTREAM" else kinds[s][0] for s in comp}
        if kind == "PARADOX" and "PERMANENT for" in detail:
            met.append("a broken component with a sentence that can be settled")
        elif kind == "PARADOX" and "whatever" in detail:
            met.append("PARADOX under open parents")
        elif ks == {("DOWNSTREAM", "conditional")}:
            met.append("conditional, some values break it" if "a PARADOX where" in detail else "conditional")
        else:
            met.append("permanent" if kind == "DOWNSTREAM" else kind)
        for said in re.findall(r"a PARADOX where (.*?)(?: \(and|$)", detail):
            for one in said.split(" or "):
                if "=" not in one:
                    continue
                held = dict(x.split("=") for x in one.split(", "))
                fixed = {n: held.get(n, d) for n, d in system.items()}              # the culprits decreed: can all of comp be settled?
                _, k2 = O.passports(fixed)
                if set(comp) <= O.settleable(fixed, O.lfp_stable(fixed)) | {s for s in comp if k2[s][0] == "GROUNDED"} and len(comp) == 1:
                    return f"said to be broken by {held}, and it is not: {comp}"
    return met


def main():
    L = ("not", ("and", "L", ("or", "u", ("not", "u"))))
    for u in ("u", "Z"):
        rep = {c[0]: (k, d) for c, k, d in passports({"u": u, "L": L})[1]}
        check("the liar behind an idle question", rep["L"][0] == "PARADOX" and "PERMANENT" in rep["L"][1])
    joint = {"u": "Z", "w": ("not", "u"), "L": ("not", ("and", "L", ("or", "u", "w")))}
    check("read jointly: u and its denial are never both F", passports(joint)[2]["L"][0] == "PARADOX")
    rep = {c[0]: (k, d) for c, k, d in passports({"g": ("imp", "g", "s"), "s": "s"})[1]}
    check("Curry over an open s: conditional, and the value that breaks it is named", rep["g"][0] == "DOWNSTREAM"
          and rep["g"][1].endswith("a PARADOX where s=F"))
    rep = {c[0]: (k, d) for c, k, d in passports({"S": ("not", "J"), "J": "Z"})[1]}
    check("the contingent Smith: nothing breaks him", rep["S"] == ("DOWNSTREAM", "culprits ['J'], refusal conditional"))

    rng, tally = random.Random(20270101), {}
    for _ in range(4000):
        names = [f"s{i}" for i in range(rng.randint(2, 5))]
        if len(names) == 5 and rng.random() < .7:
            names = names[:3]
        system = {n: ("Z" if rng.random() < .2 else n if rng.random() < .15 else grow(rng, rng.randint(1, 4), names)) for n in names}
        met = compare(system)
        check(f"{met}: {system}", isinstance(met, list))
        for k in met:
            tally[k] = tally.get(k, 0) + 1
    for k in sorted(tally):
        print(f"   {tally[k]:6} {k}")
    check("every case was met", {"PARADOX under open parents", "conditional", "conditional, some values break it", "permanent",
                                    "a broken component with a sentence that can be settled"} <= set(tally))

    for lit, want in ((("not", ("or", "L", ("and", "u", "Z"))), "DOWNSTREAM"), (("xnor", ("not", "L"), ("or", "u", "T")), "PARADOX")):
        check("a literal Z may still be cleaned", passports({"u": "Z", "L": lit})[2]["L"][0] == want)
    check("in a loop that reads nothing else too", passports({"g": ("imp", "g", "Z")})[2]["g"] == ("DOWNSTREAM", "conditional"))
    many = {f"u{i}": "Z" for i in range(20)}
    wide = "u0"
    for i in range(1, 20):
        wide = ("or", wide, f"u{i}")
    t0 = time.process_time()
    rep = {c[0]: (k, d) for c, k, d in passports({**many, "L": ("imp", "L", wide)})[1]}
    check("twenty open inputs: not examined, said, and at once", "was not examined" in rep["L"][1] and time.process_time() - t0 < 1)

    def rows(**defs):
        return [{"name": n, "means": n, "status": "defined" if g else "unverified", "ground": g} for n, g in defs.items()]
    r = zfl.run({"rows": rows(u="", L="~(L & (u | ~u))"), "claim": "L"})["report"]
    check("ZFL: nobody is sent to check u for the liar", "check ['u']" not in r["judge"]["why"]
          and "no check can settle it" in r["judge"]["why"])
    r = zfl.run({"rows": rows(u="", x="", L="~(L & (u | ~u))"), "claim": "L | x"})["report"]
    check("ZFL: what can be checked beside it still is", "check ['x']" in r["judge"]["why"])
    r = zfl.run({"rows": rows(g="g -> s", s="s"), "claim": "s"})["report"]["judge"]["stipulation"]["answers"]
    check("ZFL: the stipulation that breaks Curry's sentence is named",
          {a["stipulation"]["s"]: a.get("breaks") for a in r} == {"T": None, "F": ["g"]})
    # the second reading, the same afternoon
    def fate(claim, **defs):
        r = zfl.run({"rows": rows(**defs), "claim": claim})["report"]
        return {n: x["kind"] for n, x in r["passport_rows"].items()}, r["judge"], r.get("what_to_check")
    k, j, _ = fate("a", u="", a="b | u", b="a -> ~b")
    check("the liar is b, and u settles a", (k["a"], k["b"]) == ("DOWNSTREAM", "PARADOX") and "check ['u']" in j["why"] and "credit" not in j)
    k, j, _ = fate("L", u="", g="g -> u", L="~(L & g & u)")
    check("u = F makes g the liar and settles L", k["L"] == "DOWNSTREAM" and "credit" not in j)
    k, j, w = fate("L | u", u="", L="~L")
    check("a claim that one check settles is not beyond redemption", "credit" not in j and w["EARNED"]["possible"] == [["u"]])
    check("nor is a row that says the same", "credit" not in fate("x", u="", L="~L", x="L | u")[1])
    for claim in ("L", "L & L", "~L"):
        _, j, w = fate(claim, L="~L")
        check(f"the liar is, and nobody is sent to check him: {claim}", j["credit"] == "UNREDEEMABLE" and w is None)
    k, j, _ = fate("x", u="", a="a -> u", b="b -> ~u", x="a & b")
    check("two that are never settled together", k["x"] == "DOWNSTREAM" and j["credit"] == "UNREDEEMABLE" and "check ['u']" not in j["why"])
    k, j, _ = fate("~b & w", w="", a="~a | b", b="a ^ a")
    check("a settled sentence is no part of the paradox beside it", k["b"] == "GROUNDED" and "credit" not in j)
    _, j, _ = fate("a | ~b", a="", b="a & b")
    check("a read in the claim beside a read in a loop", j["disposition"] == "UNEARNED, CLASSICALLY TRUE")
    for big in ("A", "M"):
        k, _, _ = fate("L", u="", L="~(L & (u | ~u))", **{f"i{n}": "" for n in range(14)}, **{big: f"{big} & (" + " | ".join(f"i{n}" for n in range(14)) + ")"})
        check(f"a big loop elsewhere takes nothing from a small one, whatever its name: {big}", k["L"] == "PARADOX")
    for claim, want in (("a & T", "OPEN"), ("a | T", "EARNED"), ("a & F", "REFUTED"), ("a -> F", "OPEN"), ("~F ^ a", "OPEN")):
        check(f"a constant in the claim: {claim}", zfl.run({"rows": rows(a=""), "claim": claim})["report"]["judge"]["disposition"] == want)
    t0 = time.process_time()
    k, _, _ = fate("s0", **{f"s{n}": f"s{(n + 1) % 20}" for n in range(20)})
    check("a ring of twenty: two models, and at once", k["s0"] == "UNDERDETERMINED" and time.process_time() - t0 < 2)
    print(f"PASSPORT WORLDS GREEN — {N} checks")


if __name__ == "__main__":
    main()
