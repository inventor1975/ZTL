# -*- coding: utf-8 -*-
"""Stand: a component under open sentences (zpassport, 2027-01-01). The reference lists every classical assignment of the WHOLE
table and keeps those that satisfy every definition; the office walks the worlds above one component. Both sides: what is a
paradox under every answer above is said to be one, and what has a way out is not."""
import itertools
import random
import time

import zfl
from zpassport import passports, deps
from ztl import T, F, ev

N = 0


def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1


def above(system, comp):
    need, todo = set(comp), list(comp)
    while todo:
        for n in deps(system[todo.pop()]):
            if n not in need:
                need.add(n)
                todo.append(n)
    return sorted(need)


def models(system, names):
    """every classical assignment of `names` that satisfies their definitions (an input has none: any value)"""
    for v in itertools.product((T, F), repeat=len(names)):
        w = dict(zip(names, v))
        if all(system[n] == "Z" or ev(system[n], w) == w[n] for n in names):
            yield w


def grow(rng, n, names):
    if n == 1:
        x = rng.choice(names)
        return ("not", x) if rng.random() < .4 else x
    k = rng.randint(1, n - 1)
    return (rng.choice(("and", "or", "imp", "xor", "xnor")), grow(rng, k, names), grow(rng, n - k, names))


def compare(system):
    """the office against the reference on every component that was not settled; -> the kinds met"""
    _lfp, reports, kinds = passports(system)
    met = []
    for comp, kind, detail in reports:
        names = above(system, comp)
        up = [n for n in names if n not in comp]
        alive = any(True for _ in models(system, names))
        broken_above = any(kinds[n][0] == "PARADOX" for n in up)
        if kind == "PARADOX" and "whatever" in detail:
            if alive or broken_above:
                return f"called a paradox, and it is not one of its own: {comp}"
            met.append("PARADOX under open parents")
        elif kind == "DOWNSTREAM" and "permanent" not in detail:
            if not alive:
                return f"called conditional, and nothing above can help: {comp}"
            culprits = [n for n in up if n in {m for s in comp for m in deps(system[s])} and kinds[n][0] != "GROUNDED"]
            seen = {tuple(w[c] for c in culprits) for w in models(system, up)}
            live = {tuple(w[c] for c in culprits) for w in models(system, names)}
            if ("a PARADOX where" in detail) != (seen != live):
                return f"the values that break it are not said, or said where there are none: {comp} {detail}"
            met.append("conditional, some values break it" if seen != live else "conditional")
        else:
            met.append(kind)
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
    for _ in range(6000):
        names = [f"s{i}" for i in range(rng.randint(2, 5))]
        system = {n: ("Z" if rng.random() < .2 else n if rng.random() < .15 else grow(rng, rng.randint(1, 4), names)) for n in names}
        met = compare(system)
        check(f"{met}: {system}", isinstance(met, list))
        for k in met:
            tally[k] = tally.get(k, 0) + 1
    for k in sorted(tally):
        print(f"   {tally[k]:6} {k}")
    check("every case was met", {"PARADOX under open parents", "conditional", "conditional, some values break it"} <= set(tally))

    for lit, want in ((("not", ("or", "L", ("and", "u", "Z"))), "DOWNSTREAM"), (("xnor", ("not", "L"), ("or", "u", "T")), "PARADOX")):
        check("a literal Z may still be cleaned", passports({"u": "Z", "L": lit})[2]["L"][0] == want)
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
    print(f"PASSPORT WORLDS GREEN — {N} checks")


if __name__ == "__main__":
    main()
