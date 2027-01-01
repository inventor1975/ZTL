# -*- coding: utf-8 -*-
"""Stand: zdetective_plan - the cheapest order of checks when a result is known, and what need not be checked (2027-01-01). The
reference lists EVERY plan for up to three dirty inputs, keeps those that settle the goals, and takes the least worst cost; it works on
lists of fillings and shares nothing with the module's bits. Both sides: what can be computed is not asked, what can not is."""
import itertools
import random
from fractions import Fraction as Fr

import zdetective
import zdetective_plan as P
from ztl import T, F, Z, ev, OPS2
from ztljudge import _show

N = 0


def check(what, cond):
    global N
    if not cond:
        raise SystemExit(f"FAIL: {what}")
    N += 1


def all_costs(names, left, cost, goals):
    """the worst costs of ALL plans that settle the goals from the fillings `left` (each plan as its cost); none: an empty set"""
    out = set()
    if all(len({ev(g, w) for w in left}) <= 1 for g in goals):
        out.add(Fr(0))
    for a in names:
        rest = [n for n in names if n != a]
        sides = [[w for w in left if w[a] == x] for x in (T, F)]
        subs = [all_costs(rest, s, cost, goals) if s else {Fr(0)} for s in sides]
        out |= {cost[a] + max(x, y) for x in subs[0] for y in subs[1]}
    return out


def grow(rng, n, names):
    if n == 1:
        x = rng.choice(names)
        return ("not", x) if rng.random() < .3 else x
    k = rng.randint(1, n - 1)
    return (rng.choice(tuple(OPS2)), grow(rng, k, names), grow(rng, n - k, names))


def leaves(tree):
    return leaves(tree["if_true"]) + leaves(tree["if_false"]) if "check" in tree else [tree]


def confirm(tree, left, goals, cost, dirty, hold=()):
    """walk a plan: every leaf is settled and what it calls computed is; -> its worst cost"""
    if "cannot_happen" in tree:
        check("a branch said impossible has no filling", not left)
        return Fr(0)
    check("a branch that is walked is possible", bool(left))
    if "done" in tree:
        check("done means done", all(len({ev(g, w) for w in left}) == 1 for g in goals))
        check("a computed value is the value", all({w[a] for w in left} == {x} for a, x in tree["computed"].items()))
        check("what is called unknown is unknown, and nothing unknown is passed over",
              {a for a in dirty if len({w[a] for w in left}) == 2} == set(tree.get("left_unknown", ())))
        return Fr(0)
    a = tree["check"]
    check("what is asked is open there", len({w[a] for w in left}) == 2)
    check("what no check can settle is not asked", a not in hold)
    return cost[a] + max(confirm(tree[k], [w for w in left if w[a] == x], goals, cost, dirty, hold) for k, x in (("if_true", T), ("if_false", F)))


def one(rng, mutant=None):
    names = ["a", "b", "c"]
    known = [(grow(rng, rng.randint(1, 4), names), rng.choice((T, F))) for _ in range(rng.randint(0, 2))]
    marks = {a: rng.choice((Z, Z, Z, Z, T, F)) for a in names}
    goals = None if rng.random() < .6 else [grow(rng, rng.randint(1, 3), names)]
    cost = {a: Fr(rng.randint(0, 5), rng.choice((1, 2))) for a in names}
    hold = [] if mutant else [a for a in names if rng.random() < .25]
    atoms = sorted({x for f, _ in known for x in zdetective._count(f, {})} | {x for g in goals or [] for x in zdetective._count(g, {})})
    dirty = [a for a in atoms if marks[a] == Z]
    P.MUTANT.clear()
    if mutant:
        P.MUTANT[mutant] = True
    try:
        r = P.plan(known, marks, {a: str(cost[a]) if rng.random() < .5 else cost[a] for a in names}, goals, hold=hold)
    finally:
        P.MUTANT.clear()
    fills = [dict(marks, **dict(zip(dirty, v))) for v in itertools.product((T, F), repeat=len(dirty))]
    fit = [w for w in fills if all(ev(f, w) == x for f, x in known)]
    if not fit:
        return "impossible" in r, "impossible"
    want, can = goals if goals is not None else [a for a in dirty if a not in hold], [a for a in dirty if a not in hold]
    least = min(all_costs(can, fit, cost, want), default=None)
    if least is None:
        check("no plan can settle it, and that is said", r["worst_case"] is None and r["no_plan"] and "rests_on" in r)
        return True, "no plan"
    if mutant:
        return Fr(r["worst_case"]["cost"]) == least, "mutant"
    check("the cost is the least over all plans", Fr(r["worst_case"]["cost"]) == least)
    check("and the plan given has it", confirm(r["worst_case"]["plan"], fit, want, cost, dirty, hold) == least)
    ends = [t for t in leaves(r["worst_case"]["plan"]) if "done" in t]
    unknown = {a for t in ends for a in t.get("left_unknown", ())}
    check("left unknown, as the leaves say", set(r.get("left_unknown", ())) == unknown)
    check("never asked means computed at every end", all(all(a in t["computed"] for t in ends) for a in r["never_asked"]))
    free = min(all_costs(can, fills, cost, want), default=None)
    check("the price without the result", (r["without_the_result"] is None) if free is None else
          (Fr(r["without_the_result"]["cost"]) == free and least <= free))
    check("computed already", r["computed_already"] == {a: fit[0][a] for a in dirty if len({w[a] for w in fit}) == 1})
    if len(known) == 1 and goals is None:
        d = zdetective.detective(known[0][0], marks, known[0][1], "world")
        check("the detective says the same", {a: x["could_be"][0] for a, x in d["inputs"].items() if x["state"] == "pinned"} == r["computed_already"])
    return True, "only with the result" if free is None else "cheaper" if least < free else "the same"


def main():
    rng, tally = random.Random(20270101), {}
    for _ in range(3000):
        good, kind = one(rng)
        check("impossible is said", good)
        tally[kind] = tally.get(kind, 0) + 1
    print(f"   random: {tally}")
    check("both sides met", min(tally.get(k, 0) for k in ("cheaper", "the same", "impossible")) > 100)
    KEY = [("(a & ~b & ~c) | (~a & b & ~c) | (~a & ~b & c)", T)]
    r = P.plan(KEY)
    check("one of three took the key: two, not three", (r["worst_case"]["cost"], r["without_the_result"]["cost"]) == ("2", "3")
          and r["never_asked"] == ["c"] and "cost_taken_as_1" in r)
    r = P.plan([("door | window", T)], costs={"door": 1, "window": 10})
    check("the alarm: the cheap check first, the window computed if the door was shut", r["worst_case"]["plan"]["check"] == "door"
          and r["worst_case"]["plan"]["if_false"] == {"done": True, "computed": {"window": T}} and "cost_taken_as_1" not in r)
    r = P.plan([("a & b", T)])
    check("nothing to check at all", r["computed_already"] == {"a": T, "b": T} and r["worst_case"]["cost"] == "0")
    r = P.plan([("roof <-> log", T)], costs={"roof": 50, "log": 1}, goals=["roof"])
    check("the dear one computed from the cheap one", r["worst_case"] == {"cost": "1", "checks_at_most": 1, "plan": {
        "check": "log", "cost": "1", "if_true": {"done": True, "computed": {"roof": T}, "goals": [T]},
        "if_false": {"done": True, "computed": {"roof": F}, "goals": [F]}}} and r["without_the_result"]["cost"] == "50")
    r = P.plan([("roof <-> log", T)], goals=["roof"], hold=["roof"])
    check("one that can no longer be checked is computed from the other", r["worst_case"]["plan"]["check"] == "log")
    r = P.plan([("roof | log", T)], goals=["roof"], hold=["roof"])
    check("and if it can not be, that is said", r["worst_case"] is None and "roof" in r["no_plan"])
    r = P.plan([("a | b", T)], hold=["a", "b"])
    check("nothing can be checked: not `done`, both named", r["never_asked"] == [] and r["left_unknown"] == ["a", "b"]
          and P.show(r["worst_case"]["plan"]) == "-> no more checks; stays unknown: a, b")
    r = P.plan([("roof <-> log", T)], costs={"roof": 0, "log": "1/2"})
    check("a price of nought is a price", r["worst_case"]["plan"]["check"] == "roof" and r["worst_case"]["cost"] == "0" and "cost_taken_as_1" not in r)
    check("an input that may have moved is named among the culprits", "two reads (a)" in P.plan([("a", T), ("~a", T)])["impossible"])
    check("past the cap a refusal", "refused" in P.plan([(" | ".join(f"p{i}" for i in range(10)), T)]))
    check("against the clean marks", "impossible" in P.plan([("a & b", T)], {"a": F}))
    caught = sum(not one(random.Random(s), "forgets_the_result")[0] for s in range(200))
    print(f"   sabotage (the result forgotten): {caught} of 200 plans shown not to be the cheapest")
    check("caught", caught > 20)
    print(f"ZDETECTIVE PLAN GREEN — {N} checks")


if __name__ == "__main__":
    main()
