# -*- coding: utf-8 -*-
"""
WHAT IS STILL TO BE CHECKED WHEN A RESULT IS KNOWN — and what need not be, because it can be computed. (2027-01-01)

The curator: "we go up, we come down, and the report says what to check. Now that we have the detective we can look a little
deeper, where things are determined already: part of what was to be checked need not be checked, it can be computed."

THE TWO THINGS PUT TOGETHER. `zplan.py` gives the cheapest order of checks when nothing is known but the marks. `zdetective.py` says
what a known result leaves possible. Here every step of the plan knows which fillings of the dirty inputs still fit the known
results; an input with one value left is COMPUTED and is never asked.

    exactly one of three took the key (known), who?      without the result: three checks; with it: two at most, the third
                                                         is computed, and one if the first one asked is the one.
    the alarm rang (door | window), a look at the door costs 1, at the window 10:  check the door; if it stayed shut the
                                                         window is computed and nobody climbs to look.

    known    [(formula, "T" | "F")]   results that are known from outside - facts of the world, as in zdetective.py
    goals    formulas whose value is wanted; default: every dirty input (who was it?)
    a STATE  the marks plus the answers so far; the fillings that fit the known results are what is POSSIBLE there
    DONE     every goal has one value over all that is possible. The plan asks for the least cost in the worst case until then.
    An answer that no possible filling has "cannot happen"; if it comes, a known result or a clean mark is wrong.

WHAT A COMPUTED VALUE IS WORTH. Less than a checked one, and the plan says so by name: it stands on the known results being right
and on each input having one value for all its reads. So it is never EARNED by itself (the judge: UNEARNED, CLASSICALLY TRUE). Whoever
needs EARNED checks it. The curator, the same day: "We do not control the input, nor whether what we are given to stand on was
really verified. Our task is a verdict by what we were given."

THE THEOREMS (lean/ZPlanKnown.lean, zero axioms): for ANY test of "done" that holds once everything is clean, the recursion here is the
least worst-case cost over all plans (`optimal`); a test that is satisfied earlier never costs more, so KNOWING A RESULT NEVER
MAKES THE CHECKING DEARER (`knowing_never_costs_more`); and the test used here is such a test, and right (`known_done_clean`,
`known_done_means`).

LIMITS. Exact up to PLAN_CAP dirty inputs (3^n states); beyond it a refusal. Only results of the world: a verdict of ZTL over
marks one does not see is not a fact about the inputs (zdetective reads those).

    >>> r = plan([("(a & ~b & ~c) | (~a & b & ~c) | (~a & ~b & c)", "T")])
    >>> r["worst_case"]["checks_at_most"], r["without_the_result"]["checks_at_most"]
    (2, 3)
"""
import itertools
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ztl import T, F, Z, ev                             # noqa: E402
from ztljudge import formalize, _atoms                  # noqa: E402

PLAN_CAP = 9            # dirty inputs: 3^9 = 19683 states
MUTANT = {}             # TEST-ONLY sabotage switches; empty = the real plan


def _num(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def _reads(phi):
    return [phi] if isinstance(phi, str) else [x for g in phi[1:] for x in _reads(g)]


def plan(known, marking=None, costs=None, goals=None, hold=(), cap=PLAN_CAP):
    """-> {"computed_already": {input: value}, "worst_case": {"cost", "checks_at_most", "plan"}, "without_the_result": {...},
    "never_asked": [...], "left_unknown": [...]} | {"impossible": why} | {"refused": why}.
    known: [(text or AST, "T" | "F")]; marking: {atom: T/F/Z}, an atom not named is dirty; costs: {input: number}, 1 where not said
    (said in the answer); goals: formulas, default every dirty input that can be checked; hold: inputs no check can settle - never
    asked, though they may come out computed. If they stand in the way of a goal, "no_plan" says so; where only they are left, the
    plan ends and names them (`left_unknown`)."""
    as_phi = lambda f: formalize(f) if isinstance(f, str) else f
    facts = [(as_phi(f), r) for f, r in known]
    if any(r not in (T, F) for _, r in facts):
        raise ValueError("a known result is 'T' or 'F'")
    want = [as_phi(g) for g in goals] if goals is not None else None
    atoms = sorted(set().union(*(_atoms(f) for f, _ in facts), *(_atoms(g) for g in want or [])) if facts or want else set())
    m = {a: (marking or {}).get(a, Z) for a in atoms}
    if any(v not in (T, F, Z) for v in m.values()):
        raise ValueError("a mark is T, F or Z")
    dirty = [a for a in atoms if m[a] == Z]
    if len(dirty) > cap:
        return {"refused": f"{len(dirty)} dirty inputs; the plan is computed exactly up to {cap} and is not approximated beyond"}
    c, given = {}, {a: "" if x is None else str(x).strip() for a, x in (costs or {}).items()}      # a price of 0 is a price
    for a in dirty:
        x = given.get(a, "")
        c[a] = Fr(x) if x else Fr(1)
        if c[a] < 0:
            raise ValueError(f"the cost of {a!r} is negative")
    # one bit for every filling of the dirty inputs; `fits`: those the known results allow
    fills = list(itertools.product((T, F), repeat=len(dirty)))
    every = (1 << len(fills)) - 1
    bits = lambda test: sum(1 << i for i, v in enumerate(fills) if test(dict(m, **dict(zip(dirty, v)))))
    fits = bits(lambda w: all(ev(f, w) == r for f, r in facts))
    yes = {a: bits(lambda w, a=a: w[a] == T) for a in dirty}
    hold = set(hold)
    wanted = [(a, yes[a]) for a in dirty if a not in hold] if want is None else [(i, bits(lambda w, g=g: ev(g, w) == T)) for i, g in enumerate(want)]
    if not fits:
        reads = [x for f, _ in facts for x in _reads(f)]
        twice = sorted(a for a in dirty if reads.count(a) > 1)
        return {"impossible": "no values of the dirty inputs give the known results: one of them, or an input marked clean, is wrong"
                + (f", or an input had different values at two reads ({', '.join(twice)})" if twice else "")}

    def best_from(start):
        memo = {}

        def best(left, asked):
            key = (left, asked)
            if key in memo:
                return memo[key]
            if all(left & g in (0, left) for _, g in wanted):
                memo[key] = (Fr(0), 0, None)
                return memo[key]
            found = None
            for i, a in enumerate(dirty):
                if asked >> i & 1 or a in hold:
                    continue
                y, n = left & yes[a], left & ~yes[a]
                if not (y and n) and not MUTANT.get("asks_the_computed"):
                    continue                              # computed already: asking it settles nothing
                after = [best(s, asked | 1 << i) for s in (y, n) if s]
                if None in after:
                    continue
                worse, deep = max(after, key=lambda r: r[0]), max(r[1] for r in after)
                k = (c[a] + worse[0], c[a], a)
                if found is None or k < found[0]:
                    found = (k, 1 + deep, i)
            memo[key] = found and (found[0][0], found[1], found[2])
            return memo[key]

        def tree(left, asked):
            _, _, i = best(left, asked)
            if i is None:
                got = {a: T if left & yes[a] == left else F for j, a in enumerate(dirty) if not asked >> j & 1 and left & yes[a] in (0, left)}
                leaf = {"done": True, "computed": got}
                # what neither a check on this path nor the known results settle: an input no check can reach, or one not wanted
                unknown = [a for j, a in enumerate(dirty) if not asked >> j & 1 and a not in got]
                if unknown:
                    leaf["left_unknown"] = unknown
                if want is not None:
                    leaf["goals"] = [T if left & g == left else F for _, g in wanted]
                return leaf
            a = dirty[i]
            side = lambda s: tree(s, asked | 1 << i) if s else {"cannot_happen": True}
            return {"check": a, "cost": _num(c[a]), "if_true": side(left & yes[a]), "if_false": side(left & ~yes[a])}
        w = best(start, 0)
        if w is None:
            return None
        return {"cost": _num(w[0]), "checks_at_most": w[1], "plan": tree(start, 0)}

    out = {"computed_already": {a: T if fits & yes[a] == fits else F for a in dirty if fits & yes[a] in (0, fits)},
           "worst_case": best_from(every if MUTANT.get("forgets_the_result") else fits),
           "without_the_result": {k: v for k, v in (best_from(every) or {}).items() if k != "plan"} or None}
    out["rests_on"] = "a computed value stands on the known results being right and on one value of each input for all its reads; it is not a check"
    asked, unknown = set(), set()

    def walk(t):
        unknown.update(t.get("left_unknown", ()))
        if "check" in t:
            asked.add(t["check"])
            walk(t["if_true"])
            walk(t["if_false"])
    if out["worst_case"] is None:
        out["no_plan"] = f"no checks settle it whatever they show: it rests on inputs no check can settle ({', '.join(sorted(hold & set(dirty)))})"
        return out
    walk(out["worst_case"]["plan"])
    out["never_asked"] = [a for a in dirty if a not in asked and a not in unknown]       # computed, whatever the checks show
    if unknown:
        out["left_unknown"] = sorted(unknown)                                             # in some case neither checked nor computed
    priced = [a for a in dirty if given.get(a)]
    if len(priced) < len(dirty):
        out["cost_taken_as_1"] = [a for a in dirty if a not in priced]
    return out


def show(tree, indent=0):
    """the plan as a person reads it"""
    pad = "   " * indent
    if "cannot_happen" in tree:
        return f"{pad}-> cannot happen with the known result: if it does, that result or a clean mark is wrong"
    if "done" in tree:
        said = ", ".join(f"{a} = {x}" for a, x in tree["computed"].items())
        open_ = ", ".join(tree.get("left_unknown", ()))
        return (f"{pad}-> " + ("no more checks" if open_ else "done") + (f"; computed, no check needed: {said}" if said else "")
                + (f"; stays unknown: {open_}" if open_ else ""))
    return (f"{pad}check {tree['check']} (cost {tree['cost']})\n{pad}  if it holds:\n{show(tree['if_true'], indent + 1)}\n"
            f"{pad}  if it fails:\n{show(tree['if_false'], indent + 1)}")


if __name__ == "__main__":
    for title, known, costs in (("one of three took the key", [("(a & ~b & ~c) | (~a & b & ~c) | (~a & ~b & c)", T)], None),
                                ("the alarm: a door for 1, a window for 10", [("door | window", T)], {"door": 1, "window": 10})):
        r = plan(known, costs=costs)
        print(f"{title}: worst {r['worst_case']['cost']} (without the result {r['without_the_result']['cost']})")
        print(show(r["worst_case"]["plan"], 1))
