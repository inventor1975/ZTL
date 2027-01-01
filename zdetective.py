# -*- coding: utf-8 -*-
"""
THE DETECTIVE: THE RESULT IS KNOWN — WHAT WERE THE DIRTY INPUTS? (2027-01-01)

Renamed the day it was written, at the curator's word: for some hours this was `zretro.py` (Lean: `ZRetro`). The Paradox Docket v1.2.3
cites the old names, so a signpost stands at each.

The curator's question: we hold a formula, we know its result for certain, some inputs are dirty. Read the tables the
other way: "this result could come only if here stood F, or there stood T". Where nothing can be said, Z stays.

NOT THE SAME QUESTION AS `zbackward`. Do not mix them:

                     zbackward.py                          zdetective.py (this file)
    looks            forward, to a check not yet made      back, to inputs already read
    given            a TARGET one would like               a RESULT one already has
    asks             what to CHECK?                        what WAS there?
    answers          sets of inputs (a work order)         the values each input could have had

WHERE THE RESULT COMES FROM IS PART OF THE QUESTION, and there is no default:

    source "world"   a fact seen in the world: the door is open, the lamp is dark. Every input was T or F.
                     A & B = F with A = T  ->  B was F.
    source "judge"   a verdict of ZTL over marks we do not see. Its T says "vouched"; its F says only "not vouched".
                     A & B = F with A = T  ->  B was F OR Z. For one connective T leaves a sharp trace and F a
                     blurred one. In a nested formula even a mark Z can come out exactly: ~~A & ~(A & A) = T only
                     if A was Z.

A RESULT THAT ZTL ITSELF COMPUTED FROM THESE SAME DIRTY INPUTS SAYS NOTHING ABOUT THEM: where it is forced, it comes out
so for every value of them. The result has to come from outside. (Counted in test_zdetective.py.)

THE OUTCOMES
    RECOVERED               every dirty input had exactly one possible value
    PARTLY RECOVERED        some had
    NARROWED                none had, yet something is known: a value is excluded, two inputs are linked
                            (A | B = T: not both F), or some filling of them all is excluded (A | B | C = T: not all F)
    NO TRACE                the result fits EVERY filling of the dirty inputs: it would have come out anyway. Not the same
                            as "each input alone could be anything", which also holds for A | B | C = T
    CHANGED BETWEEN READS   (world) no single value per input gives this result, but it comes out if some repeated input
                            was read with two different values: A & ~A = T. Given the result and the clean
                            inputs, the input moved between its reads — the dirt caught in the act
    IMPOSSIBLE              nothing gives this result: it, or an input taken as clean, is wrong (zdiagnose.py looks for
                            the suspect among numeric premises)

WHAT THE ANSWER IS WORTH. It says what an input WAS when the result was made, and it stands on two things: the result is
right, and the inputs marked clean are right. In the world reading it also takes one value for all the reads of an input.
It is NOT a check: no mark moves, and a recovered T must not be written down as "verified". Accordingly the judge calls
`claim -> input` UNEARNED, CLASSICALLY TRUE, not EARNED, when the input is dirty and recovered from a dirty claim.

HOW. Up, then down. `zreach.reach` goes up the tree and gives every value a node can take; a value x of an input is
possible iff the result is still reachable with the input held at x. Past the caps of `zreach` the answer is a refusal, never a guess.

PROVED (lean/ZDetective.lean, zero axioms): a value struck out was not there, a recovered value is right, two values struck out
together did not occur together (`excluded_right`, `recovered_right`, `tie_right`; held at Z as well); a forced result says
nothing (`forced_says_nothing`, `earned_says_nothing`); A RESULT THAT COMES OUT IN MORE THAN HALF OF THE FILLINGS PINS NO
INPUT (`common_result_pins_nothing`), so ask about a result that FEW combinations of the inputs give (of an
alarm with many causes the silence says more than the ringing); in CHANGED BETWEEN READS two reads of
one input did differ (`someone_moved`). Not proved but checked each time or by enumeration: that a value left standing can
occur (a filling re-evaluated by `ztl.ev`), and that this Python is that pass (test_zdetective.py). For ONE answer the proof can be had at once: `zjudge2lean.py --observed world:T` writes
it out as Lean theorems (inventory/zdetective_lean_bridge.py).

    >>> detective("open_by_key | open_by_pick", {"open_by_key": "F", "open_by_pick": "Z"}, "T", "world")["inputs"]
    {'open_by_pick': {'could_be': ['T'], 'state': 'pinned'}}
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ztl import T, F, Z, VALUES          # noqa: E402
import zreach                            # noqa: E402

SOURCES = ("world", "judge")
OUTCOMES = ("RECOVERED", "PARTLY RECOVERED", "NARROWED", "NO TRACE", "CHANGED BETWEEN READS", "IMPOSSIBLE")
LINK_INPUTS = 12     # inputs left open among which pairs are tried for links: 66 pairs, 4 (9) passes each


class Refused(Exception):
    """The question is past the caps of the pass: said aloud, no answer given."""


def _put(phi, atom, value):
    """phi with the atom replaced by a constant (an atom HELD at the mark Z is the constant Z)."""
    if isinstance(phi, str):
        return value if phi == atom else phi
    return (phi[0],) + tuple(_put(c, atom, value) for c in phi[1:])


def as_judged(phi, source, result):
    """The judge's F means "not vouched": F, or the mark Z. A compound formula never comes out Z, so there the two are one; a claim
    that is a BARE INPUT does, and "F" of it must leave the mark Z possible. `a & a` is T exactly when a is, and F otherwise.
    (Found 2027-01-01 by an adversarial review: "a was F" was said of an input that could as well be dirty.)"""
    return ("and", phi, phi) if source == "judge" and result == F and isinstance(phi, str) and phi not in VALUES else phi


def _count(phi, acc):
    if isinstance(phi, str):
        if phi not in VALUES:
            acc[phi] = acc.get(phi, 0) + 1
    else:
        for c in phi[1:]:
            _count(c, acc)
    return acc


def _split(phi, loose, seen):
    """Every occurrence of an atom in `loose` under a name of its own, `a@1`, `a@2`, … in reading order."""
    if isinstance(phi, str):
        if phi not in loose:
            return phi
        seen[phi] = seen.get(phi, 0) + 1
        return f"{phi}@{seen[phi]}"
    return (phi[0],) + tuple(_split(c, loose, seen) for c in phi[1:])


def _possible(phi, marking, result, mode, caps, held=()):
    """Can `phi` come out as `result` with the atoms in `held` at the given values? Refused past the caps."""
    return _filling(phi, marking, result, mode, caps, held) is not None


def _filling(phi, marking, result, mode, caps, held=()):
    """A filling of the dirty atoms that gives `result` (the forward judge has re-evaluated it), or None."""
    marking = dict(marking)
    for atom, value in held:
        if value == Z:
            phi = _put(phi, atom, Z)          # to the pass a mark Z means "open", so one held at Z is a constant
        else:
            marking[atom] = value
    r = zreach.reach(phi, marking, mode, **caps)
    if "refused" in r:
        raise Refused(r["refused"])
    return r["witness"][result] if result in r["values"] else None


def _domains(phi, marking, names, result, mode, values, caps):
    return {a: [v for v in values if _possible(phi, marking, result, mode, caps, [(a, v)])] for a in names}


def _state(could_be, values):
    return "pinned" if len(could_be) == 1 else "open" if len(could_be) == len(values) else "narrowed"


def detective(claim, marking, result, source, cap=zreach.CAP, max_work=zreach.MAX_WORK):
    """-> {"outcome", "result", "source", "inputs": {name: {"could_be", "state"}}, "links", "assumes_one_value", …}
    or {"refused": why}.

    claim     text, or a formula already read by ztljudge.formalize
    marking   atom -> T / F (taken as clean) or Z (dirty); an atom not named is dirty
    result    "T" or "F", known from outside
    source    "world" or "judge" (see the head of this file); required"""
    if result not in (T, F):
        raise ValueError(f"the result is 'T' or 'F', got {result!r}")
    if source not in SOURCES:
        raise ValueError(f"say where the result comes from: 'world' (a fact seen) or 'judge' (a verdict of ZTL), got {source!r}")
    if isinstance(claim, str):
        from ztljudge import formalize
        phi = formalize(claim)
    else:
        phi = claim
    phi = as_judged(phi, source, result)
    occ = _count(phi, {})
    marks = {a: (marking or {}).get(a, Z) for a in occ}
    bad = sorted(a for a, v in marks.items() if v not in VALUES)
    if bad:
        raise ValueError(f"a mark is T, F or Z: {bad}")
    dirty = sorted(a for a in occ if marks[a] == Z)
    mode, values = ("completion", (T, F)) if source == "world" else ("refinement", (T, F, Z))
    caps = {"cap": cap, "max_work": max_work}
    out = {"outcome": None, "result": result, "source": source, "inputs": {}, "links": []}
    try:
        if not _possible(phi, marks, result, mode, caps):
            return _no_single_value(phi, marks, dirty, occ, result, source, caps, out)
        dom = _domains(phi, marks, dirty, result, mode, values, caps)
        out["inputs"] = {a: {"could_be": dom[a], "state": _state(dom[a], values)} for a in dirty}
        other = F if result == T else T
        against = _filling(phi, marks, other, mode, caps)
        loose = [a for a in dirty if len(dom[a]) > 1]
        if len(loose) <= LINK_INPUTS:
            out["links"] = _links(phi, marks, loose, dom, result, mode, caps)
        else:
            out["links_not_searched"] = f"{len(loose)} inputs are left open; pairs are tried up to {LINK_INPUTS}"
        if loose and not out["links"] and all(out["inputs"][a]["state"] == "open" for a in loose):
            # no value and no pair shows a tie among the open ones; there may still be one: a filling ruled out
            tie = _filling(phi, marks, other, mode, caps, [(a, dom[a][0]) for a in dirty if len(dom[a]) == 1])
            if tie is not None:
                out["excluded_example"] = {a: tie[a] for a in loose}
    except Refused as exc:
        return {"refused": str(exc)}
    except RecursionError:
        return {"refused": "the formula is deeper than Python's stack"}
    pinned = [a for a in dirty if out["inputs"][a]["state"] == "pinned"]
    if dirty and len(pinned) == len(dirty):
        out["outcome"] = "RECOVERED"
    elif pinned:
        out["outcome"] = "PARTLY RECOVERED"
    else:
        out["outcome"] = "NO TRACE" if against is None else "NARROWED"
    if source == "world":
        # one value for all its reads: a premise of this answer, named for every input it is used on
        out["assumes_one_value"] = [a for a in dirty if occ[a] > 1]
    return out


def _links(phi, marks, loose, dom, result, mode, caps):
    """Pairs of values, each possible alone and never together. Only pairs: a tie among three inputs that no pair
    shows (A | B | C = T) is not listed here; where the open inputs show neither a value nor a pair, `excluded_example` gives one filling of them ruled out."""
    links = []
    for a, b in itertools.combinations(loose, 2):
        for x, y in itertools.product(dom[a], dom[b]):
            if not _possible(phi, marks, result, mode, caps, [(a, x), (b, y)]):
                links.append({a: x, b: y})
    return links


def _no_single_value(phi, marks, dirty, occ, result, source, caps, out):
    """No value per input gives the result. In the world an input may have moved between its reads; a mark may not:
    the judge reads one table of marks, so there the result is simply impossible."""
    repeated = [a for a in dirty if occ[a] > 1]

    def free(loose):
        seen = {}
        p = _split(phi, set(loose), seen)
        m = {k: v for k, v in marks.items() if k not in loose}
        names = [f"{a}@{i}" for a in loose for i in range(1, seen[a] + 1)]
        m.update({n: Z for n in names})
        return p, m, names

    if source == "world" and repeated:
        p, m, names = free(repeated)
        if _possible(p, m, result, "completion", caps):
            out["outcome"] = "CHANGED BETWEEN READS"
            dom = _domains(p, m, names, result, "completion", (T, F), caps)
            out["reads"] = {n: {"could_be": dom[n], "state": _state(dom[n], (T, F))} for n in names}
            # an input read once did not change: what the result says of it stands here too
            single = _domains(p, m, [a for a in dirty if occ[a] == 1], result, "completion", (T, F), caps)
            out["inputs"] = {a: {"could_be": v, "state": _state(v, (T, F))} for a, v in single.items()}
            # which input moved: `alone` — its moving by itself explains the result; `surely` — no explanation
            # leaves it in place
            alone, surely = [], []
            for a in repeated:
                q, mq, _n = free([a])
                if _possible(q, mq, result, "completion", caps):
                    alone.append(a)
                q, mq, _n = free([b for b in repeated if b != a])
                if not _possible(q, mq, result, "completion", caps):
                    surely.append(a)
            out["moved"] = {"surely": surely, "alone_explains": alone}
            return out
    out["outcome"] = "IMPOSSIBLE"
    return out


def read_as(r):
    """The answer in plain English sentences — what may be said, and no more."""
    if "refused" in r:
        return f"not computed: {r['refused']}"
    src = "the fact" if r["source"] == "world" else "the verdict"
    head = f"given {src} {r['result']} and the inputs marked clean"
    if r["outcome"] == "IMPOSSIBLE":
        return (f"no values of the dirty inputs give {r['result']}: {src} itself, or an input marked clean, is wrong")
    if r["outcome"] == "CHANGED BETWEEN READS":
        m = r["moved"]
        who = (f"{', '.join(m['surely'])} changed between two reads" if m["surely"]
               else f"at least one of {', '.join(sorted({n.split('@')[0] for n in r['reads']}))} changed between two reads")
        reads = "; ".join(f"read {n.split('@')[1]} of {n.split('@')[0]} was {x['could_be'][0]}"
                          for n, x in r["reads"].items() if x["state"] == "pinned")
        once = "; ".join(f"{a} was {x['could_be'][0]}" for a, x in r["inputs"].items() if x["state"] == "pinned")
        return f"{head}, {who}" + (f": {reads}" if reads else "") + (f"; and {once}" if once else "")
    if not r["inputs"]:
        return "no dirty input: nothing to recover"
    if r["outcome"] == "NO TRACE":
        return (f"{src} {r['result']} fits every filling of the dirty inputs: nothing is learned, they stay Z"
                + (f" (taking one value for every read of {', '.join(r['assumes_one_value'])})" if r.get("assumes_one_value") else ""))
    say = []
    for a, x in r["inputs"].items():
        if x["state"] == "pinned":
            say.append(f"{a} was {x['could_be'][0]}" + (" (dirty for certain)" if x["could_be"] == [Z] else ""))
        elif x["state"] == "narrowed":
            say.append(f"{a} was {' or '.join(x['could_be'])}")
        else:
            say.append(f"{a} alone could be anything, it stays Z")
    for l in r["links"]:
        (a, x), (b, y) = l.items()
        say.append(f"not both {a} = {x} and {b} = {y}")
    if "excluded_example" in r:
        say.append("but not " + ", ".join(f"{a} = {x}" for a, x in r["excluded_example"].items()) + " all at once")
    elif sum(x["state"] != "pinned" for x in r["inputs"].values()) > 2 and "links_not_searched" not in r:
        say.append("a tie that only shows among three or more inputs is not listed")
    if "links_not_searched" in r:
        say.append("ties between pairs were not searched")
    tail = (f"; taking one value for every read of {', '.join(r['assumes_one_value'])}"
            if r.get("assumes_one_value") else "")
    return f"{head}: " + "; ".join(say) + tail


if __name__ == "__main__":
    DEMO = [("key | pick", {"key": F}, T, "world"), ("a & b", {"a": T}, F, "world"), ("a & b", {"a": T}, F, "judge"),
            ("a | b", {}, T, "world"), ("a | ~a", {}, T, "world"), ("a & ~a", {}, T, "world"),
            ("~~a & ~(a & a)", {}, T, "judge"), ("a & b", {"a": F}, T, "world")]
    for c, m, res, s in DEMO:
        r = detective(c, m, res, s)
        print(f"{c:16} = {res} ({s:5})  {r['outcome']:22} {read_as(r)}")
