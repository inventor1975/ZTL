# -*- coding: utf-8 -*-
"""Stand: zdetective — the result is known, what were the dirty inputs? (2027-01-01)

The reference here shares nothing with the module's way of computing: it lists EVERY filling of the dirty inputs, evaluates
the formula with `ztl.ev`, and keeps the fillings that give the result. For "changed between reads" it lists the fillings of
every occurrence on its own. Both sides are tested: what must be recovered is, and where nothing can be said nothing is."""
import itertools
import multiprocessing
import os
import random
import time

import zdetective
from ztl import T, F, Z, ev, OPS2
from ztljudge import judge, classical_only, side, _show

N = {"checks": 0}


def check(what, cond):
    N["checks"] += 1
    if not cond:
        raise SystemExit(f"FAIL: {what}")


def occurrences(phi, acc):
    if isinstance(phi, str):
        acc.append(phi)
    else:
        for c in phi[1:]:
            occurrences(c, acc)
    return acc


def split_all(phi, k):
    if isinstance(phi, str):
        k[0] += 1
        return f"o{k[0]}"
    return (phi[0],) + tuple(split_all(c, k) for c in phi[1:])


def reference(phi, marks, result, source):
    """(how many fillings fit, of how many; domains; links; who moved) by enumeration."""
    vals = (T, F) if source == "world" else (T, F, Z)
    # the judge's F is "not vouched": anything but T (a bare input can be Z; the oracle repeated the program's mistake here until
    # an adversarial reader found it, 2027-01-01)
    fit = (lambda x: x != T) if (source, result) == ("judge", F) else (lambda x: x == result)
    dirty = sorted(a for a in marks if marks[a] == Z)
    fits = []
    for v in itertools.product(vals, repeat=len(dirty)):
        w = dict(zip(dirty, v))
        if fit(ev(phi, dict(marks, **w))):
            fits.append(w)
    dom = {a: {w[a] for w in fits} for a in dirty}
    links = {frozenset(((a, x), (b, y))) for a, b in itertools.combinations(dirty, 2)
             for x in dom[a] for y in dom[b] if len(dom[a]) > 1 and len(dom[b]) > 1
             and not any(w[a] == x and w[b] == y for w in fits)}
    count = (len(fits), len(vals) ** len(dirty))
    if fits or source == "judge":
        return count, dom, links, None
    occ = occurrences(phi, [])
    p = split_all(phi, [0])
    reads = []
    for v in itertools.product((T, F), repeat=len(occ)):
        if all(marks[a] == Z or marks[a] == x for a, x in zip(occ, v)):
            if ev(p, {f"o{i + 1}": x for i, x in enumerate(v)}) == result:
                reads.append(v)
    if not reads:
        return count, dom, links, None
    movers = [{a for a in dirty if len({x for b, x in zip(occ, v) if b == a}) > 1} for v in reads]
    seen, dom_reads = {}, {}
    for i, a in enumerate(occ):
        if marks[a] == Z and occ.count(a) > 1:
            seen[a] = seen.get(a, 0) + 1
            dom_reads[f"{a}@{seen[a]}"] = {v[i] for v in reads}
    once = {a: {v[i] for v in reads} for i, a in enumerate(occ) if marks[a] == Z and occ.count(a) == 1}
    return count, dom, links, {"reads": dom_reads, "once": once, "surely": set.intersection(*movers),
                               "alone": {next(iter(m)) for m in movers if len(m) == 1}}


TALLY = {}


def compare(phi, marks, result, source, module=zdetective):
    """None if the module agrees with the reference, else what differs."""
    r = module.detective(phi, marks, result, source)
    if "refused" in r:
        return f"refused: {r['refused']}"
    (fits, of), dom, links, moved = reference(phi, marks, result, source)
    if fits:
        if {a: set(x["could_be"]) for a, x in r["inputs"].items()} != dom:
            return "domains"
        if {frozenset(l.items()) for l in r["links"]} != links:
            return "links"
        pins = sum(len(d) == 1 for d in dom.values())
        want = ("RECOVERED" if dom and pins == len(dom) else "PARTLY RECOVERED" if pins
                else "NO TRACE" if fits == of else "NARROWED")
        loose = {a for a in dom if len(dom[a]) > 1}
        free = 1
        for a in loose:
            free *= len(dom[a])
        tied = bool(loose) and not links and all(r["inputs"][a]["state"] == "open" for a in loose) and fits < free
        x = r.get("excluded_example")
        if (x is not None) != tied:
            return "a tie among the open inputs not said, or said where there is none"
        if tied and (set(x) != loose or ev(phi, dict(marks, **{a: next(iter(dom[a])) for a in dom if a not in loose}, **x))
                     == result):
            return "a wrong example of a tie"
    elif moved:
        want = "CHANGED BETWEEN READS"
        if {n: set(x["could_be"]) for n, x in r.get("reads", {}).items()} != moved["reads"]:
            return "reads"
        if {a: set(x["could_be"]) for a, x in r["inputs"].items()} != moved["once"]:
            return "an input read once"
        if set(r["moved"]["surely"]) != moved["surely"] or set(r["moved"]["alone_explains"]) != moved["alone"]:
            return "who moved"
    else:
        want = "IMPOSSIBLE"
    TALLY[(source, want)] = TALLY.get((source, want), 0) + 1
    return None if r["outcome"] == want else f"outcome {r['outcome']} for {want}"


def trees(leaves, ops):
    if len(leaves) == 1:
        yield leaves[0]
        yield ("not", leaves[0])
        return
    for i in range(1, len(leaves)):
        for a in trees(leaves[:i], ops):
            for b in trees(leaves[i:], ops):
                for o in ops:
                    yield (o, a, b)
                    yield ("not", (o, a, b))


SHAPES = (("a", "b", "c"), ("a", "a", "b"), ("a", "b", "a"), ("a",), ("a", "b"), ("a", "a"))


def small(shapes=SHAPES):
    for leaves in shapes:
        ops = tuple(OPS2) if len(leaves) < 3 else ("and", "or", "imp")
        for phi in trees(leaves, ops):
            for v in itertools.product((T, F, Z), repeat=len(set(leaves))):
                for result in (T, F):
                    for source in zdetective.SOURCES:
                        yield phi, dict(zip(sorted(set(leaves)), v)), result, source


def grow(rng, n, names):
    if n == 1:
        x = rng.choice(names)
        return ("not", x) if rng.random() < .3 else x
    k = rng.randint(1, n - 1)
    f = (rng.choice(tuple(OPS2)), grow(rng, k, names), grow(rng, n - k, names))
    return ("not", f) if rng.random() < .2 else f


def one_shape(task):
    """Parts 1, 3 and 4 over one shape of small formulas, one result, one source: -> (tally, forced, told, grades)."""
    leaves, want_result, want_source = task
    TALLY.clear()
    forced = told = 0
    grades = {}
    for phi, marks, result, source in small((leaves,)):
        if (result, source) != (want_result, want_source):
            continue
        bad = compare(phi, marks, result, source)
        if bad is not None:
            raise SystemExit(f"FAIL: {bad}: {(phi, marks, result, source)}")
        if source != "world":
            continue
        r = zdetective.detective(phi, marks, result, source)
        if result == T and Z in marks.values() and judge(_show(phi), marks)["disposition"] == "EARNED":
            forced += 1
            told += r["outcome"] != "NO TRACE"
        for a, x in r["inputs"].items():
            if x["state"] == "pinned":
                seen = phi if result == T else ("not", phi)
                d = judge(_show(("imp", seen, a if x["could_be"] == [T] else ("not", a))), marks)["disposition"]
                grades[d] = grades.get(d, 0) + 1
    return dict(TALLY), forced, told, grades


def jobs():
    """At most three processes, fewer where the run is told to take less (ZTL_JOBS)."""
    try:
        return max(1, min(3, int(os.environ.get("ZTL_JOBS", "3"))))
    except ValueError:
        return 1


def main():
    print("1. every formula of up to three leaves, every marking, both results, both sources")
    with multiprocessing.Pool(jobs()) as pool:
        parts = pool.map(one_shape, [(s, r, w) for s in SHAPES for w in zdetective.SOURCES for r in (T, F)], chunksize=1)
    TALLY.clear()
    for tally, _f, _t, _g in parts:
        for k, v in tally.items():
            TALLY[k] = TALLY.get(k, 0) + v
    n = sum(TALLY.values())
    N["checks"] += n
    check("the whole enumeration was walked", n == 105624)
    print(f"   {n} cases agree with the enumeration")

    print("2. random larger formulas, all five connectives")
    rng = random.Random(20270101)
    for _ in range(3000):
        phi = grow(rng, rng.randint(4, 9), "abcde")
        marks = {a: rng.choice((T, F, Z, Z)) for a in sorted(set(occurrences(phi, [])))}
        case = phi, marks, rng.choice((T, F)), rng.choice(zdetective.SOURCES)
        bad = compare(*case)
        check(f"{bad}: {case}", bad is None)
    for k in sorted(TALLY):
        print(f"   {k[0]:5} {k[1]:22} {TALLY[k]}")
    check("every outcome was met", {k[1] for k in TALLY} == set(zdetective.OUTCOMES))
    check("a mark never moves: the judge's reading has no CHANGED", ("judge", "CHANGED BETWEEN READS") not in TALLY)

    print("3. what ZTL itself computed says nothing about the inputs it computed it from")
    forced, told = sum(p[1] for p in parts), sum(p[2] for p in parts)
    print(f"   {forced} EARNED claims over dirty inputs; of them the result tells something: {told}")
    check("a forced result leaves no trace", forced > 100 and told == 0)

    print("4. the worth of a recovered value: never EARNED on its own")
    grades = {}
    for p in parts:
        for d, v in p[3].items():
            grades[d] = grades.get(d, 0) + v
    print(f"   'result -> recovered value', by the judge: {grades}")
    check("the judge calls it classical only", set(grades) == {"UNEARNED, CLASSICALLY TRUE"})

    print("5. the examples of the head of the file")
    R = zdetective.detective
    r = R("key | pick", {"key": F}, T, "world")
    check("the door", r["outcome"] == "RECOVERED" and r["inputs"]["pick"]["could_be"] == [T] and not r["assumes_one_value"])
    check("the same F: a fact is sharp", R("a & b", {"a": T}, F, "world")["inputs"]["b"]["could_be"] == [F])
    check("the same F: a verdict is blurred", R("a & b", {"a": T}, F, "judge")["inputs"]["b"]["could_be"] == [F, Z])
    r = R("a", {}, F, "judge")
    check("the judge's F of a bare input: F or dirty, not F", r["inputs"]["a"]["could_be"] == [F, Z] and "a was F or Z" in zdetective.read_as(r))
    check("as a fact it is F", R("a", {}, F, "world")["inputs"]["a"]["could_be"] == [F])
    r = R("b | (b -> c)", {}, F, "world")
    check("beside the one that moved, what the other was", r["moved"]["surely"] == ["b"] and r["inputs"] == {"c": {"could_be": [F], "state": "pinned"}}
          and "c was F" in zdetective.read_as(r))
    check("no trace, and the premise it stands on", "one value for every read of a" in zdetective.read_as(R("a | ~a", {}, T, "world")))
    check("pairs are listed, ties of three are said not to be", "three or more" in zdetective.read_as(R("(a | b) & (c | d | e)", {}, T, "world")))
    check("Z itself recovered", R("~~a & ~(a & a)", {}, T, "judge")["inputs"]["a"]["could_be"] == [Z])
    r = R("a & ~a", {}, T, "world")
    check("the dirt caught", r["moved"] == {"surely": ["a"], "alone_explains": ["a"]}
          and {k: v["could_be"] for k, v in r["reads"].items()} == {"a@1": [T], "a@2": [F]})
    r = R("(a & ~a) | (b & ~b)", {}, T, "world")
    check("one of two moved, which is not known", r["moved"] == {"surely": [], "alone_explains": ["a", "b"]}
          and "at least one of a, b" in zdetective.read_as(r))
    check("a clean contradiction is not blamed on dirt", R("a & ~a", {"a": T}, T, "world")["outcome"] == "IMPOSSIBLE")
    r = R("(a | b | c) & d", {}, T, "world")
    check("a tie left beside a found value is said", r["outcome"] == "PARTLY RECOVERED"
          and r["excluded_example"] == {"a": F, "b": F, "c": F})
    check("no dirty input", zdetective.read_as(R("a", {"a": T}, T, "world")) == "no dirty input: nothing to recover")
    for wrong in (lambda: R("a", {}, T, None), lambda: R("a", {}, Z, "world"), lambda: R("a", {"a": "U"}, T, "world")):
        try:
            wrong()
            check("a wrong question is refused", False)
        except ValueError:
            check("a wrong question is refused", True)

    print("6. past the caps a refusal, never a guess")
    wide = "(" + " <-> ".join(f"x{i}" for i in range(14)) + ") <-> (" + " <-> ".join(f"x{i}" for i in range(14)) + ")"
    r = R(wide, {}, T, "world")
    check("fourteen inputs shared at one node", "refused" in r and "not computed" in zdetective.read_as(r))
    t0 = time.process_time()
    r = R(" & ".join(f"(p{i} | q{i})" for i in range(100)), {f"p{i}": F for i in range(100)}, T, "world")
    dt = time.process_time() - t0
    print(f"   100 dirty inputs used once: {r['outcome']} in {dt:.2f} s")
    check("a long read-once claim is answered", r["outcome"] == "RECOVERED" and dt < 20)
    r = R(" | ".join(f"p{i}" for i in range(20)), {}, T, "world")
    check("pairs not tried are said", "links_not_searched" in r and "not searched" in zdetective.read_as(r))
    check("twenty inputs, one of them T: NOT 'no trace'", r["outcome"] == "NARROWED"
          and set(r["excluded_example"].values()) == {F})

    print("7. sabotage: a broken module is caught")
    real = zdetective._possible
    caught = 0
    for name, broken in (("says everything is possible", lambda *a, **k: True),
                         ("forgets that a verdict F may stand on Z",
                          lambda p, m, res, mode, caps, held=(): False if any(v == Z for _a, v in held)
                          else real(p, m, res, mode, caps, held)),
                         ("reads a verdict as a fact",
                          lambda p, m, res, mode, caps, held=(): real(p, m, res, "completion", caps, held))):
        zdetective._possible = broken
        try:
            hit = next((c for c in small() if compare(*c) is not None), None)
        finally:
            zdetective._possible = real
        check(f"caught: {name}", hit is not None)
        caught += 1
    print(f"   {caught} of 3 caught")
    print(f"ZDETECTIVE GREEN — {N['checks']} checks")


if __name__ == "__main__":
    main()
