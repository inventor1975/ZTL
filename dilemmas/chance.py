# -*- coding: utf-8 -*-
"""
Is randomness only an infinite possibility, and how many answers were not written beforehand?  Laid on ZFL, judged row by row.

The prediction was frozen and committed BEFORE this file: dilemmas/chance.PREDICTION.md.  Each line prints its measurement next to
the prediction it tests; misses are reported as misses.  The theorems: lean/ZUnwritten.lean.

WHAT THE SHARE RESTS ON.  One round is one line of a mixture for all the questions at once: the question is free of the envelope and
the sides do not influence each other.  The hardware numbers are our own (QZ, calib/RESULTS.md, run E1b, ibm_fez, 2026-11-28); there
the qubits are neighbours and the questions were asked in batches, so neither condition is secured.

WHAT THIS IS NOT.  Not new physics, and not a proof that anything is without a cause.

Run:  python3 dilemmas/chance.py
"""
import itertools
import math
import zlib
from fractions import Fraction as Q

from way_out import MISSES, check, dirty, judged, yes


def note(tag, text, ok):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(tag)


def ring_wins(f):
    return sum(a == b for a, b in zip(f, f[1:])) + (f[0] != f[-1])


def share(questions, w):
    """At least this part of the rounds was not written beforehand (lean: share)."""
    return max(Q(0), 1 - questions * (1 - w))


def records():
    print("H. THE THESIS, IN FOUR CLAIMS")
    kinds = [((x, y), (a, b)) for x, y, a, b in itertools.product((0, 1), repeat=4)]
    fit = all(any(e[x] == a and e[2 + y] == b for e in itertools.product((0, 1), repeat=4)) for (x, y), (a, b) in kinds)
    check("H1", "a finite record never excludes a rule; an endless one may have none",
          [yes("fin", "each finite beginning has a rule", "ZUnwritten.finite_ruled_endless_not"),
           yes("endl", "some endless sequence has none on the list", "ZUnwritten.finite_ruled_endless_not")], "fin & endl", "EARNED")
    note("H2", f"an envelope fits each of the {len(kinds)} possible rounds: {fit}; so it fits every record, endless too", fit)
    two = [yes("all", "one of the two sides comes up, and nothing else can", "stipulated"), dirty("a", "heads"), dirty("b", "tails")]
    check("H3a", "both variants are listed: one of them comes", two, "((all -> (a ^ b)) & all) -> (a ^ b)", "UNEARNED, CLASSICALLY TRUE")
    check("H3b", "both variants are listed: it is heads", two, "((all -> (a ^ b)) & all) -> a", "OPEN")


def first():
    """Who was first (lean/ZFreeWill.lean).  Predicted and run first with the QZ judge (QZ calib/free_will.py, 2026-12-22); repeated here
    in integers, so that this repository can check it alone.  The nine questions of the Mermin-Peres square; two Bell pairs, one
    half of each on either side, written as a 4 x 4 table M: a question O of the first side makes O M, of the second M O^T."""
    print("F. WHO WAS FIRST")
    i2, x, z, j = [[1, 0], [0, 1]], [[0, 1], [1, 0]], [[1, 0], [0, -1]], [[0, -1], [1, 0]]
    kron = lambda a, b, k=1: [[k * a[r // 2][c // 2] * b[r % 2][c % 2] for c in range(4)] for r in range(4)]
    square = [[kron(x, i2), kron(i2, x), kron(x, x)], [kron(i2, z), kron(z, i2), kron(z, z)], [kron(x, z), kron(z, x), kron(j, j, -1)]]
    mul = lambda a, b: [[sum(a[r][k] * b[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
    turn = lambda a: [list(r) for r in zip(*a)]
    half = lambda o, v: [[(r == c) + v * o[r][c] for c in range(4)] for r in range(4)]        # twice the projection on the answer v
    pairs = kron(i2, i2)
    weight = lambda m: sum(e * e for row in m for e in row)
    lines = [[(r, c) for c in range(3)] for r in range(3)] + [[(r, c) for r in range(3)] for c in range(3)]
    same = spin = twin = 0
    for l, line in enumerate(lines):
        for cell in itertools.product(range(3), repeat=2):
            rec = {}
            for order in ("line", "cell"):
                for ans in itertools.product((1, -1), repeat=4):
                    m = pairs
                    for side in (("line", "cell") if order == "line" else ("cell", "line")):
                        if side == "line":
                            for (r, c), v in zip(line, ans):
                                m = mul(half(square[r][c], v), m)
                        else:
                            m = mul(m, turn(half(square[cell[0]][cell[1]], ans[3])))
                    rec[order, ans] = Q(weight(m), 4 * 4 ** 4)
            got = [a for a in itertools.product((1, -1), repeat=4) if rec["line", a]]
            same += all(rec["line", a] == rec["cell", a] for a in itertools.product((1, -1), repeat=4)) and sum(rec["line", a] for a in got) == 1
            spin += all(a[0] * a[1] * a[2] == (-1 if l == 5 else 1) for a in got)
            twin += cell in line and all(a[line.index(cell)] == a[3] for a in got)
    print(f"   every record has the same probability in both orders: {same} of 54 pairs of questions; signs of the lines: {spin} of 54;"
          f" equal answers on a common cell: {twin} of 18")
    names = {"freeA": "the first question is not fixed by the past", "freeB": "the second question is not fixed by the past",
             "noorder": "there is no fact who was first", "rule": "a rule gives the answers"}
    known = [yes("signs", "the signs of the lines", "computed-above"), yes("equal", "equal answers on a common cell", "computed-above"),
             yes("thm", "the law below", "ZFreeWill.rule_knows_who_was_first")]
    law = "((((((signs & equal) & freeA) & freeB) & noorder) -> ~rule) & (thm & (signs & equal)))"
    for tag, granted, claim, want in (("F1", ("freeA", "freeB", "noorder"), "~rule", "UNEARNED, CLASSICALLY TRUE"),
                                      ("F2", (), "~(((freeA & freeB) & noorder) & rule)", "UNEARNED, CLASSICALLY TRUE"),
                                      ("F3", (), "~noorder", "OPEN")):
        check(tag, f"granted: {', '.join(granted) or 'none of the four'}",
              known + [yes(n, t, "granted") if n in granted else dirty(n, t) for n, t in names.items()], f"{law} -> {claim}", want)


def after():
    """Written AFTER the first run, to read the two misses; not predictions."""
    print("A. AFTER THE RUN: WHAT 'ON CREDIT' SAYS IN H3b AND J2")
    two = [yes("all", "one of the two sides comes up, and nothing else can", "stipulated"), dirty("a", "heads"), dirty("b", "tails")]
    got = {c: judged(two, f"((all -> (a ^ b)) & all) -> {c}")["disposition"] for c in ("a", "b", "~a")}
    alone = {c: judged(two, c)["disposition"] for c in ("a", "b")}
    print(f"   from the full list: heads {got['a']}, tails {got['b']}, not heads {got['~a']}; said alone: heads {alone['a']}, tails {alone['b']}")
    print("   the same word for heads and for not heads: the list of variants does not say which one came")


def games():
    print("P. THE SHARE NOT WRITTEN BEFOREHAND")
    top = {m + 1: max(ring_wins(f) for f in itertools.product((0, 1), repeat=m + 1)) for m in range(1, 10)}
    note("P3", f"the ring, best envelope of all, questions: wins {top}", all(v == k - 1 for k, v in top.items()))
    ghz = max(((a + b + c) % 2 == 0) + ((a + e + f) % 2 == 1) + ((d + b + f) % 2 == 1) + ((d + e + c) % 2 == 1)
              for a, b, c, d, e, f in itertools.product((0, 1), repeat=6))
    note("H4a", f"three particles, 4 questions: the best envelope wins {ghz}, quantum theory wins 4: nothing suspect is left", ghz == 3)
    print("   the ring in quantum theory (each question lost with chance sin^2(pi / 2Q)); not written beforehand, at least:")
    rows = []
    for q in (4, 6, 10, 20, 100, 1000):
        rows.append(1 - q * math.sin(math.pi / (2 * q)) ** 2)
        print(f"      {q:5d} questions: {100 * rows[-1]:.1f}%")
    note("P5", "4 questions give sqrt(2) - 1, and the share grows towards 1 without reaching it",
         abs(rows[0] - (math.sqrt(2) - 1)) < 1e-12 and rows == sorted(rows) and rows[-1] < 1)
    two, three = share(4, Q(8349, 10000)), share(4, Q(1, 2) + Q(3658, 8000))
    print(f"   our chip, 99%: two particles, at least {float(two):.4f} of the rounds; three particles, at least {float(three):.4f}")


def judge():
    print("J. WHAT IT RESTS ON")
    third = dirty("third", "at least a third of the rounds was not written beforehand")
    base = [yes("meas", "the game was won in at least 0.8349 of the rounds", "QZ-calib-E1b")]
    law = "((meas & free & sep) -> third) & meas"
    free, sep = "the question is free of the envelope", "the sides do not influence each other"
    check("J1a", "neither condition granted", base + [dirty("free", free), dirty("sep", sep), third], f"({law}) -> third", "OPEN")
    check("J1b", "both granted", base + [yes("free", free, "granted"), yes("sep", sep, "granted"), third], f"({law}) -> third",
          "UNEARNED, CLASSICALLY TRUE")
    check("J2", "and so the difference has no cause at all", base + [yes("free", free, "granted"), yes("sep", sep, "granted"), third,
          dirty("nocause", "the difference has no cause at all")], f"({law}) -> nocause", "OPEN")


def rule30(n):
    """The centre column of Wolfram's rule 30: one line, started from a single 1."""
    cells, out = 1, []
    for t in range(n):
        out.append(cells >> t & 1)
        cells ^= cells << 1 | cells << 2
    return out


def foam(n=60000):
    """Added AFTER the first run (the curator, 16:00: an algorithm that computes itself, unpredictable from inside). Not a prediction."""
    print("R. A RULE THAT LOOKS LIKE CHANCE, IN THE BELL GAME")
    f = rule30(n)
    packed = bytes(sum(f[i + j] << j for j in range(8)) for i in range(0, n - 7, 8))
    print(f"   rule 30, {n} digits: ones {sum(f) / n:.4f}; {len(packed)} bytes, compressed {len(zlib.compress(packed, 9))};"
          f" a second run gives the same: {rule30(3000) == f[:3000]}")
    won = lambda a, b, x, y: (a ^ b) == (x & y)
    best = [e for e in itertools.product((0, 1), repeat=4) if sum(won(e[x], e[2 + y], x, y) for x in (0, 1) for y in (0, 1)) == 3]
    rounds = [f[i:i + 6] for i in range(0, n - 5, 6)]           # three digits pick an envelope, one is left out, two ask
    free = sum(won((e := best[r[0] + 2 * r[1] + 4 * r[2]])[r[4]], e[2 + r[5]], r[4], r[5]) for r in rounds)
    told = sum(won(r[0], r[0] ^ (r[4] & r[5]), r[4], r[5]) for r in rounds)
    print(f"   it writes the best envelopes, other digits ask: {free} of {len(rounds)} won; it knows the questions beforehand: {told} of {len(rounds)}")


def main():
    records()
    games()
    judge()
    first()
    after()
    foam()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("CHANCE DONE")


if __name__ == "__main__":
    main()
