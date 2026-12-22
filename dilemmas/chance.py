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
    check("H3a", "both variants are listed: one of them comes", two, "((all -> (a ^ b)) & all) -> (a ^ b)", "EARNED IF STABLE")
    check("H3b", "both variants are listed: it is heads", two, "((all -> (a ^ b)) & all) -> a", "OPEN")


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
          "EARNED IF STABLE")
    check("J2", "and so the difference has no cause at all", base + [yes("free", free, "granted"), yes("sep", sep, "granted"), third,
          dirty("nocause", "the difference has no cause at all")], f"({law}) -> nocause", "OPEN")


def main():
    records()
    games()
    judge()
    after()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("CHANCE DONE")


if __name__ == "__main__":
    main()
