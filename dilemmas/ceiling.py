# -*- coding: utf-8 -*-
"""
Is ZTL the logical ceiling, and does "unsolved" mean "to be refuted, or without a subject"?  Laid on ZFL, judged row by row.

The prediction was frozen and committed BEFORE this file: dilemmas/ceiling.PREDICTION.md.  Each line prints its measurement next
to the prediction it tests; misses are reported as misses.

The first half of the thesis is a theorem about the LAYING (lean/ZStableCeiling.lean `ceiling`): no judge that is never wrong and sees
only the formula and the marks says more than the completion judge ("never wrong" in the classical sense: each statement has one value
at all its occurrences; without that the ceiling is EARNED, lean/ZCeiling.lean).  Section C0 checks that the judge in the code IS that judge,
by brute force over every completion.  The second half is judged on four problems.

WHAT THIS IS NOT.  Not a proof of the facts it cites (Wiles, Goedel, Cohen, named as grounds).

Run:  python3 dilemmas/ceiling.py
"""
import itertools
import random

from way_out import MISSES, check, dirty, judged, no, yes
from between import MID_C, MID_L, NEXT, U

import ztljudge                                                 # noqa: E402  (way_out puts the root on the path)

THESIS = "unsolved -> (false | nosubject)"
CELLS = 3000


def formula(rng, depth):
    if depth == 0 or rng.random() < 0.2:
        return rng.choice("abcd")
    if rng.random() < 0.25:
        return f"~({formula(rng, depth - 1)})"
    return f"({formula(rng, depth - 1)}) {rng.choice(['&', '|', '->', '^'])} ({formula(rng, depth - 1)})"


def ceiling_in_the_code():
    """The judge's word against every completion: settled exactly where the completions agree."""
    rng, seen, bad = random.Random(20261222), {"T": 0, "F": 0, "open": 0}, []
    for _ in range(CELLS):
        text = formula(rng, 3)
        marks = {a: rng.choice("ZZTF") for a in "abcd"}
        used = [a for a in "abcd" if a in text]
        dirty_atoms = [a for a in used if marks[a] == "Z"]
        values = {ztljudge.judge(text, {**{a: marks[a] for a in used}, **dict(zip(dirty_atoms, v))})["verdict"]
                  for v in itertools.product("TF", repeat=len(dirty_atoms))}
        disp = ztljudge.judge(text, {a: marks[a] for a in used})["disposition"]
        want = values.pop() if len(values) == 1 else "open"
        got = "T" if disp.startswith("EARNED") else "F" if disp.startswith("REFUTED") else "open"
        seen[want] += 1
        if want != got:
            bad.append((text, marks, disp, want))
    return seen, bad


def main():
    print("C0. THE CEILING, IN THE CODE")
    seen, bad = ceiling_in_the_code()
    print(f"   {CELLS} random claims, all completions of each: settled T {seen['T']}, F {seen['F']}, open {seen['open']}; "
          f"the judge differs in {len(bad)}")
    if bad:
        MISSES.append(f"C0: the judge is not the completion judge: {bad[0]}")
    print("C1. 'UNSOLVED, HENCE FALSE OR WITHOUT A SUBJECT'")
    check("C1a", "Fermat's claim as it stood in 1990",
          [yes("unsolved", "in 1990 it was not solved", "history"), no("false", "it is false", "Wiles1995"),
           no("nosubject", "both answers fit the rules", "Wiles1995")], THESIS, "REFUTED")
    check("C1b", "the continuum hypothesis over ZFC",
          [yes("unsolved", "ZFC does not settle it", "Goedel1938+Cohen1963"), no("false", "ZFC refutes it", "Goedel1938"),
           yes("nosubject", "both answers fit the rules of ZFC", "Goedel1938+Cohen1963")], THESIS, "EARNED")
    check("C1c", "an arbitrary problem, known only to be unsolved",
          [yes("unsolved", "it is not solved", "observed"), dirty("false", "it is false"),
           dirty("nosubject", "both answers fit the rules")], THESIS, "OPEN")
    print("C2. NEITHER YES NOR NO")
    p = dirty("p", "the matter is so")
    check("C2", "it is neither so nor not so", [p], "~p & ~~p", "REFUTED IF STABLE")
    print("C3. THE THREE ACTS")
    check("C3a", "no act: so or not so", [p], "p | ~p", "EARNED IF STABLE")
    check("C3b", "switched on", [yes("p", p["means"], "act")], "p | ~p", "EARNED")
    check("C3c", "switched off", [no("p", p["means"], "act")], "p | ~p", "EARNED")
    print("C4. A CHOICE, SHOWN AS ONE")
    j = judged([dict(U, choice=True), MID_L, MID_C], NEXT)
    got = [a["disposition"] for a in j["choice"]["answers"]]
    print(f"   an infinity in between on the next rung: {j['disposition']}; under L {got[0]}, under Cohen's extension {got[1]}")
    if (j["disposition"], got) != ("OPEN", ["REFUTED", "EARNED"]):
        MISSES.append(f"C4: {j['disposition']}, {got}")
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("CEILING DONE")


if __name__ == "__main__":
    main()
