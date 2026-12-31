# -*- coding: utf-8 -*-
"""
Is there an infinity in between?  The continuum hypothesis laid on ZFL by HOW the part is given, judged row by row.

The prediction was frozen and committed BEFORE this file: dilemmas/between.PREDICTION.md.  Each line prints its measurement next
to the prediction it tests; misses are reported as misses.

It continues continuum.py, which marked "true for the closed parts" T on the word of the classical theorem and did not claim its
price.  The price is now a theorem of VR: the maze question ("is there an endless way, with infinitely many doors at each turn?").

WHAT THIS IS NOT.  Not a proof of the facts it cites (VR theorems and the classical ones, named as grounds), not new mathematics.

Run:  python3 dilemmas/between.py
"""
from way_out import MISSES, check, dirty, no, yes

FIN = yes("fin", "each part built by finitely many acts is listed, or has room for the whole continuum", "VR.ByRule.finite_dichotomy")
FIN_MID = no("finmid", "some part built by finitely many acts lies in between", "VR.ByRule.finite_dichotomy")
MAZE = dirty("maze", "for each maze with infinitely many doors at each turn it is answered whether an endless way exists")
MAZE_ZFC = yes("maze", MAZE["means"], "zfc-excluded-middle-and-choice")
WRITTEN = {"name": "written", "means": "each part written by a maze is listed, or has room for the whole continuum (VR theorem: "
           "exactly the maze question)", "status": "defined", "ground": "maze"}
U = dirty("u", "the universe is Goedel's L (else: Cohen's extension of L)")
MID_L = no("midl", "in L some part that no endless way writes lies in between by size", "Goedel1938")
MID_C = yes("midc", "in Cohen's extension of L some part that no endless way writes lies in between by size", "Finkel-arXiv-0910.1268")
NEXT = "((u & midl) | (~u & midc))"


def names(*want):
    return lambda j: sorted(j.get("unverified", [])) == sorted(want)


def main():
    print("B1. BUILT BY FINITELY MANY ACTS")
    check("B1a", "listed or roomy", [FIN], "fin", "EARNED")
    check("B1b", "one of them lies in between", [FIN_MID], "finmid", "REFUTED")
    print("B2. WRITTEN BY A MAZE (closed, Borel, analytic)")
    check("B2a", "listed or roomy, mazes unanswered", [MAZE, WRITTEN], "written", "OPEN", names("maze"))
    check("B2b", "the same, mazes answered by the excluded middle and choice", [MAZE_ZFC, WRITTEN], "written", "EARNED")
    check("B2c", "one of them lies in between", [MAZE, WRITTEN], "~written", "OPEN", names("maze"))
    print("B3. THE NEXT RUNG: BRANCHES THAT NO ENDLESS WAY WRITES")
    check("B3a", "one of them lies in between, universe not named", [U, MID_L, MID_C], NEXT, "OPEN", names("u"))
    check("B3b", "the same with the mazes answered", [MAZE_ZFC, U, MID_L, MID_C], f"maze & {NEXT}", "OPEN", names("u"))
    print("B4. THE CENTAUR")
    desc = yes("desc", "an infinity in between is described in words", "Cantor1878")
    pres = dirty("pres", "an infinity in between is presented")
    counts = {"name": "counts", "means": "an infinity in between counts (agreed: = presented)", "status": "defined", "ground": "pres"}
    check("B4a", "it is described, so it is presented", [desc, pres], "desc -> pres", "OPEN", names("pres"))
    check("B4b", "it counts (= it is presented)", [pres, counts], "counts", "OPEN", names("pres"))
    check("B4c", "no finite number of our acts builds it", [FIN_MID], "~finmid", "EARNED")
    check("B4d", "no rule whatever gives it", [FIN_MID, MAZE, WRITTEN, U, MID_L, MID_C], f"~finmid & written & ~{NEXT}", "OPEN",
          names("maze", "u"))
    print("B5. EITHER WAY")
    mid = dirty("mid", "an infinity in between exists")
    check("B5", "there is one or there is none", [mid], "mid | ~mid", "UNEARNED, CLASSICALLY TRUE")
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("BETWEEN DONE")


if __name__ == "__main__":
    main()
