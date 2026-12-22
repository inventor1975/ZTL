# -*- coding: utf-8 -*-
"""
The parts of the continuum written by a maze with a FINITE PLAN: is there an infinity in between?  Laid on ZFL, judged row by row.

The prediction was frozen BEFORE the proof and before this file: VR, notes_limits/PREDICTION_FINITE_SCHEMES_20261222.md (F6).
Each line prints its measurement next to the prediction it tests; misses are reported as misses.

THE POINT OF THE LAYING.  "The list holds the whole part" has two readings: it misses nobody (free), and each member's place in it is
given (costs one kind of question: is a lamp lit in an endless row?).  Section P3 puts the promise made before the work, "with no
debt", to the judge.

WHAT THIS IS NOT.  Not a proof of the facts it cites (they are VR theorems, named as grounds).

Run:  python3 dilemmas/finite_plan.py
"""
from way_out import MISSES, check, dirty, no, yes

PLAN = "VR.Continuum.FinitePlan."
TEST = yes("test", "a finite test on the plan answers yes or no", PLAN + "big")
ROOM = yes("room", "when the test says yes, there is room for the whole continuum, by an act", PLAN + "big_roomy")
MISS = yes("nomiss", "when the test says no, the list read off the plan misses nobody", PLAN + "misses_nobody")
NOROOM = yes("noroom", "when the test says no, there is no room for the whole continuum", PLAN + "small_not_roomy")
LAMP = "of every endless row of lamps it is told whether one is lit (LPO)"
PLACE = "when the test says no, the place of each member in the list is given"
FORTH = yes("forth", "if the lamps are told, the places are given", PLAN + "plan_from_lpo")
BACK = yes("back", "if the places are given, the lamps are told", PLAN + "plan_gives_lpo")
place = {"name": "place", "means": PLACE, "status": "defined", "ground": "lamp"}


def main():
    free = [TEST, ROOM, MISS, NOROOM]
    print("P1. NOTHING IN BETWEEN, list = misses nobody")
    check("P1", "the test, the room, the list, no room beside the list", free, "test & room & nomiss & noroom", "EARNED")
    print("P2. THE PLACE IN THE LIST")
    lamp = dirty("lamp", LAMP)
    check("P2a", "the place is worth the lamp question (both ways proved)", [lamp, place, FORTH, BACK], "place", "OPEN",
          lambda j: sorted(j.get("unverified", [])) == ["lamp"])
    check("P2b", "the excluded middle taken, as in ZFC: the lamps are told", [yes("lamp", LAMP, "zfc"), place], "place", "EARNED")
    check("P2c", "Brouwer's continuity taken: the lamps are not told", [no("lamp", LAMP, "brouwer"), place], "place", "REFUTED")
    print("P3. THE PROMISE OF 14:33: settled fully AND with no debt")
    check("P3", "the free part together with the places", free + [lamp, place], "test & room & nomiss & noroom & place", "OPEN",
          lambda j: sorted(j.get("unverified", [])) == ["lamp"])
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("FINITE PLAN DONE")


if __name__ == "__main__":
    main()
