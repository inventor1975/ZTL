# -*- coding: utf-8 -*-
"""
Must a way out of a box have a finite principle that can be presented?  Laid on ZFL in every reading, judged row by row.

The prediction was frozen and committed BEFORE this file: dilemmas/way_out.PREDICTION.md.  Each section prints its measurement
next to the prediction it tests; misses are reported as misses.

THE POINT OF THE LAYING.  "Must a way out have a principle" is several questions: about the box, about each thing in the box
(in one language, or in some language), about a last way out, and about what "counts" is agreed to mean.  The judge does not say
which reading is the right one; it says what each reading rests on.

UNEARNED, CLASSICALLY TRUE here and in the stands that import this one means TRUE IN CLASSICAL LOGIC, where each statement has one value
at all its occurrences.  In ZTL a dirty statement is read anew at each occurrence, and the claim is not earned.

WHAT THIS IS NOT.  Not a proof of the facts it cites (they are VR theorems, named as grounds) and not a new position.

Run:  python3 dilemmas/way_out.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

import zfl                                                      # noqa: E402

MISSES = []


def yes(name, means, ground):
    return {"name": name, "means": means, "status": "verified", "ground": ground}


def no(name, means, ground):
    return {"name": name, "means": means, "status": "refuted", "ground": ground}


def dirty(name, means, **more):
    return {"name": name, "means": means, "status": "unverified", **more}


BOXES = [yes("omega", "the box 0, 1, 2, ... has a presented principle: one more step", "VR.Ordinal.omega"),
         yes("double", "omega + omega has a presented principle", "VR.Ordinal.add"),
         yes("square", "omega * omega has a presented principle", "VR.Ordinal.mul"),
         yes("all", "the box of all our ordinals has a presented principle: start, step, way out", "VR.OrdinalSet.allOrd")]
D = "each thing in the box is named by a text of one language in which each text can be read"
W = "each thing in the box has some principle, the language not fixed or its good texts not recognisable"
LAST = "there is a last way out, with nothing after it"
D_NO = no("d", D, "VR.Ordinal.ord_not_enumerable")
LAST_NO = no("last", LAST, "VR.Ordinal.above_every_list")


def run(rows, claim):
    return zfl.run({"rows": rows, "claim": claim})


def judged(rows, claim):
    r = run(rows, claim)
    if not r["ok"]:
        raise SystemExit(f"the document was refused: {r['issues']}")
    return r["report"]["judge"]


def check(tag, text, rows, claim, want, extra=None):
    j = judged(rows, claim)
    got = j["disposition"]
    ok = got == want and (extra is None or extra(j))
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}\n         {claim}  ->  {got}"
          f"; credit {j.get('credit')}; to check {sorted(j.get('unverified', []))}; if stable {j.get('if_stable')}")
    if not ok:
        MISSES.append(f"{tag}: {got}, predicted {want}")
    return j


def main():
    print("S1. THE BOX")
    check("S1", "each box we built has a presented principle", BOXES, "omega & double & square & all", "EARNED")
    print("S2. A WAY OUT WITH NO PRINCIPLE SHOWN")
    check("S2a", "nobody presented it", [dirty("built", "this way out is built")], "built", "OPEN")
    r = run([yes("built", "this way out is built", "")], "built")
    codes = [i.get("code") for i in r.get("issues", [])]
    ok = not r["ok"] and "E_NOGROUND" in codes
    print(f"   [S2b] {'as predicted' if ok else 'MISS'}: called verified with no ground: accepted {r['ok']}, {codes}")
    if not ok:
        MISSES.append(f"S2b: {codes}")
    print("S3. EACH THING IN THE BOX, ONE READABLE LANGUAGE")
    listed = no("l", "a numbered list passes through all our ordinals", "VR.Ordinal.ord_not_enumerable")
    check("S3a", "the law itself", [dirty("d", D), listed], "((d -> l) & ~l) -> ~d", "UNEARNED, CLASSICALLY TRUE")
    check("S3b", "after the theorem", [D_NO], "d", "REFUTED")
    print("S4. EACH THING IN THE BOX, SOME LANGUAGE — as first laid; the mark 'no check possible' is a FAULT OF THE LAYING, see S8")
    w = dirty("w", W, uncheckable=True)
    check("S4a", "no proof, and a counterexample cannot be shown", [w], "w", "OPEN",
          lambda j: "UNREDEEMABLE" in str(j.get("credit")))
    check("S4b", "'either so or not so'", [w], "w | ~w", "UNEARNED, CLASSICALLY TRUE")
    print("S5. THE LAST WAY OUT")
    check("S5", "one more step is always there", [LAST_NO], "last", "REFUTED")
    print("S6. WHAT 'COUNTS' MEANS")
    p = "the principle of this way out is presented"
    counts = {"name": "counts", "means": "this way out counts (agreed: = presented)", "status": "defined", "ground": "pr"}
    check("S6a", "agreed: to count is to be presented; not presented yet", [dirty("pr", p), counts], "counts -> pr", "UNEARNED, CLASSICALLY TRUE")
    check("S6a'", "the same, presented", [yes("pr", p, "the-rule"), counts], "counts -> pr", "EARNED")
    check("S6b", "'counts' on its own, as in ZFC", [dirty("pr", p), dirty("counts", "this way out exists")], "counts -> pr", "OPEN")
    print("S7. THE PACKAGE")
    base = "omega & double & square & all & ~d & ~last"
    check("S7a", "what is settled", BOXES + [D_NO, LAST_NO], base, "EARNED")
    check("S7b", "with the unsettled reading added", BOXES + [D_NO, LAST_NO, w], base + " & w", "OPEN",
          lambda j: sorted(j.get("unverified", [])) == ["w"])
    print("S8. THE HIDDEN PREMISE: the excluded middle and choice (em), taken by ZFC, not taken by VR")
    check("S8a", "some principle, the language not fixed; no mark", [dirty("w1", "each thing has some principle in some language")],
          "w1", "OPEN", lambda j: "UNREDEEMABLE" not in str(j.get("credit")))
    w2 = dirty("w2", "one numbered language names each thing; which texts are good is not recognisable")
    em = "the excluded middle and choice hold"
    claim = "((em & w2) -> l) -> ~w2"
    check("S8b", "em taken, as in ZFC", [yes("em", em, "zfc"), w2, listed], claim, "UNEARNED, CLASSICALLY TRUE")
    check("S8c", "em not taken, as in VR", [dirty("em", em), w2, listed], claim, "OPEN",
          lambda j: "em" in j.get("unverified", []))
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + "".join("\n   " + m for m in MISSES))
    print("WAY OUT DONE")


if __name__ == "__main__":
    main()
