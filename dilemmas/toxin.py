# -*- coding: utf-8 -*-
"""
Kavka's toxin puzzle (G. Kavka, "The Toxin Puzzle", Analysis 43 (1983) 33-36).

A billionaire pays you a million tomorrow morning if at midnight tonight you INTEND to drink a toxin tomorrow
afternoon. The toxin makes you ill for a day and does no lasting harm. You need not drink to get the money. The
argument: tomorrow there is no reason to drink; you know that now; so you cannot intend; so no money.

The laying and the prediction were written and frozen first: toxin.PREDICTION.md (+ .sha256). Three names -
I "at midnight I intend to drink", D "tomorrow afternoon I drink", M "I get the money" (the offer: M := I) - and six
readings that differ only in the GROUND of I and of D. Every reading is one ZFL document.

MEASURED 2026-12-24 (prediction frozen first; 7 of 8 hold, 1 miss):
  R1 act by act (D := gain, refuted; I := D): every name GROUNDED false, `~M` EARNED. No paradox.
  R2 resolute (D := I, I := D): {D, I} UNDERDETERMINED, 2 classical models, refusal until stipulation; `M` OPEN.
     MISS (P4): I predicted `M <-> D` EARNED IF STABLE (now UNEARNED, CLASSICALLY TRUE); the judge says OPEN, though the claim holds in both
     classical models and is EARNED under either stipulation (X1, X2). The judge has no "true under every
     stipulation" disposition for an underdetermined component; UNEARNED, CLASSICALLY TRUE is kept for dirty inputs.
  R3 intention for the reward (I := pays; D := gain): `I & ~D` EARNED, `I -> D` REFUTED.
  R4 the act dirty (D unverified, I := D): `I -> D` UNEARNED, CLASSICALLY TRUE - classical only.
  R5 an unchecked disposition (D := I & keeps): `M` OPEN, check `keeps`; refuted -> `~M` EARNED;
     verified (X3) -> UNDERDETERMINED again: a record of kept plans does not settle it.
  R6 the commitment as a choice: `M` OPEN; commit gives EARNED, ~commit gives REFUTED.
  No reading has a PARADOX component: the puzzle holds no liar. The resolute pair is a truth-teller.

WHAT THIS IS NOT: a verdict for either side of the literature (Kavka, Bratman against Gauthier, McClennen). The
machine shows what each side's ground makes of the same three names.

Run:  python3 dilemmas/toxin.py
"""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import zfl                                                      # noqa: E402

MEANS = {"I": "at midnight I intend to drink the toxin tomorrow afternoon", "D": "tomorrow afternoon I drink the toxin",
         "M": "I get the million", "gain": "drinking brings me something when the time comes",
         "pays": "intending pays a million", "keeps": "I am one who carries out plans", "commit": "I bind myself to drink"}

def defined(n, f): return {"name": n, "status": "defined", "ground": f, "means": MEANS[n]}
def fact(n, yes, g): return {"name": n, "status": "verified" if yes else "refuted", "ground": g, "means": MEANS[n]}
def dirty(n, **kw): return dict({"name": n, "status": "unverified", "means": MEANS[n]}, **kw)

OFFER = defined("M", "I")
READINGS = {
    "R1": [fact("gain", False, "the-money-is-settled-in-the-morning"), defined("D", "gain"), defined("I", "D"), OFFER],
    "R2": [defined("D", "I"), defined("I", "D"), OFFER],
    "R3": [fact("pays", True, "the-offer"), fact("gain", False, "the-money-is-settled-in-the-morning"),
           defined("I", "pays"), defined("D", "gain"), OFFER],
    "R4": [dirty("D"), defined("I", "D"), OFFER],
    "R5": [dirty("keeps"), defined("D", "I & keeps"), defined("I", "D"), OFFER],
    "R5-refuted": [fact("keeps", False, "a-known-record-of-dropped-plans"), defined("D", "I & keeps"), defined("I", "D"), OFFER],
    "R6": [dirty("commit", choice=True), defined("I", "commit"), defined("D", "I"), OFFER],
    # EXTRA, added after the predicted runs were read (not in the frozen prediction):
    "X1-stipulate-drink": [fact("D", True, "stipulated"), defined("I", "D"), OFFER],
    "X2-stipulate-not": [fact("D", False, "stipulated"), defined("I", "D"), OFFER],
    "X3-keeps-verified": [fact("keeps", True, "a-known-record-of-kept-plans"), defined("D", "I & keeps"), defined("I", "D"), OFFER],
}
CLAIMS = [("R1", "~M"), ("R2", "M"), ("R2", "M <-> D"), ("R3", "I & ~D"), ("R3", "I -> D"), ("R4", "I -> D"),
          ("R5", "M"), ("R5-refuted", "~M"), ("R6", "M"),
          ("X1-stipulate-drink", "M <-> D"), ("X1-stipulate-drink", "M"), ("X2-stipulate-not", "M <-> D"),
          ("X2-stipulate-not", "~M"), ("X3-keeps-verified", "M")]

def run(reading, claim):
    r = zfl.run({"rows": READINGS[reading], "claim": claim})
    if not r.get("ok"):
        return {"refused": [i for i in r.get("issues", []) if i.get("level") == "error"]}
    rep = r["report"]; j = rep["judge"]
    return {"verdict": j["verdict"], "disposition": j["disposition"], "why": j.get("why"), "choice": j.get("choice"),
            "passport": rep.get("passport"), "kinds": {n: (v["kind"], v["value"]) for n, v in (rep.get("passport_rows") or {}).items()}}

if __name__ == "__main__":
    out = []
    for reading, claim in CLAIMS:
        a = run(reading, claim); out.append({"reading": reading, "claim": claim, **a})
        print(f"{reading:18s} claim {claim:8s} ->", a.get("verdict"), "|", a.get("disposition"), "|", (a.get("why") or "")[:230])
        if a.get("refused"): print("            REFUSED:", a["refused"])
        if a.get("passport"): print("            passport:", json.dumps(a["passport"]))
        if a.get("kinds"): print("            names:", a["kinds"])
        if a.get("choice"): print("            choice:", json.dumps(a["choice"]))
    paradox = [o["reading"] for o in out for c in (o.get("passport") or []) if c["kind"] == "PARADOX"]
    print("PARADOX components in any reading:", paradox or "none")
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "toxin.results.json"), "w"), indent=1)
