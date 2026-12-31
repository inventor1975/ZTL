ZTL (Zero-Trust Logic) is a logic for data that is not yours: someone else owns it and may change it between two reads. An unchecked input is marked Z, and every mention of it is read on its own. A connective answers "true" only if that holds under every reading. On checked data ZTL is ordinary classical logic.

A judge built on it says what a claim is worth: for example earned, refuted, still open, or true only classically, that is, if "it is still the same thing"; and it names what has to be checked. The theorems of the repository are checked in Lean 4 and use no axioms.

New in this version: two verdicts have clearer names, and a new theorem compares the judge with a program that guesses what it does not know: every such program somewhere says yes where a check can overturn it, and the judge there does not.

Code and proofs: https://github.com/inventor1975/ZTL. Try it: https://studio.ztljudge.com

Author: Vitaly Reznik. Written with substantial help from AI: Anthropic's Claude (this version: Claude Opus 5.6). The author directs the work and answers for it.
