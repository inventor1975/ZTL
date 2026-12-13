# Stepwise grounding: a text -> ZFL documents, in passes (2026-12-13; run 2: laws -> defined rows)

The curator's discipline: first the atoms, all at the default; then the known values; then the judge; a mismatch is
fixed and judged again. Refined in discussion the same day: the only mismatches fixed are the ones visible WITHOUT the
verdict (a quote not in the text, a name that does not exist, a document the judge cannot read). The judge's verdict
is the result, not a hint for re-laying the ground: you never see it and never run it.

The structure rules are rule v2 of 2026-12-09 (frozen before the test texts), split over the passes. Nothing is added
to them here except the quote discipline: every non-default thing you write carries a quote from the text.

Work in the folder you are given. Write each pass to its own file, in order; do not go back to an earlier pass except
to fix what `check.py` reports.

## Pass 1 - atoms (atoms.json)

List every elementary statement about THE CASE AT HAND (this run, this object, this person, this event) that the
claims or the text's reasoning need. Each gets a short name ([a-z][a-z0-9_]*), a gloss (`means`) and a `quote`: the
words of the text it comes from (copied exactly; you may shorten with "..." between exact pieces).
- Everything is UNVERIFIED by default in this pass. Do not decide values here.
- A law ("always", "never", "if ... then", a definition, a general fact) is NOT an atom (rule 1, 4). Its letters,
  applied to this case, are atoms (rule 2).
- Do not add atoms for "such cases occur" or for the laws themselves (rule 4).
- If the text allows several readings or a question is ambiguous, one document per reading (rule 7).

    [{"question": "<the claim asked, in words>", "reading": "<only if several>",
      "atoms": [{"name": "a", "means": "...", "quote": "..."}]}]

## Pass 2 - links (links.json)

For each document from pass 1:
- DEFINED rows (rule 5): a statement whose value follows from other atoms (a computation, a definition, a "because"
  that passes the value along) is defined by a formula over other names. Never leave a derived statement unverified
  just because nobody looked at it directly. A defined row may be an atom from pass 1 (it then stops being a free atom)
  or a new name.
- The CLAIM (rule 6): the statement the text asks about or concludes, as a formula over the names. Not "all the laws
  hold" - except when the text's question IS whether its premises fit together (a paradox, a "contradiction from true
  facts"): then the claim is the conjunction of the laws applied to the case.
- A LAW THAT TIES VALUES TOGETHER ("exactly one of the two doors is open"; "if A then B" where B follows from A) is written as
  DEFINED rows (rule 1, 5): "exactly one of the two doors is open" -> keep door1_open free and define door2_open by
  "~door1_open". The judge's
  verdict reads only rows and the claim; a law that is not in a defined row (or in the claim) does not exist for it.
- `laws` is ONLY for probabilities: a law with probability 1 that the DEGREES of the atoms depend on ("exactly one
  ticket wins", when the tickets carry degrees). It is read by the degree computation alone, never by the verdict.
  Say whether the text gives it as the rules of the setup (`given_by: "setup"`) or someone tells it (`"told"`).
Every item carries a `quote`.

    [{"question": "...", "reading": "...",
      "defined": [{"name": "b", "means": "...", "formula": "~a", "quote": "..."}],
      "claim": {"formula": "a -> b", "quote": "..."},
      "laws": [{"formula": "~(a & b)", "given_by": "setup", "quote": "..."}]}]

## Pass 3 - values (values.json)

For each free atom (not defined), change the default ONLY with a quote that says it was settled IN THIS CASE (rule 3):
- `verified`: actually observed / measured / checked / proved / computed in this case, or fixed by the setup itself;
- `refuted`: checked and found false;
- everything else STAYS unverified - and also: a memory, a report, a testimony, an assumption, an axiom is NOT an
  observation; it stays unverified (you may still note what it is).
- A probability the text gives for an atom goes in `degree` ("4/5"), with its quote; a number the atom carries goes in
  `value`.
List only the atoms you change or give a degree/value; an atom not listed stays unverified.

    [{"question": "...", "reading": "...",
      "values": [{"name": "a", "status": "verified", "check": "<what settled it, a few words>", "quote": "...",
                  "degree": "4/5 (optional)", "value": "(optional)"}]}]

## Pass 4 - check (run it, fix only what it names)

    python3 <kit>/check.py <your folder> <the text file>

It prints the problems - a quote not found in the text, an unknown name, a value without a quote, a document the judge
cannot read - or READY. It never prints a verdict. Fix only what it names, rerun until READY. Do not import or run the
judge (zfl.run) yourself, and do not read the judge's specification: the verdict is not yours to see.

ZFL formulas: names joined by ~ (not), & (and), | (or), -> (implies), <-> (iff), ^ (xor), with parentheses.
