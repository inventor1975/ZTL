# Chance — prediction, written before the Lean file and before the stand (2026-12-22)

The curator (15:33): "It seems to me that randomness is defined only by an infinite possibility. For anything finite is an enumeration
of all the variants and, as a fact, determinism." And (15:25): "True randomness must give different things from the start."

THE THESIS IS LAID AS FOUR CLAIMS, which I expect to part ways.

- H1. "A finite record never excludes a rule." TRUE [0.97]. One countable list of rules meets every finite beginning; and the same list
  misses some endless sequence. So "there is no rule for it" can be said of an endless sequence only. Here the thesis is right.
- H2. "An endless record would exclude that the answers were written beforehand." FALSE [0.95]. For every record, endless too, of
  questions asked and answers given, there are envelopes written beforehand that give exactly it. So the length of the record is not
  what decides; that the question was not known to the writer of the envelope is.
- H3. "To list all the variants is determinism." FALSE [0.9]. The judge: with both variants listed and nothing else possible, "it is
  this one" stays OPEN.
- H4. "For a finite set of questions a part of the rounds always stays suspect; it goes to nothing only with infinitely many
  questions." TRUE for two particles with two answers on the ring of questions, FALSE in general [0.85]: the three-particle game (GHZ,
  four questions) leaves nothing suspect in theory, already finite.

THE SHARE. A game has Q questions; an envelope loses at least one of them. In each round one question is asked, chosen freely.
- P1. The weight of the rounds with answers written beforehand is at most the total of the losses: written <= (sum over the questions
  of the chance to lose). So unwritten >= 1 - Q * (1 - w), w the mean chance to win. Zero axioms [0.95].
- P2. The bound cannot be improved from w alone: for every split there is a mixture that reaches it [0.9]. (The rounds not written
  beforehand win everything there; quantum theory does not allow that for two particles, so for quantum rounds the bound may be loose.)
- P3. The ring of m + 1 questions: an envelope wins at most m, for every m >= 1; and m is reached [0.95].
- P4. No losses at all: no round was written beforehand [0.97].

NUMBERS FROM OUR OWN CHIP (ibm_fez, 2026-11-28, run E1b, 99%, taken from QZ calib/RESULTS.md; so these are a computation from known
data, NOT a prediction): two particles, w >= 0.8349: unwritten >= 0.3396. Three particles, M >= 3.658, w = 1/2 + M/8 >= 0.95725:
unwritten >= 0.829. The first was told to the curator at 15:26 as "at least a third".
- P5. In theory (exact): two particles, four questions: sqrt(2) - 1 = 0.414 of the rounds; on the ring the share
  not written beforehand grows with the number of questions towards 1 [0.95; cited: Barrett, Kent, Pironio 2006].

WHAT THE SHARE RESTS ON: the question is free of the envelope; the sides do not influence each other. On our chip neither is secured:
the qubits are neighbours, and the questions were asked in batches, not drawn anew for each round.
- J1. The judge: "a third of the rounds was not written beforehand" with neither condition granted: OPEN; with both: settled [0.9].
- J2. "The difference has no cause at all": OPEN in every case [0.9]: "not written beforehand in either envelope" is not "without a cause".

## Measured (2026-12-22)

- H1, H2, H4, P1-P5, J1 as predicted. `lean/ZUnwritten.lean`: twelve theorems, each on the empty axiom list; Agda twin
  `ZTL/ZUnwritten.agda`.
- H3b and J2: TWO MISSES. I expected OPEN; the judge says ON CREDIT: the claim passes on the marks as they stand and can die when one
  is checked. Read after the run: from the full list of variants "heads", "tails" and "not heads" all get the same ON CREDIT, so the
  claim H3 itself stands (the list does not say which one came), but my word for the disposition was wrong.
- P5, the growth with the number of questions, is computed from the textbook quantum value, not proved in Lean.
- F1-F3 (who was first) were predicted and first run with the QZ judge (its repository, calib/free_will, 2026-12-22, frozen before that
  run); they are repeated in this stand, with an independent calculation in integers: 54 of 54, no difference from the QZ judge.
- The part on rule 30 was added after the first run and had no prediction.
