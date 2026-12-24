# Backward induction — the laying and the prediction, written BEFORE the judge is run (2026-12-24, Logik2)

**The cases** (statements checked today: Wikipedia "Centipede game", "Traveler's dilemma", "Backward induction";
SEP "Epistemic Foundations of Game Theory" and "Game Theory" through a reader agent, partly as a summary).
- Centipede (R. Rosenthal, J. Econ. Theory 25 (1981) 92-100). Two players move in turn; the mover takes (the game
  ends) or pushes. Four nodes, movers A, B, A, B. Payoffs (A, B): take at 1: (1, 0); at 2: (0, 2); at 3: (3, 1);
  at 4: (2, 4); nobody takes: (4, 3). The comparisons 4 > 3, 3 > 2, 2 > 1, 1 > 0 are the page's; the last pair is mine.
  The induction: B takes at 4, so A takes at 3, so B takes at 2, so A takes at 1 and the players get (1, 0).
  The doubling version (piles 4 and 1, both doubled by every push) is used for one number.
- Traveler's dilemma (K. Basu, Amer. Econ. Rev. 84 (1994) 391-395). Two claims, integers 2..100. Equal: each gets the
  claim. Unequal: both get the lower one, the lower claimant +2, the higher -2. The induction: 99 is no worse than 100,
  then 98 no worse than 99, ... down to (2, 2).
- The dispute (Aumann 1995 for; Reny, Bicchieri, Binmore, Stalnaker against or qualifying): the step computed at a
  node off the path uses "the players are rational" at a node that is reached only if a player was not.

**The laying, in words.** `t1..t4` = "at node k the mover takes". `w1..w4` = "a mover who is not rational takes at
node k" (a whim: dirty, nobody can check it). A rational mover takes exactly when the next one takes (shown by
arithmetic, N1); the last one takes when rational:
`t4 := r4 | (~r4 & w4)`, `tk := (rk & t(k+1)) | (~rk & wk)`.
- A. Node by node: `r1..r4` are four separate premises, all granted (verified) - rationality at every node, reached or not.
- A', one receipt missing: as A with ONE `rk` dirty (four documents).
- B. Player by player: one name per player, `rA` for nodes 1 and 3, `rB` for nodes 2 and 4, both dirty.
- C. At node 2, B's own ledger: `rB` verified, `rA` refuted (what B has just seen under B), whims dirty.
- C', the same moment, node by node: `r1` refuted, `r2, r3, r4` verified.

**Prediction: logic.**
- L1. A: `t1` EARNED; `~t1` ("node 2 is reached") REFUTED.
- L2. A': `t1` is not EARNED in any of the four documents.
- L3. B: `~t1 -> ~(rA & rB)` ("if node 2 is reached, the premise is false") is EARNED IF STABLE - true classically, not earned.
- L4. C: `t2` ("B takes at node 2", the induction's own step) is OPEN, and the judge names `w3` as the check.
- L5. C': `t2` is EARNED.
- L6. No document has a PARADOX or UNDERDETERMINED component: unlike the surprise examination, the centipede holds
  no liar. The dispute is one word, "rational", with two grounds (per node / per player), as in the toxin puzzle.

**Prediction: numbers.**
- N1. The nine comparisons behind "take exactly when the next one takes" for the four-node game: 9 of 9 EARNED.
- N2. Doubling centipede: the chance p that the other takes, at which pushing and taking are worth the same
  (`2*p + 16*(1 - p) == 4`), is solved exactly: p = 6/7. `2*p + 16*(1 - p) > 4` for p in [0, 0.85]: EARNED.
- N3. Traveler: "99 is never worse than 100" against every claim 2..100: 99 of 99 EARNED.
- N4. For every j = 2..98: "100-j is never worse than 101-j" against every claim up to 101-j: all EARNED; against the
  one claim 102-j it is REFUTED (97 of 97). Each step after the first is paid by the step before it.
- N5. Of the 4950 unordered pairs of claims exactly one, (2, 2), has no gainful move; the judge finds the gainful
  move of each of the other 4949 EARNED.
- N6. "Claiming 100 pays more than claiming 2" against every claim 7..99 (`y - 2 > 4`): EARNED; the claim at which
  the two are equal is solved as y = 6.
- N7. The step written for all claims at once, the claim occurring twice (`(y - 1) + 2 > y`, y in [3, 100]): EARNED.

What would count against me: any line above coming out otherwise.
