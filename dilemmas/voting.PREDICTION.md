# Voting paradoxes (doctrinal paradox, Condorcet's cycle) — FROZEN PREDICTION (written before voting.py exists)

2026-12-22 01:46, by Logic2 (Claude Opus 5.6). The curator, 2026-12-22: find a paradox, mathematics first, and test ZTL or QZ on it;
then: a prediction of my own, the freeze, then ZFL and the judge. The stand is written after this file is committed and
is compared to THIS text line by line; misses are reported as misses. The number in brackets is my confidence.

## ALREADY SEEN, so not a prediction (a probe run before this file)
- the majorities themselves in the three-judge table are EARNED (p, q) and REFUTED (p & q); "p & q" with p, q
  unverified is OPEN;
- p & q & ~(p & q) on unverified p, q is REFUTED IF STABLE; "the cycle fits an order" taken as verified is REFUTED;
- three voters, each issue decided on its own, unanimity kept, always an answer: 7 rules survive, 3 are dictators.

## The skeleton, in words
Three judges on p (there was a contract), q (it was breached), and p & q (liable): TT, TF, FT. The majority says p, says
q, and denies p & q. Condorcet: a > b > c, b > c > a, c > a > b; the majority has a > b, b > c, c > a. Both are ONE
shape: k sentences that cannot all hold, k voters, each voter rejecting exactly one of them.
Two different things must be kept apart: "the majority said p" (the ballots prove it) and "p" (they do not).

NOT CLAIMED: new mathematics. Known: List and Pettit 2002 (impossibility); Dietrich and List 2007 (quota rules);
Dokow and Holzman 2010 (abstention gives oligarchy); the quota (k-1)/k, k the size of a largest minimal inconsistent
set; Abramsky and Hardy 2012 (logical Bell inequalities: k jointly contradictory formulas, the probabilities sum to at
most k-1). Possibly ours: the reading, the axiom-free proofs, and one judge for both.

## V1 — the doctrinal paradox as a ZFL document
Rows: p, q unverified; mp, mq, mn verified on the ballots ("the majority said p / said q / denied p & q").
- V1a. Claim p & q: OPEN, and what must be checked is p and q, not the ballots. [0.95]
- V1b. Claim "the majority is right each time", (mp -> p) & (mq -> q) & (mn -> ~(p & q)): REFUTED IF STABLE. The
  ballots alone refute it, with nothing known about the case; not plain REFUTED, since p and q occur twice. [0.9]
- V1c. Drop any ONE of the three trusts: OPEN in all three cases. [0.9]
- V1d. p and q verified with NO ground (the majority's word taken for the fact): p & q does not come out as plainly
  earned; the report puts it on credit and names p and q. [0.85]

## V2 — Condorcet's cycle, the same document shape
Rows x (a > b), y (b > c), z (c > a) unverified, their majorities verified; an order: ~(x & y & z) & (x | y | z).
- V2a. The three trusts and the order together: REFUTED IF STABLE. [0.9]
- V2b. Any two trusts and the order: OPEN in all three cases. [0.9]

## V3 — counting
- V3a. The 7 surviving rules are exactly "yes iff every member of a fixed non-empty coalition says yes", the same
  coalition for p, q and p & q. [0.95]
- V3b. The rules with f(b and c) = f(b) and f(c), f(all yes) = yes, f(all no) = no: 2^n - 1, i.e. 3, 7, 15 for
  n = 2, 3, 4. [0.95]
- V3c. All profiles equally likely, three voters: the doctrinal paradox in 6 of 64, Condorcet's cycle in 12 of 216. [0.9]
- V3d. k jointly impossible sentences, n voters, each sentence rejected by at most r voters: all k can be accepted
  together iff k*r >= n. Exhaustively for k = 2..4, n = 1..6: 0 exceptions. [0.95]
- V3e. A chain of 10 links, 10 agents, each link confirmed by 9 of 10: there is a profile in which NO agent confirms
  the whole chain; with every link rejected by nobody this cannot happen. [0.97]

## V4 — QZ: is the cycle a quantum-like (contextual) thing?
My answer in advance: NO. The likeness is of form (any two fit, all three do not), not of nature: the voters themselves
are the joint table that a contextual case lacks.
- V4a. A three-level system, one basis state per voter, mixed 1/3 each; x, y, z = the span of the voters who hold it.
  Each has probability 2/3, each pair 1/3; x & y & z is false in the lattice; the order claim is true there. The sum
  2/3 * 3 = 2 = k - 1: the cycle sits exactly ON the logical Bell bound, not above it. [0.9]
- V4b. CHSH as four formulas a0<->b0, a0<->b1, a1<->b0, ~(a1<->b1) (jointly contradictory, k = 4) on a Bell pair: each
  has probability 1/2 + r2/4, the sum is 2 + r2 = 3.414 > 3. No electorate of consistent voters gives such shares. [0.9]
- V4c. On that conjunction the kernel says REFUTED IF STABLE and the QZ layer WITHDRAWS it; on the cycle's x & y & z
  the stable layer is not withdrawn. [0.75]

## V5 — Lean, for any number of voters, on the empty axiom list
- V5a. quota_witness: if each of k sentences is rejected by r_i voters and the r_i sum to less than n, some ONE voter
  holds all k. So the accepted set has a named witness and cannot be contradictory. [0.95]
- V5b. quota_sharp: for every k >= 1, k voters each rejecting a different sentence: each sentence is rejected once, and
  no voter holds all. Both paradoxes above are the case k = 3. [0.95]
- V5c. coalition: a rule on ballots that preserves "and", says yes on all-yes and no on all-no, is "yes iff everyone in
  C says yes" for a non-empty C (a FINITE list of voters). [0.8 on the empty list; the trap is equality of functions,
  so ballots will be lists, or the rule will be assumed to respect pointwise equality]
- V5d. Sabotage: replacing "less than n" by "at most n" in V5a makes the STATEMENT false (refuted by V5b's profile), not
  only unprovable. [0.97]

## What would change my mind
V1b or V2a coming out OPEN (then the judge does not see a contradiction that the ballots already hold); V4a above the
bound; V5a needing an axiom.
