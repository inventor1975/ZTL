# EFX (envy-freeness up to any good) through the judge — results

Started 2026-12-24 (the curator: «Берём!» — the open question of fair division; first repeat what is known).
The search is plain arithmetic; the judge (`zfl.run`, numeric floor, exact) confirms each inequality.

## The problem and where it stands (read 2026-12-24 from the papers' pages, through a reader agent)

Additive valuations: an EFX allocation exists for 3 agents (Chaudhury, Garg, Mehlhorn); for 4 agents with at most 9
goods (arXiv 2608.08590, August 2026) and at most 10 goods (arXiv 2612.36871, 22 December 2026). For 4 or more
agents in general it is OPEN (Epoch AI lists it as unsolved: a counterexample with n >= 4 is asked for).
Monotone, non-additive valuations: a counterexample with 3 agents and 8 goods (arXiv 2604.18216, April 2026).
Chores, additive, n >= 4: a counterexample (He, Tao, arXiv 2606.08872, June 2026).

## Step 1a — known existence, repeated (`efx.py 200`, seed 20261224, 177 s)

Random instances, integer values. For each: the first EFX allocation in lexicographic order (plain search), then the
judge on every EFX inequality of it (one document per ordered pair of agents), and on one inequality that breaks a
random non-EFX allocation of the same instance.

| agents | goods | values | instances | without an EFX allocation | judge on the found one | judge on the broken one |
|---|---|---|---|---|---|---|
| 2 | 4 | 0..5 | 200 | 0 | 399 EARNED | 200 EARNED |
| 2 | 6 | 0..9 | 200 | 0 | 400 EARNED | 200 EARNED |
| 3 | 4 | 0..5 | 200 | 0 | 1194 EARNED | 200 EARNED |
| 3 | 6 | 0..9 | 200 | 0 | 1200 EARNED | 200 EARNED |
| 3 | 8 | 0..20 | 200 | 0 | 1200 EARNED | 200 EARNED |
| 4 | 5 | 0..9 | 200 | 0 | 2400 EARNED | 200 EARNED |
| 4 | 7 | 0..20 | 200 | 0 | 2400 EARNED | 200 EARNED |
| 4 | 9 | 0..50 | 200 | 0 | 2400 EARNED | 200 EARNED |

1600 instances, none without an EFX allocation; 11 593 documents on found allocations and 1600 on broken ones, all
EARNED. This agrees with the theorems; it is a sample, not a proof of them.

## Step 1b — "EFX Need Not Exist", recounted (`efx_need_not_exist.py`)

Three agents, eight goods, the monotone valuations of the paper's equations (2) and (3).
- The five values the paper quotes come out equal (v_a(BCx) = 7, v_a(Ay) = 6, v_b(BCCx) = 4, v_b(BCx) = 4, u_a(xy) = 1).
- Both u and v are monotone on all 3 x 1024 single-good steps.
- Under the auxiliary profile u: 24 EFX allocations, in 6 shapes - `Ay | BCCx | AB` and its relabellings
  (the paper's Proposition 3.2).
- Under v: **0 EFX allocations of 6561** (the paper's Theorem 3.4); the judge on the comparison that breaks each
  of the 6561: all EARNED.

Boundary: the bundle rule ("the best pair inside the bundle, 7 with the exceptional triple") is our reading of the
paper's text, checked against the five quoted values and Proposition 3.2; the paper's appendix F (its own machine
verification) was not read. The valuations are computed by plain code; the judge's part is the comparison.

## Step 1c — the chores counterexample, recounted (`efx_chores_he_tao.py`)

He and Tao (arXiv 2606.08872v3, Theorem 1, Table 1): four agents, 13 chores in groups A (3), B (5), C (5); costs
20 / 1 / 7 for agents 1, 2 and 20 / 7 / 1 for agents 3, 4. ADDITIVE, so the judge does the sums itself.
Chores of a group cost every agent the same, so 62 720 count-allocations stand for all 4^13 = 67 108 864
allocations (the multiplicities add up to exactly that number).
- **0 EFX allocations**; the judge on the comparison that breaks each of the 62 720: all EARNED.
The paper proves non-existence by hand; this is an independent recount by exhaustion.

## What is not done

No search for a counterexample with four additive agents yet (step 2).
