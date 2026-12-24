# Gene networks through the ZTL judge — results (2026-12-24)

Target: the yeast cell-cycle network, Li et al., PNAS 101 (2004) 4781, arXiv:q-bio/0310010. 11 nodes, 2048 states.
**The arrows are given in the paper only as a picture (Fig. 1B); the list in `yeast_li2004.json` was read from the picture and
from memory.** What supports it: it reproduces Tables 1 and 2, and removing ANY one of its 34 elements changes at least one of
the two tables (`yeast_arrows_pinned_by_tables.py`). Not checked: whether an extra arrow could be added without changing them.

## Step 1 — what is known for certain (`yeast_cycle.py`), MEASURED
- The network as ONE document of names defined through each other: the passport says UNDERDETERMINED, **7 classical models**
  (the paper: 7 fixed points), Cln3 GROUNDED false. 0.26 s.
- 2048 documents, one per state: the judge EARNS the next state that plain arithmetic of eq. 1 gives in 2048 of 2048. 56 s.
- Other side of the bracket: 143 one-bit-wrong next states, the judge accepts 0.
- From the confirmed transitions: fixed points with basins 1764, 151, 109, 9, 7, 7, 1 = Table 1; no state ends in a cycle;
  the 13-step pathway = Table 2.

## Step 2 — one element in doubt at a time (`yeast_doubted_arrows.py`), prediction frozen first
- Fixed points: 235 of 238 questions EARNED. Lost: the fixed point with basin 151 under doubt of SBF -> Cln1,2; those with
  basins 109 and 7 (MBF and Sic1 on) under doubt of Sic1 -| Clb5,6. **Prediction A: exact.**
- The G1 fixed point (basin 1764) stays a fixed point under doubt of every one of the 34 elements.
- Pathway: 29 of 34 elements break at least one of the 12 steps. **Prediction B (18 to 26): wrong, too low.**
  The five that break nothing: Clb1,2 -> Cdc20, Clb5,6 -| Sic1, Clb5,6 -| Cdh1, Cdh1 -| Clb1,2, Clb1,2 -| Sic1.
- The judge against plain arithmetic of both readings: 0 disagreements in 646 questions. 22 s.

## Removal of one element (plain arithmetic, beside the judge)
G1 is never lost as a fixed point; its basin goes from 1 (no self-degradation of Swi5) to 1836; no removal creates a cycle.

## What this is, and is not
A check that the judge reads a published logical model as its authors did. With every input known the judge is classical logic,
so step 1 tests our reading, not ZTL. Step 2 is the paper's robustness question asked arrow by arrow with a yes/no answer
instead of a distribution; three-valued analysis of Boolean networks exists in print (not searched today) - no novelty claimed.
