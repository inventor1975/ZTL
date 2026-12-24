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

## Step 3 — an open library of models (`bnet.py`, `bbm_census.py`, `bbm_passport.py`), MEASURED 2026-12-24
Biodivine Boolean Models, github.com/sybila/biodivine-boolean-models, commit 314b2fed, 285 models (284 read by `bnet.py`).
Reach of the passport as it stands: it enumerates a component's models one by one, so cyclic components up to 12 nodes and up to 6
inputs were run: 78 models, 2 refused (a rule longer than 2000 characters).
- 76 models, 901 input settings: the passport against a plain count of fixed points made by this folder's own reader -
  **0 disagreements** (grounded values, model counts of the first undetermined components, PARADOX = no fixed point).
- 76 settings in 18 models have no fixed point at all; the passport says PARADOX in 76 of 76.
- One model has no fixed point under any input setting: id-069, iron acquisition and stress response.
- Wider reach (components up to 16 nodes, up to 8 inputs; 520 s): 95 models, 2426 input settings,
  **0 disagreements**; 83 settings in 23 models have no fixed point, PARADOX in every one; the same 2 models refused.

## What the authors say (read 2026-12-24)
| model | the judge | the paper | read how |
|---|---|---|---|
| id-069 iron acquisition, Brandon et al., BMC Syst Biol 9 (2015) 19 | PARADOX under all 4 input settings | no steady state under any of the four external conditions; all 1,048,576 states go to a limit cycle | full text through Europe PMC (PMC4418068), by a reader agent; rules of Table 2 equal the library file |
| id-095 fission yeast, Davidich and Bornholdt, PLoS ONE 3 (2008) e1672 | Start off: 12 classical models; Start on: PARADOX | 13 stationary states = fixed points and one limit cycle (so 12 fixed points) | methods and tables through Europe PMC; the attractor table itself only as a summary - the 12 is inferred from the sentence |
| id-023 mammalian cell cycle, Faure et al., Bioinformatics 22 (2006) e124 | CycD off: exactly one model (INTRINSIC); CycD on: PARADOX, period 7 | not read: the paper is behind a paywall | - |
| the yeast network of Li et al. 2004 (steps 1, 2) | 7 classical models | 7 fixed points | the arXiv PDF, read as page images |

No error of the authors or of the library was found. Three papers read, three agree.

## Assessment (the operator's, not a measurement)
With every input known the judge is classical logic, and everything computed here - fixed points, absence of fixed points - is
routine for the field's own tools, which handle networks of hundreds of nodes; the passport stops near 16. What is the judge's own
(a dirty value that may change between reads, the stipulation theorem) answers no question we could name that the field is stuck
on. The one thing worth keeping is the bridge: the passport built for the Liar counts cell fates, and its PARADOX is a clock.
