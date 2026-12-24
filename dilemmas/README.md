# dilemmas — classic hard questions through the core

The genre: take a question that tradition settles by **postulate** or a folk
certainty that grants itself a verdict, find its logical skeleton, mark the
dirty atom `Z`, and **run it — don't argue it**. Then read the
**warranty, not the verdict**:

- `hereditary` — earned; holds under every grounding;
- `until-verification` — held **on credit**; collapses at a grounding —
  and that collapse *is* the refutation;
- a **constant** (same output on every reading of the evidence) — a frame,
  not a fact: the test never reads the evidence.

Each file is a deterministic stand: the formalization is stated in words
first (the honest step — a bad skeleton refutes only a straw man), then the
cells are measured. The essay or aphorism, if one comes, is delivery; the
run underneath is the proof.

A dilemma that reaches a resolution moves to `solved/<name>/` — the stand
plus `RESOLUTION.md`, the record of what was actually settled (findings,
each on a run; the closing statement; the aphorism if one was earned).

| dilemma | where | state |
|---|---|---|
| divine foreknowledge vs free will (Maimonides, Hilchot Teshuva 5:5) | `solved/foreknowledge/` | resolved 2026-07-16 |
| the sufferer's guilt / victim-blaming (the Book of Job) | `solved/job/` | resolved 2026-07-16 |
| "everyone will be repaid by their deserts" (karma / retribution) | `solved/retribution/` | resolved 2026-07-16 |
| collective guilt — "they are all like that" (Abraham at Sodom) | `solved/collective/` | resolved 2026-07-16 |
| conformity — follow them / walk with them / walk your own | `solved/conformity/` | resolved 2026-07-16 |
| "no smoke without fire" — the rumour as verdict | `smoke.py` | open |
| "everyone has his own truth" (Judges 21:25) | `solved/truths/` | resolved 2026-07-16 |
| "money rules the world" — signs, bits, power, the three bars | `solved/money/` | resolved 2026-07-16 |
| binary chaos — the self-test: memory, territory, the ordering gradient | `chaos.py` | open |
| the paradox of the court (Protagoras v. Euathlus) | `court.py` | open |
| the scapegoat — peace on credit (René Girard) | `girard.py` | measured 2026-11-05 |
| Bertrand's chord — one question, three right answers | `bertrand.py` | measured 2026-11-05 |
| Perron — 'the largest natural number is 1' (a description with no subject) | `perron.py` | measured 2026-11-05 |
| Sleeping Beauty — two ledgers, the unit unnamed | `sleeping_beauty.py` | measured 2026-11-05 |
| 0^0 — a value (convention) and a limit (no subject) | `zero_power_zero.py` | measured 2026-11-05 |
| Grandi's series and Riemann's rearrangement — 'the sum' names a method | `series.py` | measured 2026-11-05 |
| two envelopes and St. Petersburg — an expectation with no value | `expectations.py` | measured 2026-11-05 |
| Galileo's squares, Hilbert's hotel — three relations called 'fewer' | `galileo.py` | measured 2026-11-05 |
| 0.999... = 1 — the value named against the process of writing it | `point_nine.py` | measured 2026-11-05 |
| Monty Hall — the host's protocol, unnamed | `monty_hall.py` | measured 2026-11-05 |
| Simpson's paradox — a causal premise the table does not contain | `simpson.py` | measured 2026-11-05 |
| Zeno's Achilles, Gabriel's horn — the stages against the motion; a coat with no room | `zeno.py` | measured 2026-11-05 |
| Banach–Tarski — the decomposition earned on the stipulated choice; the pieces' volumes have no subject (E) | `banach_tarski.py` | measured 2026-11-06 |
| Skolem — 'countable' names no universe of functions: inside the model REFUTED, outside EARNED on Con(ZFC) | `skolem.py` | measured 2026-11-06 |
| Burali-Forti — the set of all ordinals is missing from every universe V_k; the naive definition a PARADOX loop | `burali_forti.py` | measured 2026-11-06 |
| Diophantine equations — a root is shown (Pell 61, smallest x = 1 766 319 049), an absence is proved (x² = 3y + 2); a theory's consistency polynomial is OPEN on its own ground | `diophantine.py` | measured 2026-11-06 |
| the quantum stones made runnable (emulator qemu.py) | `quantum.py` | demos |
| voting paradoxes — the doctrinal paradox and Condorcet's cycle as one shape | `voting.py`, `lean/ZQuota.lean` | measured 2026-12-22; prediction frozen first, 1 miss (V1d) |
| Wason's four cards — which cards each reading of the rule asks for; no truth-functional reading asks for an odd number | `wason.py`, `lean/ZCards.lean` | measured 2026-12-22; prediction frozen first, 0 misses |
| a way out of a box — must it have a principle that can be presented? every reading; it turns on the excluded middle | `way_out.py` | measured 2026-12-22; prediction frozen first, 0 misses |
| an infinity in between — the continuum hypothesis by how the part is given (facts: VR) | `between.py`, `finite_plan.py` | measured 2026-12-22; predictions frozen first, 0 misses |
| "unsolved, hence false or without a subject" — refuted; what is a theorem is the ceiling for the laying | `ceiling.py`, `lean/ZStableCeiling.lean` | measured 2026-12-22; prediction frozen first, 0 misses |
| chance — is randomness only an infinite possibility? how many answers of the Bell games were not written beforehand | `chance.py`, `lean/ZUnwritten.lean` | measured 2026-12-22; prediction frozen first, 2 misses (H3b, J2) |
| Kavka's toxin — intend tonight, drink tomorrow: no liar in it; under the resolute ground a truth-teller that only a stipulation settles | `toxin.py` | measured 2026-12-24; prediction frozen first, 1 miss (P4) |
| backward induction — the centipede and the traveler's dilemma: who paid for each step; no liar, one word 'rational' with two grounds (per node / per player) | `induction.py` | measured 2026-12-24; prediction frozen first, 2 half-misses (L4, N1) |
| two generals and the e-mail game (Rubinstein) — every level of 'he knows that I know' is paid by one more delivery; no liar: a regress of receipts plus a truth-teller; the jump at 'no loss' is a zero divisor | `generals.py` | measured 2026-12-24; prediction frozen first, 9 of 9 hold; one laying of mine refused and redone |

*AI participation: designed and written in a dialogue between the curator
(Vitaly Reznik) and Claude (Anthropic); all fork decisions are the curator's.*
