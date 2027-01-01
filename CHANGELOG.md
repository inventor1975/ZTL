# Changelog — the judge's public surface

Changes to what a client of `ztljudge` receives. Announced here before anything is retired.

## 2027-01-01, night — W, somebody's will: a decision is told from a fact nobody has checked

- **New in a ZFL row: `whose`**, the name of whoever decides a statement that is still dirty because nobody has done it yet ("the supplier delivers on Friday").
  Until now the judge said "verify it", and there is nothing there to verify. `choice` stays what it was: a stipulation the reader makes once.
- **No verdict, disposition, grade or credit moves.** To call an unchecked fact a will silences the request to check it, and does not get the claim through
  (`lean/ZWill.lean`, `mark_moves_nothing`); the owner is named in every answer.
- **What comes back:** `judge.will`: `owners`; `deeds`, what each way of deciding would settle (up to 6 wills); `promise`, the rows for which it is enough to be
  answered the same every time, WHATEVER the answer (a theorem, `a_promise_settles`); `powerless`, when the verdict stands whatever is decided. The row is not
  in `what_to_check`.
- `E_WHOSE`: the cell on a row that is not `unverified`, on a quantity, or together with `choice` or `uncheckable`.
- In Python: `ztljudge.judge(claim, marking, will={name: owner})`. Without `will` the answer is what it was, to the letter.
- It says nothing of motives, of what anybody ought to do, or of whether a promise will be kept.

## 2027-01-01, evening — mended after an adversarial review (five readers, one afternoon)

- **PERMANENT and UNREDEEMABLE are said sentence by sentence, and only when no act at all can settle it.** The morning's repair (below) asked for
  a joint model of everything above, and so called permanent what one check settles: `a` in `a := b | u`, `b := a -> ~b`; `x := L | u` beside the liar
  `L := ~L`; the claim `L | u` itself. An act cleans a dirty input (a literal Z too) or stipulates a loop, or a part of it, by values its definitions agree
  with; every way the acts can end is tried. Compared with an oracle that says by definition what can be settled: 434,000 random systems, no difference.
- **What can change for a client:** rows of one component may have different kinds (the component says PARADOX "PERMANENT for ['b']; ['a'] can still
  be settled"); a settled row is GROUNDED, whatever loop it stands beside; `credit: UNREDEEMABLE` is no longer given to a claim some check settles; a
  sentence of a loop is not offered in `what_to_check`.
- **A loop too large to be searched in full** is reported "not examined"; before, its sentences could be called permanent without a look at its parts. The
  definition and the search have theorems (`lean/ZSettle.lean`, zero axioms), and so has the parity law for a ring of any length.
- **A claim with a constant** (`a & T`) raised instead of answering. It answers.
- **A read in the claim counts beside a read in a loop**: `a | ~b` with `b := a & b` was OPEN; it is UNEARNED, CLASSICALLY TRUE.
- **`observed: judge:F` of a bare input** said "a was F"; a judge's F means F or Z, and the answer now leaves both.
- **`still_to_check`** says what stays unknown (`left_unknown`) instead of "done" when an input can no longer be checked; `never_asked` are only
  those that are computed. CHANGED BETWEEN READS also gives the values of the inputs read once.
- **A `check_cost`** has at most 40 characters and a power of ten up to 30: a monstrous one held the judge for half a minute.
- **The axiom audit reads Lean's environment**, not only the text, and plants eight cases on itself before every run. No theorem was affected.

## 2027-01-01 — the passport office: a loop under open rows is examined, not presumed sound

- **What was wrong.** A loop that reads an open row was always DOWNSTREAM, "the component itself is fine, refusal conditional".
  `L := ~(L & (u | ~u))` is a liar whatever u is; the report called it conditional and said "check ['u']". Found by reading
  the docket backwards.
- **Now** the office walks every way the open rows above can turn out. None leaves the loop a model: **PARADOX**, permanent, and
  nobody is sent to check anything for it. Some do: DOWNSTREAM as before, and the text names the values that would make
  it a paradox (`g := g -> s` over an open s: "a PARADOX where s=F"). Too many ways: "was not examined", said.
- `judge.stipulation`: an answer may carry `breaks`, the rows that the stipulation makes a paradox.
- **What can change for a client:** the kind of such a row, DOWNSTREAM -> PARADOX, and with it `credit` -> UNREDEEMABLE; the words of
  `why` and of the passport's detail. No verdict and no disposition moves.

## 2027-01-01 — looking back: `observed` and `inputs_from_result` (ZFL)

- **A new optional field of the document, `observed`**: the claim's result is already known from outside. `world:T` / `world:F` is
  a fact seen in the world, `judge:T` / `judge:F` a verdict of ZTL over marks one does not see. Without a source it is refused
  (`E_OBSERVED`).
- **A new section of the report, `inputs_from_result`**, only when the field is filled: the values each dirty input could have had,
  pairs of values that exclude each other, and an outcome (RECOVERED, PARTLY RECOVERED, NARROWED, NO TRACE, CHANGED BETWEEN READS,
  IMPOSSIBLE). The module is `zdetective.py` (for some hours `zretro.py`: a signpost is left at that name, docket v1.2.3 cites it); its theorems are in `lean/ZDetective.lean`, and
  `zjudge2lean.py --observed world:T` hands over a Lean proof of a single answer.
- **`inputs_from_result.still_to_check`** (for a fact seen): the cheapest order of checks after which every dirty input is known, what
  need not be checked because it can be computed, and the price without the result (`zdetective_plan.py`, `lean/ZPlanKnown.lean`).
- **Nothing else moves**: no verdict, no status, no other section. A value found this way is not a check.
- In the repository; the public API and the studio are updated separately.

## 2026-12-31 — the two classical dispositions are renamed

| until now | from now on |
|---|---|
| `EARNED IF STABLE` | `UNEARNED, CLASSICALLY TRUE` |
| `REFUTED IF STABLE` | `UNEARNED, CLASSICALLY FALSE` |

- **Why.** The old name begins with EARNED, and it was read as earned, by people and by models. It never meant that: the claim
  is true (false) in classical logic, where a dirty atom has one value at all its occurrences; in ZTL it is settled neither
  way. The refusal now stands first (the curator, 2026-12-31).
- **Nothing else moves**: not the definition, not a verdict, not a grade, not the field `if_stable`.
- **BREAKING for a client that compares the string.** The new name CONTAINS the word EARNED and a comma. Compare by equality,
  never by a part of the string. In this repository `ztljudge.side(d)` gives the direction and `ztljudge.classical_only(d)`
  recognises the two; both know the old names, so old records can still be read.
- **Stored receipts keep their words and stay valid** (corrected 2027-01-01, found by Logic1): `ztljudgenode.audit` and
  `warrant_receipt.verify_descent` compare by `ztljudge.present_name(d)`. Between 2026-12-31 and this fix an honest attestation
  signed with an old name came back FAULT. The `verdict_hash` of a claim with one of these two verdicts covers the name, so
  it differs from the hash computed before the rename; the other verdicts' hashes do not move.
- Unchanged on purpose: frozen predictions, records of past runs, published versions of papers. They keep the names of their day.

## 2026-12-22 — Z is called dirty everywhere: "unverified" and "unchecked" leave the prose

The canon of 2026-10-25: Z is a dirty parameter, not ours, its owner may change it between two reads, so each occurrence is
read on its own; a check cleans it. The older gloss, "not verified", suggests one hidden value, which is the classical reading
(IF STABLE), and it had come back into new texts. Comments, printed lines and reports now say "dirty". Unchanged: names in the
code, the ZFL status `unverified` (with `dirty` accepted), API fields, frozen predictions, records of past runs, publications.
No verdict changes. `dilemmas/voting.py` V1++ measures the difference on the court: "the majority is right each time" is refuted
only if all three words keep one value in the vote and in the law; read anew, it is OPEN; cleaned, REFUTED in all 8 ways.

## 2026-12-22 — IF STABLE says "classical" first (wording only)

- `why` of `EARNED IF STABLE` / `REFUTED IF STABLE` now opens with "true in CLASSICAL logic, NOT earned in ZTL while [...] is
  dirty" (false / refuted). The dispositions, their definition and `if_stable` do not move. A client that parses
  the text of `why` should read `disposition` instead. In the repository; the public API is updated separately.

## 2026-12-22 — "chosen, not checked": OPEN for want of a choice (ZFL)

- A row may carry `choice: true` (only on an `unverified` statement): it is a choice to make (which rules, which universe,
  which meaning of a word), not a fact to check. The disposition does not move. The report no longer sends the reader to
  verify such a row; `judge.choice` names it and gives the disposition under each choice, the other rows as marked.
- `E_CHOICE`: the flag on a row that is not `unverified`, or together with `uncheckable`.
- Documents without the flag are judged as before. In the repository; the public API is updated separately.

## 2026-12-17 — comparisons that share quantities are read together (numeric floor)

- `(dA < dB) & (dB < dC) & (dC < dA)` over verified boxes was `OPEN` with "it could still turn either way", though no
  value makes it true: every comparison was read as an atom of its own. Now open linear comparisons that share a
  quantity are read together (`znumjoint.py`): a way they cannot fall for any value in the box is struck out only by a
  Farkas certificate the checker accepts (exact fractions; a strict sign: `0 < 0`, proved in `lean/ZLPStrict.lean`,
  zero axioms, Agda twin `ZTL/ZLPStrict.agda`); where the core gives one forced disposition on every way left, that is
  the claim's. The Penrose triangle and `(dA < dB) & (dB < dA)` are `REFUTED`; `dA < dB` alone is `OPEN` as before.
  The report's `numeric.joint` carries the ways struck out and their multipliers; a contradictory box is said in
  `numeric.joint_note`. A verdict that rides the box's bounds, or a quantity pinned to a point, rides their provenance
  (`ON CREDIT` + `document` where they are unearned).
- Said aloud, a consequence accepted (Logik1's decision on the curator's word, 2026-12-17): the joint reading rests on
  "a quantity HAS one value in its box". So the excluded middle by the VALUE of a quantity holds on the numeric floor:
  `(dA < dB) | (dB <= dA)` is `EARNED` even on credit quantities, since no bound is used to strike its impossible ways
  (precedent: `(x<x)|(x<=x)` was already `EARNED`). On the level of atoms nothing changes: the disposition of `A | ~A`
  with a dirty atom `A` stays `OPEN`.
- Not read together (as before): typed lattices (`int`, `decimalK`, `fracM`), `sample`, `convention`, products of two
  open quantities; at most 6 comparisons and 4000 elimination rows.

## 2026-11-22 … 2026-11-30 — the pure branch (preprint v2.1.7)

- The output field `lazy` is renamed `forced` (`N` for "not forced"): `EARNED` / `REFUTED` are the forced T / F — every
  reading of every occurrence — computed in one pass by rules proved from the readings (`lean/ZRead.lean`,
  `lean/ZForced.lean`). The dispositions are unchanged on 48,384 cells. No Kleene table is postulated any longer.
- Grounding reads classics first (the passport): a sentence is grounded when its definition is classically true (false)
  under every value of every open atom. Changes, all corrections: the strong liar, revenge and the Henkin-style sentence
  are grounded by their form; Curry with ⊥ := s∧¬s is a paradox.
- A formula with many repeated atoms is no longer refused by form (`E_TOOBIG` now only past the hard limits): past the
  cap of the exact pass, the judge's own conflict-driven searcher (`zcdcl`) looks for a completion each way and for a
  refutation, an LRAT certificate checked by the twin of `ZLrat.check` (proved sound). What it does not settle within
  its limit is reported as `UNSEARCHED`, with the verdict still given.

## 2026-10-29 (evening) — `IF STABLE` decided by completions

- `EARNED` and `REFUTED` are now exactly strong Kleene T and F (the lazy register), nothing else.
- `EARNED IF STABLE` (`REFUTED IF STABLE`): not settled read by read, but T (F) in every completion of the dirty
  atoms, i.e. once every dirty atom is verified (a cleaning), to either value. The afternoon definition used the grade's
  refinements, which keep Z among their values, so the label followed ZTL's own verdicts on dirty atoms: `p -> p`
  was `OPEN` while `~(p & ~p)` was `EARNED IF STABLE`, though both are true in every completion. Found by two cloud
  reviews of preprint 2.1.6 and the journal draft.
- `ON CREDIT` / `OPEN`: T now / not T now, and the completions disagree.
- MEASURED on the regression pool (14,530 cells with a dirty atom): `EARNED IF STABLE` 950 → 2,440, `REFUTED IF
  STABLE` 1,014 → 1,470, `ON CREDIT` 2,788 → 2,296, `OPEN` 6,054 → 4,600; `EARNED` 2,450 and `REFUTED` 1,274 unchanged.
  Checked against brute force on every cell: 0 disagreements.
- **Effect on clients.** Some claims move from `OPEN` or `ON CREDIT` to an `IF STABLE` disposition (e.g. `p -> p`,
  `p | ~p`, `~(p -> p)`). A client that accepts only `EARNED` is unaffected.
- Cost: only the REPEATED dirty atoms are enumerated (2^r strong Kleene passes); with them fixed every other dirty
  atom occurs once, where strong Kleene is exact. Past 16 repeated atoms the search is skipped and said so.
- Lean (`lean/ZSpeaks.lean`, empty axiom list): the six dispositions defined this way, each a ZTL formula over the
  atoms (`judge_speaks_ztl`), covering every case (`dispositions_partition`); the judge's grant is exactly "T in
  every completion" (`grant_iff_enum`), right wherever a classical substitution is right
  (`grant_right_where_substitution_right`).

## 2026-10-29 — two new dispositions: `EARNED IF STABLE`, `REFUTED IF STABLE`

- `judge()` now returns seven dispositions instead of five. What used to be `EARNED` splits:
  - `EARNED` — T, survives every verification, AND T under every read of every occurrence (the lazy, Kleene register agrees);
  - `EARNED IF STABLE` — T and survives every verification, but only if each atom in the new field `if_stable` reads the
    same at every occurrence. Read each occurrence on its own and the claim is not established.
  
  `REFUTED` splits the same way. `if_stable` lists the dirty atoms that occur more than once; it is empty on every claim
  where each dirty atom occurs once.
- **Why.** The judge's "survives every verification" refines each dirty atom to one value, so it presumes that every
  occurrence of an atom reads the same. ZTL's own premise is that two reads may differ (time of check vs time of use).
  Running every stand under `dilemmas/` found 19 claims where the two disagree, all argument forms (Cogito, Hume's
  guillotine, Plato's third man, Bell, Agrippa's critics): valid only if the atom means the same in premise and
  conclusion. The presumption is now named instead of silent.
- **Effect on clients.** A client that accepts only `EARNED` now refuses the `IF STABLE` cases — the safe direction. A
  client that buckets dispositions must add the two new keys (`ztljudge.DISPOSITIONS` lists all seven).
  `next_check` treats `IF STABLE` as not settled and orders verification of `if_stable`.
- The Lean predicate `Earned` (`lean/ZDirty.lean`) and the dominance theorems of preprint 2.1.5 are about the
  refinement notion, i.e. `EARNED` and `EARNED IF STABLE` together; they are unchanged.

## Announced, not yet done

- The field `unverified` will be retired in favour of `dirty` (same content, both returned now).
