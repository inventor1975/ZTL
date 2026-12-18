# Known limits — what this instrument cannot do, and what is not finished

Two different lists, kept apart on purpose. A **ceiling** is something the
instrument cannot do by its nature; naming it is not an apology and it will not
be closed by more work. A **gap** is unfinished work with a known shape. A
classification that does not know its own borders is one more total theory, and
the same applies to a judge.

Revision 2026-08-13. Add to this file rather than to a commit message when
something is found and not fixed the same day.

---

## Ceilings — permanent, by the nature of the thing

**Independence between documents cannot be verified.** Writing
`earned:inv-17|inv-18` asserts that two grounds are independent, so that losing
one leaves the claim standing. Two photocopies of one invoice buy the same
immunity and nothing here detects it (`dilemmas/agrippa_book.py` §7). Where both
grounds are CLAIMS the graph does check it and a shared ancestor refutes the
declaration by name — that half is closed. Between external documents it is not.

SETTLED 2026-08-13, by the curator, after the three ways out were examined and
each found to be the wrong shape. Recorded so that nobody reopens it by
accident, this file's author included.

*The statistical way out — watch whether the two grounds always move together
and report a percentage.* Declined. Co-movement is evidence, its absence proves
nothing, and the number needs a threshold somebody stipulates. This corpus
already refused that trade in `dilemmas/lottery.py`: a probability is not a
witness. A percentage here would be an estimate wearing the clothes of a
measurement.

*The interventional way out — name the single act that would settle it.* Real,
and strictly better than a percentage: void the first invoice at its issuer and
see whether the second survives. If it falls, they were one paper — settled, not
estimated, which is the corpus's own habit of naming a cure rather than
guessing. But it decides in ONE direction only (surviving proves they are not
identical, not that they share no origin), it costs an act in the world that the
machine cannot perform, and for a historical document there is no issuer left to
ask. Available to anyone who wants it; not built, because it does not close the
ceiling either.

*The full-descent way out — keep going down, measurement behind measurement, to
the foundation.* Impossible for empirical grounds, and not from poverty. A paper
rests on an act in the world, and an act in the world reaches us only as another
paper; the descent yields documents forever. The full descent exists exactly
where the bottom is FORCED rather than chosen — a ground with no inputs — which
is mathematics, and in this corpus's neighbourhood it is VR's machine-confirmed
`[]`. An empirical chain ends where somebody decides to stop, always.

So the bracket IS the answer here, not a placeholder for a better one. What a
ledger can do is make the stop named, priced, and impossible to quote without
its width — which is done. What it cannot do is turn a decision to stop into a
foundation, and pretending otherwise would be the same offence this corpus
exists to catch.

**Nullarity cannot be verified — for OPAQUE grounds only.** Narrowed
2026-08-13 on the curator's question, "can the descent not catch it?" It can.
Where the book can descend into a ground, nullarity is COMPUTED: a claim with no
quantities demanded nothing, so there is nothing anyone could withdraw, and
claims resting on it inherit the perpetuity as a checked property (`zbook` §13).
`earned:performed/x` remains a declaration, and remains unverifiable, only for
grounds the book cannot see into — an act performed outside it. The rule is
exact: transparent grounds are checked, opaque grounds are declared. It is also
why VR's machine-confirmed `[]` is stronger than any label here could be, since
the elaborator walks the whole construction and reports what it leans on.

**The identity of external grounds is not checked either — and this one is
SILENT.** Found 2026-08-13 while asking whether the independence ceiling really
costs anything. It has a mirror twin, and the twin is worse. One paper under two
names inside a single claim (`inv-17|inv-17-copy`) at least OPENS a bracket, so
the reader can see that something is being taken on trust. One paper under two
names across DIFFERENT claims — `inv-17` here, `invoice-17` there — opens
nothing: the book reports [2, 2] where the true cost is 4, and prints width
zero, which reads as "nothing taken on trust" at exactly the moment it is wrong.
The loud hole shows itself; the quiet one does not.

Unverifiable for the same reason as independence — the grounds are opaque names
— so the available move is the same one: disclosure rather than detection, and
it is now WIRED rather than described. `naming_assumption(book)` states the
assumption in words and prints the names beside it, and every report that shows
brackets shows it too (`zbook` §12, `inventory/corpus_book.py` §4). Recording a
silent failure in a file nobody opens, while the machine goes on printing a
reassuring width of zero, would have been the documentation-shaped version of
the same offence.

The quiet case also has its NUMBER now, which the disclosure alone did not give
it. `if_same_paper(book)` reports, per pair of external names, what a
coincidence would cost: the union of the two fallouts, which needs no answer to
the question — `if inv-17 and invoice-17 are one paper: 2 + 2 -> 4`. The
machine still cannot say whether they are one; it can price the possibility, and
a reader who knows the papers reads off the line that applies.

**Citations are honoured, never discovered.** The book computes what falls when
a ground goes, but only along links a human wrote down. A dependence nobody
recorded is invisible, and the error it causes runs in a direction set by the
KIND of missing link: an unrecorded shared origin makes a measured blast radius
too SMALL, an unrecorded alternative ground makes it too LARGE
(`db/probe_blindspot.py`, second table). Neither may be assumed, because
nothing here can tell which kind is missing. Stated in
`inventory/corpus_book.py` as that file's own ceiling.

*This paragraph said "UNDERSTATED and never overstated" until 2026-08-17. That
is the claim refuted as prediction 12 in the containment note, and it stood
here — in the corpus's own limits document — for a day after the refutation,
because the correction was applied only where it had been found.*

**No premise selection.** Nothing finds the relevant stored claims for a new
question. That is a crowded field with strong tools (Sledgehammer and its kin)
and this corpus would lose there; declined rather than postponed
(`zbook.py`, last section).

**Numbers, not prose.** Every claim can be re-measured and match while the
sentence interpreting it in a paper is false. `inventory/paper_claims.py` and
`docket_claims.py` compare tables to code and read nothing around them. This is
exactly where Frege's mistake lived and nothing in this corpus closes it.

**One warranty is not one number.** `epochs_matter` (lean/EpochBoundary.lean,
empty axiom list) proves that invariance under learning and invariance under
world-change are different properties, so "how well is this earned" cannot
collapse to a single grade. Three axes are read through one frame instead
(`zbook`, section 11) — the frame is the fix; the merger is impossible.

### The reporting discipline

`cost(book, ground)` is the only way to ask what a ground costs, and it cannot
answer with a single number: it returns both ends and the width. `fallout`
remains as the raw event list of ONE reading, with a docstring saying in
so many words that its length is not the cost. This closes the possibility of
quoting the optimistic figure without the thing that makes it trustworthy — it
does not close the ceiling above, and is not meant to.

### How the ceilings are handled rather than hidden

The two unverifiable declarations above are not left to rot inside a verdict.
Every ground carries a **trust bracket** (`zbook.trust_interval`): the low end
reads the book believing every declaration, the high end assumes each one
false, and the true cost lies between. The WIDTH of the bracket is exactly the
price of the author's unverifiable word, and a book that took nothing on trust
has zero-width brackets throughout — which `inventory/corpus_book.py` now
checks of this corpus rather than promising.

This is the corpus's own habit turned on itself. The numeric floor never drops
an unknown and never guesses it; it returns an interval and a theorem that the
answer is inside. A ledger built on declarations owes the same. The point is
worth stating precisely: the judge's guarantee was always conditional AND total
— given this marking, this verdict, nothing claimed outside its jurisdiction —
and the book was the first component here whose output could be wrong in a way
its input did not show. With the bracket it no longer reports a number it might
miss; it reports a range it cannot.

---

## The nets, and what each one covers

Three characterization sweeps, and it is worth knowing which instrument each
one watches, because the first was built over the wrong one.
`conformance/judge_table.py` sweeps the numeric judge over two quantities
(184,320 cases) and `judge_table_three.py` over three (139,968, a coarser
per-quantity vocabulary — the full one cubed is seven million). `book_table.py`
sweeps the ledger: every ground kind in every position, three claims deep, 1,536
books. The book got its net last and needed it first — every surprise of the day
that prompted this machinery was in the ledger, not in the judge.

Three more followed and the list is now complete: `passport_table.py` (1,728
three-sentence systems — the instrument behind the published docket, so a
change here is a correction to an issued paper), `ztl_table.py` (the
propositional judge, 132 depth-2 formulas over every marking) and
`solver_table.py` (480 shapes of unknown, plus the provenance invariant).
Every instrument in the corpus now has a net: judge, book, passport,
propositional judge, solver.

None of them VERIFIES. They record what the instruments do, including whatever
they do wrongly; agreeing tomorrow proves that nothing moved unnoticed. What
they DID do on their first runs is find one real bug (a crash and a latent
mis-attribution in `znumsolve`) and refute three claims their own author had
printed — which is the argument for sweeps over asserts in one line.

---

## Gaps — unfinished, with a known shape

**Three built cases are placed in drafts, not yet published.** `dilemmas/lifeline.py`
and `ought_can.py` are written into the Paradox Docket's v1.3 working draft (§4.8 and
§5.1), `closure.py` into the Gettier Case File's v1.2 working draft (§6), 2026-12-18.
They reach a reader only when the curator publishes those versions; until then they
are drafts, not claims of a published paper.

**The docket borrows a term it did not earn.** §5 of the paradox docket calls
Moore and the surprise exam instances of "the epoch boundary of §§21-23".
Measured 2026-08-13 (`dilemmas/epoch_line.py`): Moore is a constraint inside a
single marking and the surprise exam is monotone time; only Berry needs an
expire. v1.1 is published (DOI 10.5281/zenodo.21916017), so this is a v1.2 line.
The Berry sentences are correct as they stand.

**The docket describes a studio flow that no longer exists.** §7 tells the
reader to "press Validate — the studio shows a human back-reading of the formal
record — then Run on the core". Studio v2 became the studio on 2026-08-13 and
has neither a Validate button nor a back-reading; a table is filled and run.
The curator's call, and the right one: an interface description ages, and no
MEASURED claim is touched — the paper's collection of cases moved across entire
and `tool/test_zfl2.py` asserts that all 26 are present. A v1.2 line, not a
correction. v1 stays reachable at `/v1` because it costs nothing, not because
the sentence needs propping up.

**The docket's glossary overstates one ceiling.** It says the machine "records
and cannot verify" both declarations. Since the shared-ancestor check went in,
that is true only between documents. Also a v1.2 line.

**The §5 through-line has no successor.** The five non-loop cases were expected
to share a mechanism; the epoch half of that was tested and refused. Whether
the lottery and the sorites share the OTHER proposed mechanism — credit is not
a witness — has not been tested, and should not be written up before it is.

---

## Closed, so that the list stays honest

Things that appeared on a list like this and are now done, kept for one
revision so a reader can see the difference between a ceiling and a gap:

- declarations hidden inside a bare EARNED — closed 2026-08-13, the verdict
  carries the assurance frame and inherits it along citations;
- independence undetectable *between claims* — closed the same day, the shared
  ancestor is computed and named;
- retraction unrelated to E25's expiry — closed the same day: the correspondence
  is named and the declared scope added;
- the five philosophical case stands outside the regression suite — wired the
  same day, after three months of holding by luck.

**A named premise: IEEE arithmetic in `zenergy`'s floating path (2026-11-01, the curator's decision).** Above 600
unknowns `zenergy.certify_output_fp` proves `lambda_min(K0) > 0` by a floating Cholesky (`pd_ieee`): it TRUSTS IEEE 754
binary64 with rounding to nearest and LAPACK's banded Cholesky, and uses Higham's backward-error theorem (Accuracy and
Stability of Numerical Algorithms, 2nd ed., Thm 10.3); what follows from that theorem — the lower bound on
`lambda_min`, Weyl's step for the rounding of the entries — is proved in `lean/ZRound.lean` (`pd_lower`, zero axioms,
2026-11-01), so the citation is exactly Higham 10.3 and the machine (the corpus's Lean has no floating-point semantics).
Higham 10.3 itself, entry by entry, is now proved from the rounding model in `lean/ZHigham.lean` (`gamma_prod`,
`telescope`, `cholesky_entry`; zero axioms), and for ANY summation order (`tree_err`, `cholesky_entry_tree`: an
entry's sum is any binary tree of rounded additions — blocked BLAS, FMA and vector lanes included; the kernel uses
that theorem's coefficient). What remains a premise is only the machine: every operation obeys the rounding model
(IEEE 754 binary64, |delta| <= 2^-53, in both its forms). Every other step of that path is exact: the residuals, the rounding of the
entries (`||E||_F`), the bounds. The exact alternative stays in the module (`pd="exact"`: an interval LDL^T in integer
fixed point, no premise beyond integer arithmetic) and the self-test checks that the two agree.
