# ZTL — Zero-Trust Logic — v2.1.8

**V. Reznik. Preprint, v2.1.8, 2026-12-31. Version DOI:
[10.5281/zenodo.25849371](https://doi.org/10.5281/zenodo.25849371)
(v2.1.7: [10.5281/zenodo.24729956](https://doi.org/10.5281/zenodo.24729956))
(this file is the source; the PDF is built by `publications/ztl/mkpreprint.py`).
Concept DOI:
[10.5281/zenodo.21318981](https://doi.org/10.5281/zenodo.21318981)**

**WORKING DRAFT of the next version, not issued** (from v2.1.8, whose DOI stands above until this one has its own). Changed so far, and to be extended as more gathers: §9 on the quarantine passport
(a refusal is permanent sentence by sentence), two new paragraphs there on known results, and some twenty corrections an adversarial reader of the whole text made on 2027-01-01; at the end of §19, a dirty name that is somebody's decision (W). Counts in the text are those of v2.1.8 and are to be
measured again before it is issued.

The tag MEASURED means "verified by machine enumeration" (code in this
repository), as opposed to "argued"; references to Lean mean proofs
checked by the Lean 4 kernel with an **empty axiom list**.

---

## Abstract

ZTL (Zero-Trust Logic) is a three-valued logic whose every connective is
two-valued, generated in its entirety by a single principle: **truth is never
granted on credit** — a connective returns T only if T is forced under
every classical reading of the dirty. It has three values: T, F and
Z, the **mark** of a dirty atom — a parameter that is not ours: its owner
may change it between two reads, so each occurrence is read on its own,
and verification is what cleans it. Z is the value of atoms only: it is
barred from the value of any compound — the greediness theorem
(`evalF_classical`, empty axiom list): every compound assertion is already
T or F, the third value never appears above the atoms. This is more than
Suszko's logical two-valuedness, which every structural logic has for
free; it is the stronger, truth-functional fact that above the atoms the
algebraic value already *is* the logical value, so the reduction has
nothing left to do on compound arguments: its non-truth-functionality is
confined to connectives applied directly to atoms. The one
asymmetric cell, ¬Z = F, gives the values an order of birth, proved over
the whole language: under pure doubt, F is born first and T only through
an F (`ZOrigin.lean`, empty axiom list). Its identity among the three-valued matrices is precise and
machine-checked: a single rule, **¬¬p ⊨ p**, separates its
consequence relation from each of its four involutive-negation neighbours
(K3, LP, weak Kleene, Łukasiewicz Ł₃), and by one lemma from any matrix
with involutive negation — an involutive negation forces the rule
(`involution_gives_dne`), so a broken involution, ZTL's ¬¬Z = T, is necessary
for its failure (the lemma does not say it suffices).

Its relation to classical logic has two halves, both machine-checked, and
a name. **On verified data the two logics are the same:** every formula
takes the same value under every mark-free valuation (`evalF_agrees`,
empty axiom list), and on the regression pool of 2926 formulas over two
atoms the two validate the same 584 formulas (2906 distinct; the list repeats 20), element for element — not
one classical law is given up. **On dirty data ZTL decides where
classical logic cannot take the input:** of twenty-six classical laws,
twelve continue to hold on a marked atom and fourteen are refuted with an
exhibited witness, none left open — fourteen theorems about dirty
data (`*_needs_ground` in Lean), where classical logic decides none of the
twenty-six. The mark is expressible inside the language (isZ(x) = ¬(x↔x)),
and on 1840 of 2924 compounds of the pool the verdict depends on whether
an atom is dirty or false — a distinction the usual substitution
"dirty := false" cannot draw at all. That substitution is
Bochvar's external logic of 1938 in the "not true" convention (external negation ∼J₂), cell for
cell; ZTL parts from it in eight cells (from the J₀ convention, where ¬Z = F, in seven), each a place where a verdict
is derived from the absence of information. **No uniform default replaces the
mark:** in the taint-sink case, as the tool writes the rule (¬tainted ∨ sanitized),
both uniform classical defaults grant a pass to a dirty sink and ZTL refuses. The
matrix's refusal depends on that form: the classically equivalent ¬(tainted ∧ ¬sanitized)
receives T, and it is the judge's warranty grade, not the matrix, that withholds the
pass there (ON CREDIT: T now, and some cleaning makes it false). Every refusal of the matrix is
witnessed by a reading of the dirty occurrences (§2, measured exhaustively and proved,
`refusal_witnessed`); its grants are protected against every cleaning where no dirty atom
stands under a negation, in an antecedent of →, or under ⊕ or ↔
(§19, `no_gift` with `negFree`, a sufficient condition). Under the criterion
that a grant is right iff the dirty reading earns it, the checked verdict — the hereditary grade
of ZTL's verdict, which the judge returns beside its disposition — dominates: it is
right wherever any classical substitution of the dirty atoms is right — proved in v2.1.5 for
the verdict "T under every refinement of the marks", which is also right where each
substitution is wrong (p → p), and in v2.1.6 for the judge's grant, "T in every completion",
which is not: where every completion gives T, every substitution grants too (§10, `ZDirty.lean`,
`ZSpeaks.lean`, empty axiom list). v2.1.8 adds a second statement, for that grant and by another criterion: it is given
to exactly the claims whose yes no check can overturn (one value per atom), and every guess of the dirty atoms that does not
look at the claim grants, somewhere, a claim that a check overturns (`ZSolver.lean`, `judge_dominates`).
The matrix alone does not dominate (¬¬p), and v2.1.4's
withdrawal of the older claim, which was made of the matrix, stands. As a system of
proofs on classical logic's own domain the two are exactly equal (`evalF_agrees`). A law,
taken with its marking — which atoms are verified — is a statement classical logic has for
one marking only; ZTL has it for every marking, and so has strictly more laws: each implies
its classical counterpart, some hold with no atom verified, and those are not the classical
laws over again (`ZStrength.lean`, `proper_conservative_extension`, empty axiom list). That
fewer formulas hold under every marking than under the verified one (`ztl_taut_is_classical`,
`not_conversely`) is the same fact seen from the other side: a law that survives the mark
says more. In this sense ZTL is stronger than classical logic. It proves nothing new about
verified data, where nothing new is true.

That the logic is not arbitrary is evidenced, case by case, rather than
asserted. Six independent engineering traditions — IEEE 754 arithmetic (NaN), SQL's
three-valued logic (NULL), taint tracking in security, abstract
interpretation in static analysis, imprecise probabilities in decision
theory, and provenance semirings in database theory — have each, over
decades, reinvented a fragment of this same discipline. For five of them, its
own semantics is formalised as the tradition states it, and a theorem on
the empty axiom list places ZTL's verdict inside it — an embedding of the
algebraic core, not of the whole tradition, with the unformalised
remainder named in each case. For the sixth, provenance semirings, the theorem
is an obstruction rather than an embedding: the greedy operations admit no
semiring structure, the mark being the obstruction (`ZProv.lean`) — the algebra of
trust in derivations lives outside the verdict register. Five embeddings and one
located obstruction are the evidence that the generating principle is a denominator
and not a construction of convenience.

For this logic we build: a complete semantic
account with the census of the twenty-six classical laws on a marked atom
(twelve hold there — ten equalities, among them the four definitions of the
derived connectives, and two validities, non-contradiction and the transitivity
of →; modus ponens holds beside them as a rule; fourteen are refuted with a
witness — most of them laws of "truth from form", while idempotence, absorption
and the units fail because no compound takes the mark; none is left undecided);
the discovered split between *rules* and *laws*, where for the primitive arrow
only the converse of the deduction theorem holds (⊨A→B gives A⊨B; A⊨B does not
give ⊨A→B); a signed tableau calculus
with machine-proven soundness, completeness and cut admissibility; an
algebraic passport (idempotence, refuted on the mark, yields exact truth
detectors, the external layer is expressively complete, a definable
external implication restores the full deduction theorem, Craig
interpolation holds, and the Blok–Pigozzi conditions are verified on
the matrix — ZTL is algebraizable, yet not self-extensional);
quantifiers, first-order identity (a `=` predicate whose reflexivity is
an earned verdict — self-identity falls to Z on a dirty reference —
while Leibniz's law licenses substitution only through an earned
equality) and free logic with definite descriptions (a non-denoting term
takes the mark, not F and not a gap; existence is earned self-identity,
and the greedy collapse makes excluded middle on it F, apart from the
neutral free-logic school); a modal identification (local
modality over the S5 frame of completions — versus global
supervaluation); a probabilistic identification (verdicts are the
{0,1}-threshold of Dempster–Shafer belief functions); a theory of
verification (a verdict is a pair "value + warranty", where the
warranty is a two-grade ladder: sound — never lies; hereditary — never
revoked) and of
evidence combination (conflict is never renormalized — Zadeh's paradox
is resolved in Smets' favor); and a quarantine passport that types
every refusal by its genesis — paradox (permanent), intrinsic (the
stipulation is forced), underdetermined (until a choice), dirty
input (until verification), inherited — with a measured stipulation
theorem separating the liftable from the permanent; a temporal layer in
which the only clock is the arrival of ground — the warranty ladder read
as temporal quantifiers (now / at every ending / always on every path),
with the absorption and arrow theorems machine-checked, an expiry event
that opens epochs, and the Epoch Boundary Theorem (a verdict invariant
across unrestricted epoch crossing is constant, so non-trivial
guarantees require the boundary between learning and world change); and
the derivation theorem (the twelve rules that hold on marked data
transport truth but cannot mint it — from no premises nothing is derivable, even the guarded
tautologies, even on credit). The entire development — the core, both
engine certificates with cut admissibility, the algebraic witnesses, the
general fixed-point theorem, the expedition twins, the temporal modules
and the frame's own mini-theorems, seventy-one modules in all — is
formalized in Lean 4 **with an empty axiom list, definitions
included**: 1194 theorems, each one audited individually rather than by
sample (`inventory/axiom_audit.py`, re-run on every push). Those are the
counts this text was first written against (v1.4); the repository has grown since —
2547 theorems across 142 modules at v2.1.3, 2,809 across 149 at v2.1.6, 6,018 across 296 at v2.1.7, and 6,305 across
317 at this version (the per-theorem audit of 2027-01-01, `inventory/axiom_audit.py`; §8), every
one on the empty axiom list. As of this
revision no numbered section rests on measurement alone (the scouting
subsection §3.7 still does): every one of the nineteen numbered sections that carry the MEASURED tag also names kernel-checked theorems behind its
load-bearing claims. *The tag says what is backed, not that everything in the
section is* — several sections still list claims that are measured and not
formalised, and each says which ones. As a
test bench the logic is run over the classical paradoxes — the liar,
Jourdain's carousel, Curry, Yablo, the crocodile, Russell — and in every
case explosion is replaced by pointwise quarantine (for Russell, 8 of 9
membership facts stay grounded; the uncountability of the continuum
splits into two independent failures). Functionally the {¬,∧,∨}
fragment coincides, cell by cell, with the external layer of Bochvar's
logic (1938) — a kinship found in the literature search after the
tables had been generated, not a source; the contribution of this work
is the generating principle, an implicational floor lying outside the
Rosser–Turquette standardness conditions, the calculus, the machine
verification, and the bridges to the engineering traditions. An interactive studio lives in a companion repository
(`inventor1975/ztlstudio`, which vendors a copy of this core; it left this repository in v2.0.0): natural
language is negotiated into ZFL (the Zero-trust Formal Language), a
small language whose validity guarantees loadability, and judged by the
measured core — the
pipeline itself obeys the logic it serves (the LLM's output is a
dirty input; the deterministic core is the customs).

## 1. A logic, and six traditions that reinvented it

This paper presents a logic and argues that it was already in use. The
logic is generated by one principle — truth is never granted on credit
(§2) — and has a precise identity among the three-valued matrices: a
single rule, ¬¬p ⊨ p, separates its consequence relation from each of its
involutive-negation neighbours — and, by one lemma, from any matrix with
involutive negation — its cause proved on the empty axiom list (§4). What keeps it from being one more many-valued table is where it
was found. Most of the data over which modern software computes is
dirty — sensor readings, user input, third-party databases, answers
of network services — and engineering, facing this, answered not with a
single theory but with the same local invention six times over:

* IEEE 754 (1985): NaN — arithmetic is infected, comparisons refuse;
* SQL (1986): NULL — three-valued logic inside expressions, forced
  falsehood at the WHERE boundary;
* taint tracking (Denning, 1976; Perl taint mode, TaintDroid): a
  distrust mark flows through computations, and only an explicit check
  sanitizes;
* abstract interpretation (Cousot & Cousot, 1977): interval values flow,
  assertions are checked for being forced;
* imprecise probabilities (Walley, 1991) and Dempster–Shafer theory:
  ignorance is an interval [Bel, Pl], not a point probability;
* provenance semirings (Green–Karvounarakis–Tannen, 2007): trust in a
  fact is a polynomial over its sources.

Each of these inventions parried its own special case of one disease:
naive treatment of the dirty manufactures confidence out of
nothing. We exhibit, for each of the six, a worked case in which our
core reproduces that practice's central move (§§12–16, 20), and argue from
those six correspondences to a common denominator — a three-valued logic
with two-valued connectives and a single generating principle. The claim
ceiling, stated here rather than left to the reader: a reproduced case
is not an embedding. That ceiling no longer stands for five of the six: each has its
semantics formalised and a theorem placing ZTL's verdict inside it
(§27); for the sixth, provenance, the theorem is an obstruction (below). Taint tracking (`ZFlow.lean`, empty axiom list): Denning's
lattice in its two-point fragment is the common target, Perl's propagation
and ZTL's are both proved to be its join, the sink is again a sign — and the
three part on declassification: Denning never lowers a class, Perl lowers it
by convention (the regex capture clears a bit whose payload still depends on
the tainted input), ZTL by proof or not at all (`0 · mark = 0` is earned
because the value is forced for every reading; no pointwise function clears a
mark). SQL's NULL (`ZNull.lean`, empty axiom list, §27): its comparison with NULL lands on the very atom IEEE's `==` did, and its boundaries are the four signs — WHERE is `SignT`, CHECK is `SignP`, the `<boolean test>` the rest — (its three-valued expression layer is strong Kleene, which ZTL does not postulate; the theorems that mapped it onto a Kleene register were removed with that register, 2026-11-22). IEEE 754's NaN (`ZNaN.lean`, empty axiom list, §27): the four-way comparison and the §6.2.3 propagation rule are formalised as the standard states them; arithmetic infection is a homomorphism into the mark-carrying integers; every ordered predicate is proved to be the T-sign of a ZTL atom, the unordered predicate the mark test, and `!=` — alone — the N-sign, which is exactly where IEEE's `x != x` and ZTL's refusal of `¬(x = x)` part. For the algebra of
semiring provenance there is no embedding: the greedy operations are proved to admit no semiring structure at all — no neutral element
for `zor`, none for `zand`, the mark being the obstruction (`ZProv.lean`, empty axiom list: `greedy_no_additive_unit`,
`greedy_no_multiplicative_unit`, `greedy_obstruction`, §27; the embedding into
a Kleene register that earlier versions also proved was removed with that register); and
Dempster–Shafer is formalised as its own theory states it, with our
verdict proved to be its {0,1}-threshold for every finite frame and every
proper mass assignment (`ZDempster.lean`, §16); and abstract
interpretation's Galois connection is formalised, with our verdict proved
EXACT rather than merely sound on the abstract value, and the point where
exactness fails named in the same file (`ZAbsInt.lean`, §15). All six are
partial in the same way, and it is worth naming: provenance's K-relations,
Dempster–Shafer's combination rule, abstract interpretation's fixpoint
framework, IEEE's rounding, signed zero, infinities and signaling NaN,
SQL's tables, joins and aggregates, and the multi-level lattices and
implicit flows of information-flow control are not formalised. So five
algebraic cores are embedded and one is located outside the verdict register, not six
traditions closed. Six demonstrations became theorems — five embeddings and one
obstruction — each with its unformalised remainder named.
What is shown without qualification is that the common denominator
carries a full logical development: a calculus, quantifiers, modal and
probabilistic semantics, machine verification. Along the way the classical paradoxes of self-reference,
from the liar to Russell, receive a uniform diagnosis (quarantine
instead of explosion) — they serve as a test bench, not as the point of
departure.

What the logic is, set against classical logic, is settled in §3.1, §4
and §10 and can be said in three lines. On verified data it *is* classical
logic — cell for cell (`evalF_agrees`) and law for law (the same 584
validities of the pool, the same set). On dirty data it *decides*:
twelve classical laws licensed on a marked atom, fourteen refuted with a
witness, none left open — where classical logic has no input at all. And
no uniform classical default reproduces that: on a dirty sink, written as the tool
writes it, both uniform defaults grant a pass. (A per-atom worst-case choice does
refuse it; v2.1.3's "no conservative default exists" was wrong and is withdrawn.) A reader who takes away "a logic with fewer
laws" has half the fact, and reads it backwards: once valuations with dirty atoms are admitted, fewer
formulas hold on every valuation — the price of admitting them (§3.2, §10);
on verified data not one law is lost, and the right comparison for the
twelve is zero — the number of laws classical logic licenses on a marked
atom. A law is a formula with its marking: the twelve are twelve laws classical logic does not
have, and each of them implies the classical law of the same formula (§10, `ZStrength.lean`).

The principle from which everything is built borrows its name from
security: default deny. A defective input may be granted neither
classical value, but every compound assertion about it must receive a
classical verdict — "true only if forced".

## 2. Definitions

**Values:** T (earned truth), F (not earned — a falsehood or a refusal), Z
(the **dirty** mark of an atomic datum: its owner may change it between two reads,
so each occurrence is read on its own). Z is the value of
atoms only: no compound takes it (the greediness theorem, §4 and §8,
`evalF_classical`), so every connective is two-valued.

**Definition (the zero-trust lift).** For any classical connective f,
its lift:

    f*(x₁,…,xₙ) = ⋀ { f(v₁,…,vₙ) : vᵢ ∈ subs(xᵢ) },
    where subs(Z) = {T,F}, subs(v) = {v} otherwise;
    ⋀ is classical conjunction over all combinations.

Every occurrence of Z is substituted independently; the result is
always classical.

**Why every occurrence on its own: Z is dirty.** An atom marked Z is a
parameter that is not ours — another system owns it, a sensor, a user, a
third-party database — and its owner may change it between two reads. Two
occurrences of it are two reads, and nothing promises that they agree;
reading them as one value is the *stable* reading, which assumes exactly
that, and on which the global reading of §10 (supervaluation) rests.
Verification is what removes the mark: it **cleans** the parameter,
replacing it by a checked value that no longer moves, after which every
occurrence reads the same — which is why on verified data ZTL is
classical logic. (Earlier versions called Z "unverified"; the word
suggested one value not yet known, the stable reading this section
rejects.) MEASURED (`publications/book/checks/dirty_census.py`): read as a semantics —
a formula earned iff true under every classical reading of its
occurrences — the greedy judge is never stricter than the dirty reading:
in 248,121 marked cells (exhaustive, depth ≤ 2, three atoms) and 14,555
random formulas (depth ≤ 6, four atoms; 740 longer ones skipped) the judge
never answers F where every occurrence-reading is T. PROVED (`lean/ZRead.lean`, empty axiom list; the
reading itself is the definition, `rd`: which classical values the independent reads of the occurrences reach):
the matrix never answers F where every reading is T (`never_stricter`), never T where every reading is F
(`never_laxer`), so every refusal is witnessed by a reading (`refusal_witnessed`); and the reading is computed in
one pass, connective by connective, because the reads of a compound are the products of the reads of its parts
(`ZForced.foC_eq_fo`). As a semantics this reading coincides with strong Kleene logic — a known equivalence,
recorded here as prior art (it is the compositional semantics of three-valued model checking [48, 50]). Since the
pure branch (2026-11-22) no Kleene table is POSTULATED in ZTL's corpus: the connectives of the forced outcome
(`ZForced.phNot`, `phAnd`, `phOr`, `phImp`, `phXor`, `phXnor`) coincide with strong Kleene's cell for cell, with n in
place of u, and they are derived as theorems about the readings (`fo_neg`, `fo_conj`, …, `foC_eq_fo`), not assumed. Each of the 14,844
pool cells where it answers F and the global reading T is a cell only the
stable reading grants. The converse does not hold, and it is named: the
judge grants 55,176 verdicts the occurrence-reading does not earn — 44,847
of them a cleaning can overturn (the over-grants of §19, ¬¬Z = T
the shortest), 10,329 no cleaning overturns (non-contradiction among
them: the judge's T there is the negation of a conjunction no reading
earns — a refusal of the unearned, not an agreement of readings). The
dirty reading justifies the independence of occurrences *at a
connective*; the collapse of each connective's result to T or F before
the next connective reads it is a separate step, and it is that step,
not dirt, that gives ¬¬Z = T. This one construction is the generating principle of
the whole system: every connective of ZTL is a lifted classical one,
and every result in this preprint is a property of the lift. It is NOT
the strict (Kleene-style) lift of domain theory, which propagates the
extra element (f(…,⊥,…) = ⊥): the strict lift passes the mark on, the
zero-trust lift interrogates it — every classical reading is taken and
truth must be unanimous. Throughout the text and the companion
repositories it is called simply *the lift*; its emblem is **↕** — the
lift raises the operation into the marked world, the greedy collapse
returns the verdict to the classical floor: the mark never lives above
the ground level. (In formulas the lift stays f\*; ↕ is heraldry, not
notation.)

**Corollary (greediness theorem, MEASURED):** no compound formula ever
takes the value Z; Z lives only on atoms.

**Tables of ZTL** (generated by the principle; the anchor cells were postulated at
design time and are reproduced by the principle — `ztl.py`; the full set of lifts is kept in `ZTL-TABLES.txt`; the six primitive ones
are read off the kernel's `znot`/`zand`/`zor`/`zimp`/`zxor`/`zxnor`). The six
primitives:

| x | ¬x |   | ∧ | T | F | Z |   | ∨ | T | F | Z |   | → | T | F | Z |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| T | F  |   | T | T | F | F |   | T | T | T | T |   | T | T | F | F |
| F | T  |   | F | F | F | F |   | F | T | F | F |   | F | T | T | T |
| Z | F  |   | Z | F | F | F |   | Z | T | F | F |   | Z | T | F | F |

| ⊕ | T | F | Z |   | ↔ | T | F | Z |
|---|---|---|---|---|---|---|---|---|
| T | F | T | F |   | T | T | F | F |
| F | T | F | F |   | F | F | T | F |
| Z | F | F | F |   | Z | F | F | F |

**All lifts.** The principle applies to every classical connective. The lifts of
all sixteen binary and both non-constant unary functions (classical column: values
at (1,1),(1,0),(0,1),(0,0); then the lifted row for a = T, F, Z, with b = T, F, Z
inside each group):

| lift of | classical | a=T | a=F | a=Z |   | lift of | classical | a=T | a=F | a=Z |
|---|---|---|---|---|---|---|---|---|---|---|
| ∧ | 1000 | TFF | FFF | FFF |   | NAND | 0111 | FTF | TTT | FTF |
| ∨ | 1110 | TTT | TFF | TFF |   | NOR | 0001 | FFF | FTF | FFF |
| → | 1011 | TFF | TTT | TFF |   | ↛ | 0100 | FTF | FFF | FFF |
| ← | 1101 | TTT | FTF | FTF |   | ↚ | 0010 | FFF | TFF | FFF |
| ⊕ | 0110 | FTF | TFF | FFF |   | ↔ | 1001 | TFF | FTF | FFF |
| π₁ | 1100 | TTT | FFF | FFF |   | ¬π₁ | 0011 | FFF | TTT | FFF |
| π₂ | 1010 | TFF | TFF | TFF |   | ¬π₂ | 0101 | FTF | FTF | FTF |
| ⊤ | 1111 | TTT | TTT | TTT |   | ⊥ | 0000 | FFF | FFF | FFF |
| id | 10 | T | F | F |   | ¬ | 01 | F | T | F |

The lift of the identity is the assertion: T stays T, F and Z go to F; it is
definable as x∧x, and the failure of idempotence on the mark (§3.1) is exactly
↑p ≠ p. The lifts of the negated connectives are read off the primitives on the
argument side of De Morgan's laws: lifted NAND = ¬a∨¬b, lifted NOR = ¬a∧¬b, lifted
XNOR = ↔, lifted ↛ = a∧¬b (checked cell by cell; the same `znand`/`znor` are the
operators of the clone in §3.8).

**Negating a verdict is not lifting a negation.** The four tables v2.1.3 printed in
this place are not lifts but COMPOSITIONS — ¬ applied to the verdict of a binary
connective — and are kept here under that name:

| ¬(a∧b) | T | F | Z |   | ¬(a∨b) | T | F | Z |
|--------|---|---|---|---|--------|---|---|---|
| T | F | T | T |   | T | F | F | F |
| F | T | T | T |   | F | F | T | T |
| Z | T | T | T |   | Z | F | T | T |

| ¬(a⊕b) | T | F | Z |   | ¬(a→b) | T | F | Z |
|--------|---|---|---|---|--------|---|---|---|
| T | T | F | T |   | T | F | T | T |
| F | F | T | T |   | F | F | F | F |
| Z | T | T | T |   | Z | F | T | T |

Each differs from the lift of the corresponding negated connective — ¬(a∧b) from
¬a∨¬b in 3 cells, ¬(a∨b) from ¬a∧¬b in 3, ¬(a⊕b) from a↔b in 5, ¬(a→b) from a∧¬b
in 3 — always where an input is Z. The reason: ¬ acts on a verdict, a compound's
verdict is already classical, so ¬(a∧b) is the T/F swap of the ∧ table and never
sees the marks its inputs carried, while the lift reads those marks directly. (The
positive definitions survive — a→b = ¬a∨b, a⊕b = (a∧¬b)∨(¬a∧b), a↔b =
(a∧b)∨(¬a∧¬b), zero cells apart — which is the generating basis below; it is the
negative routes that need verified ground, §3.1.) v2.1.3 called these four
"generated by the principle" and said they "cannot be read off the first five", and
`ZTL-TABLES.txt` named two of them Sheffer's stroke and Peirce's arrow; that was
wrong (see the Version history). A compound's negation is a legitimate formula, and its
table is printed because it is not the lift; the lifted Sheffer stroke and Peirce
arrow are ¬a∨¬b and ¬a∧¬b.

A consequence that matters in use: a negation over a compound turns a refusal that the
mark caused into a grant. With both atoms dirty, ¬(p∧q) = ¬F = T, and the sink rule ¬tainted ∨ sanitized,
which the matrix refuses, becomes T when rewritten as ¬(tainted ∧ ¬sanitized). These
are over-grants of the kind measured above; the judge reports them as ON CREDIT, and
`no_gift` (§19) fences the fragment where they cannot occur.

**The forced outcome** (the second column of the judge, §19): a claim is forced T (EARNED) when every reading of
every occurrence of its dirty atoms is true, forced F (REFUTED) when every reading is false, and otherwise *not
forced*, N. The outcome is computed in one pass by rules that are theorems about the readings, not postulated
tables (`ZForced.fo_conj`, …; `foC_eq_fo`). It is not a third truth value: N never enters ZTL's tables (the code
refuses it), and on the six primitives the verdict and the outcome part exactly where a reading of the dirty could
still change the answer — there the verdict is F (truth is not granted on credit) and the outcome is N. The
greedy register issues verdicts; the readings, taken per occurrence (EARNED / REFUTED) or with one value per atom
(CLASSICALLY TRUE / FALSE, §19; the grounding step of §9), say how firmly. Versions up to 2.1.6 printed strong Kleene's tables
here as "the lazy register"; they are removed as postulates (§9). The rules of the forced outcome coincide with
those tables cell for cell, n in place of u — as theorems about the readings, not as a second register.

**One letter, three uses.** The letter N occurs in three places in this paper, and none of them is a truth value
of ZTL's tables. (i) In the forced outcome above, N is "not forced" (`ZForced`, the phase `Ph.n`): the readings of
the occurrences reach both T and F. (ii) In grounding (§9, §10), N is the solver's phase: an own sentence not yet
determined by the stable step; under self-reference it is the phase that grounding leaves undetermined, and after the
fixed point it hardens into the mark Z. (iii) In the tableau calculus (§5), **N** is a sign, the value set {F, Z}
("did not earn T"). Uses (i) and (ii) are the same type `Ph` in the code; use (iii) is a set of values, not a phase.

**Generating basis (MEASURED):** {¬,∧,∨} generates everything:
p→q = ¬p∨q, p⊕q = (p∧¬q)∨(¬p∧q), p↔q = (p∧q)∨(¬p∧¬q) are identities
that hold on the mark as well.

**Entailment:** Γ ⊨ φ iff every valuation making all premises T makes
the conclusion T. Tarskian by construction.

## 3. Results (MEASURED, and where marked, Lean)

### 3.1 Laws: which ones you may use on a dirty atom

**All twenty-six classical laws hold here on verified data, exactly as they hold
classically — none is given up** (measured: on mark-free valuations ZTL and
classical logic validate the same 584 formulas of the depth-≤2 pool, the same set
element for element). The split below answers a different question: which of them
still work when an atom carries the mark. Read the numbers in the right
denominator — classical logic permits NONE of the twenty-six on a marked atom,
because it cannot take that input at all, so the twelve are twelve **more** than
the alternative offers, not twelve left over out of twenty-six.

Usable on a dirty atom — the twelve, each a theorem of `ZTL.lean`: the four canonical
definitions of the derived connectives (→ through ∨, ⊕ and ↔ in their distributive forms,
↔ as two implications), commutativity and associativity of ∧/∨, both distributivities,
non-contradiction and transitivity of →. Modus ponens holds beside them, as semantic MP
(`modus_ponens`), and is not counted among the twenty-six. Refuted there — each in Lean as a
`*_needs_ground` theorem: ¬¬p=p, both De Morgan
laws, contraposition-as-identity, ⊕=¬(↔), idempotence of ∧/∨,
absorption, the units (p∧T=p, p∨F=p), excluded middle, p→p, Peirce's
law, q→(p→q). The common trait of the fourteen: each fails only on Z. Most are
laws of "free truth" (truth from form or from polarity flip); idempotence, absorption
and the two units fail for a different reason — no compound takes the mark, so the
compound side is F where the atom side is Z (F against Z, below).

**Not usable is not missing: all fourteen are refuted with a witness
(MEASURED + Lean).** A count of 12 against 14 reads as a ledger of loss, and that
reading is wrong. On a marked atom every one of the twenty-six receives a
verdict, and not one is left undecided. The four that are formulas take a
value: `p∨¬p = F`, `p→p = F`, Peirce = F, `q→(p→q) = F` — refutations, not
gaps. The ten that are identities have both sides defined and different, so
each comes with an exhibited counterexample: `¬¬p = p` gives T against Z;
both De Morgans T against F; contraposition-as-identity and `⊕=¬(↔)` F
against T; idempotence, absorption and the two units F against Z.
Undecided outcomes among the fourteen: **zero**.

So the fourteen are not a hole in the logic but fourteen theorems *about
dirty data* — each stating that a classical law does not hold there,
and showing the value that proves it. Classical logic states none of them,
not because it disagrees but because it cannot take the input: it has no
marked atom to evaluate, and both of its available defaults (§10) decide
the matter by fiat rather than by computation.

**What the mark buys, in numbers (MEASURED, `marksens.py`).** The mark is
sayable inside the object language: isZ(x) = ¬(x↔x) is T on the mark and
F on both T and F (`isZ_detects`), so the logic can state "this input is
dirty" in a formula whose own value is a verdict. Call a compound
*mark-sensitive* if on some valuation its verdict changes when every mark
in that valuation is replaced by F — the definition must stand beside the
number, because a narrower reading of the same question understates it by
twenty points:

    mark-sensitive (all marks → F changes it)  1840 of 2924 (63 %)
    the mark on ONE atom, the other verified   1263 of 2924 (43 %)
    only with BOTH atoms dirty              10, e.g. (p→p)∨(q→q)
    under "dirty := false"                   0 (Z, F: one input)

The shortest separators are ordinary formulas: ¬p, ¬¬p, (p→p), (p⊕q),
(q↔p). So on nearly two thirds of the pool ZTL returns a two-valued
verdict that turns on a distinction the substitution erased before
evaluating anything, and it differs from the substitution in both
directions: in 1098 of the 1840 only by refusing where the substitution
asserts (¬p, p→p), in the other 742 at least once by asserting where the
substitution refuses (¬¬p — T on a marked p, F on the substituted one).
Both are the dirty told apart from the false. (Versions up to 2.0.0
said every such verdict is a refusal; the count above corrects it.)

**The three laws of thought (MEASURED).** Of the classical triad, exactly
one survives the lift. Non-contradiction ¬(p∧¬p) is T under every marking
— a law of the matrix with no atom verified (`ZStrength.lnc_none`) — and its T is
hereditary (§19); identity p→p and excluded middle p∨¬p are both
refuted on Z — each takes the value F.
One reading covers the split in the matrix: **a denial is free, an affirmation is on
credit.** The matrix grants non-contradiction on a mark without knowing p — ¬p is F,
so p∧¬p is F and its negation T — and refuses identity and excluded middle, which
affirm — "p implies p", "p or ¬p" — because the lift will not affirm truth over
a dirty p. The classical duality breaks along the very line the
principle draws: non-contradiction and excluded middle are De Morgan twins,
yet the lift keeps the one that withholds and drops the one that grants. The
generating principle read on the oldest laws — truth is refused on credit,
never granted on it. What the grant is worth with p still dirty is the judge's question,
and its answer is a grade, not a forced truth: read occurrence by occurrence, one
occurrence of p read T and the other F make p∧¬p T, so non-contradiction on a dirty p is
not forced (`ZTopology.not_a_and_not_a_not_forced`); the judge reports it UNEARNED, CLASSICALLY
TRUE — true once p is cleaned, to either value (§10, `ZSpeaks.lnc_if_stable`).

### 3.2 The split between rules and laws

Of 14 classical inference rules taken as entailments, 12 hold on marked
data — including contraposition-as-a-rule (p→q ⊨ ¬q→¬p) and the K-rule
(q ⊨ p→q), whose law twins are refuted in §3.1. Two do not: ¬¬-elimination (¬¬p ⊨ p; Z
leaks through double negation) and "tautology in the conclusion"
(p ⊨ q∨¬q; a fresh atom earns no truth). Classical logic cannot see the
split because the deduction theorem glues it shut; in ZTL only its
**converse** holds for the primitive arrow: ⊨A→B implies A⊨B (semantic MP,
`modus_ponens`), while the deduction theorem proper, from A⊨B to ⊨A→B, fails:
p⊨p while ⊭p→p (`dt_one_way`: Z→Z = F). The arrow is stricter than entailment: entailment transports
earned truth, the arrow is a verdict that must earn its own. (The
one-way-ness is a property of the primitive arrow, not of the language:
a definable external implication satisfies the full deduction theorem —
§3.6.)

### 3.3 Classification: paracompleteness

ZTL is paracomplete (excluded middle is refuted on the mark) but not paraconsistent in the ⊨ sense:
v(p)=v(¬p)=T is unsatisfiable, there are no gluts, explosion is
vacuously valid. Semantic MP is intact, where Priest's LP loses it: LP
designates both 1 and u, and at v(p)=u, v(q)=0 both p and p→q are
designated while q is not — the same point is what costs LP explosion
(measured on the matrices of `family.py`). That is two inferences, not
an ordering: LP's glut has no counterpart here, and we have not
compared the two consequence relations in general, so what is claimed
is the pair of facts and not a rank.

### 3.4 Paradoxes: quarantine, not tables

Negation has no fixed point (¬Z=F) — the liar cannot be seated by the
tables (MEASURED: enumeration of all values). Paradoxes are extinguished
by the quarantine flag: Z-sentences are exempted from the Tarski schema.
Quarantine is detectable from inside: isZ(x) = ¬(x↔x). The detector builds
two revenge sentences, and they fare differently. The **revenge sentence**
μ ≡ ¬(μ↔μ) ("μ is quarantined") is grounded F by its form (§9): μ↔μ is classically
true, so it never enters quarantine. The **avenger** ν ≡ ¬ν ∨ ¬(ν↔ν) ("ν is false or
quarantined") is not grounded (greedy period 2, phase N, §9; `fixedpoint.py`); at the
hardened mark its content evaluates to T while the sentence is denied truth — a price
paid deliberately (it is the standard price of all quarantine theories; here it is
written out explicitly).

### 3.5 Incompatibilities (mini-theorems — Lean, `Frame.lean`)

Three statements about the frame itself. Until v1.2 they were argued in
a parenthesis ("verified by substitution"); they are now kernel-checked
on the empty axiom list, since a paper about the difference between
earned and borrowed truth should not carry the word *theorem* on
unformalised reasoning about its own core.

1. **{¬Z=F, T→Z=F} ⟹ contraposition-as-identity is impossible.** At
   p = T, q = Z the left side is T→Z = F while the right side is
   ¬Z→¬T = F→F = T (`mt1_contraposition_impossible`). The dependence is
   stated separately as an implication from four cells — the two named,
   ¬Z = F and T→Z = F, together with the classical ¬T = F and F→F = T
   (`mt1_from_the_cells`): the failure is a consequence of those
   entries, so a rescue, keeping the classical two, costs the flip of one of the named ones.
2. **The quarantine flag is irremovable.** Housing the liar means being
   a fixed point of ¬; the frame has none (`mt2_housing_means_fixed_point`),
   and at Z it is pessimism, ¬Z = F ≠ Z, that does the excluding
   (`mt2_pessimism_excludes_Z`). Quarantine is therefore not a fourth
   value one could reach by editing a cell — it is a property of the
   input mark, not a verdict the tables could return
   (`mt2_quarantine_irremovable`).
3. **Collapsing Z→F at the atom is the classical fork.** The claim
   proved is the strong one, not "some laws come back": under the
   atom-collapse the ZTL evaluation of *every* formula equals the
   embedded Boolean evaluation, term by term
   (`mt3_collapse_is_classical`), whence every classical tautology
   returns (`mt3_every_tautology_returns`) — p→p and excluded middle
   among them. With every law restored the rules/laws split has
   nothing left to split, and the system is Bochvar's isomorph B3□ —
   which §4 identifies, cell for cell on every binary connective, with
   the engineering default "dirty := false".
   The fork is one step wide: the same p→p is F in ZTL proper, where
   the mark reaches the operator and is read there (`mt3_the_fork`).

### 3.6 The algebraic passport: completeness as a logic (MEASURED + Lean)

The laws that need ground pay for the algebra. The chain, each link verified by
total enumeration and kernel-checked in Lean (module `ZAlgebra`, empty
axiom list):

1. **Idempotence, refuted on the mark, is a truth detector.** J_T(p) = p∧p takes T
   exactly at p=T (the decorrelated readings of Z kill the Z-diagonal);
   J_F(p) = ¬p∧¬p detects F; J_Z = isZ detects Z. Three exact disjoint
   indicators — the Rosser–Turquette J-operators, grown from ZTL's own
   connectives.
2. **Expressive completeness of the external layer.** Every external
   function Vⁿ → {T,F} is a disjunction of indicator conjunctions over
   the cells of its table (MEASURED totally: 8 of 8 unary, 512 of 512
   binary; the unary construction is a Lean theorem). The basis {¬,∧,∨}
   generates the entire external clone.
3. **The full deduction theorem returns — one floor up.** The definable
   external implication E(p,q) = ¬(p∧p) ∨ (q∧q) satisfies
   Γ,A ⊨ B ⟺ Γ ⊨ E(A,B) in both directions (MEASURED: 0 divergences on
   324 triples where the primitive arrow diverges 20 times; Lean:
   `ddt_E` over the whole language, with premise lists). The logic does
   internalize its own consequence — with the meta-level "if A is true
   then B is true" made internal, not with the zero-trust arrow, whose
   one-way-ness (§3.2) stands.
4. **Algebraizability.** The same-value detector
   Δ(p,q) = (J_T p ∧ J_T q) ∨ (J_F p ∧ J_F q) ∨ (J_Z p ∧ J_Z q) and the
   truth equation p∧p ≈ ¬(p∧¬p) (which holds exactly at p=T) witness
   the Blok–Pigozzi conditions: ⊨Δ(p,p); p, Δ(p,q) ⊨ q; congruence for
   all six connectives; p ⊣⊨ Δ(p∧p, ¬(p∧¬p)). All four verified on the
   matrix (MEASURED + Lean); by the Blok–Pigozzi characterization
   [31] **ZTL is algebraizable** — its equivalent algebraic semantics
   is the quasivariety generated by the three-element algebra. This is
   family kinship, not discovery: Bochvar's external logic is
   algebraizable via the quasivariety of Bochvar algebras
   (Bonzio–Pra Baldi [32]); ZTL grows the witnesses from its own
   primitives, and we verify the conditions directly rather than
   inherit them.
5. **Yet not self-extensional.** p ⊣⊨ p∧p (idempotence is refuted as
   a law on the mark, alive as interderivability) while ¬(p∧p) ⊭ ¬p (at p=Z):
   interderivability is not a congruence. The same failure that breaks
   self-extensionality builds the detectors — one design decision seen
   from two sides.
6. **Structurality.** The substitution lemma (Lean: `evalF_subst`, by
   induction on the formula) gives: Γ ⊨ φ implies σΓ ⊨ σφ for every
   uniform substitution σ. Together with reflexivity, monotonicity and
   cut (immediate from the definition), ⊨ is a **structural Tarskian
   consequence relation** — finitary and decidable, since the matrix is
   finite.
7. **Craig interpolation** holds, and its proof is one line on top of
   item 2: if A ⊨ B, the projection of A onto the shared atoms ("some
   completion of A's private atoms makes A true") is an external
   function of the shared atoms, hence a formula — and its J-DNF
   interpolates: A ⊨ I (A's own valuation is the witness), I ⊨ B (glue
   the A-witness to the current valuation; B does not read A's private
   atoms). MEASURED totally: 400 of 400 entailing pairs on the
   one-shared-atom pool, 32 of 32 on a two-atom cross-sample. The
   standard caveat: with an empty shared set the interpolant is a
   constant, and in the constant-free language ⊤ = ¬(x∧¬x) spends a
   spare variable — exactly as classically.

### 3.7 The quasivariety, scouted (MEASURED)

A reconnaissance of the equivalent algebraic semantics — the
quasivariety generated by A = ({T,F,Z}; the six connectives) — before
committing to its structure theory:

* **Subalgebras:** exactly two — the Boolean core {T,F} and A itself.
  C-extension, algebraically: the classical world is the unique proper
  subalgebra.
* **Congruences:** the measurement corrected our guess — A is NOT
  simple. The partition {T,F}|{Z} is a congruence, and it is exactly
  the *greediness kernel*: that no operation ever outputs Z is sufficient
  for its compatibility (every result lands in the class {T,F}), though not
  necessary — a Z-preserving operation, Kleene's ¬Z = Z, would respect it too. The congruence lattice is the three-chain
  Δ < θ_Z < ∇, so **A is subdirectly irreducible with monolith θ_Z** —
  the congruence greediness supplies is the algebra's monolith. The quotient A/θ_Z is the two-element algebra in which
  every operation lands in the classical class: the mark evaporates,
  algebraically.
* **The clone theorem (exact):** the term operations of A are
  *precisely* the projections plus all external functions (unary
  1 + 8; binary 2 + 512, by closure computation) — §3.6's expressive
  completeness sharpened to a clone identity: nothing else sneaks in.
* **The Plonka probe (the structural discriminator):** Bochvar
  algebras [32] are built over Plonka sums, and Plonka sums of Boolean
  algebras satisfy every *regular* Boolean identity. A fails the
  regular identities p∧p = p, p∨p = p, ¬¬p = p — so **A is not a
  Plonka sum of Boolean algebras**: the greedy quasivariety is
  structurally foreign to the weak-Kleene/BCA landscape. Kinship in
  expressive power, divorce in structure.

What a dedicated paper would need: a quasi-equational axiomatization
of Q(A), its subquasivariety lattice, and a representation theorem
replacing Plonka sums. The reconnaissance says the ore is there; the
mining is left as a separate work.

### 3.8 Single-operator completeness: the census of sixteen (MEASURED + Lean)

Zhegalkin's classical theorem splits in two under the lift, and the
halves part ways. The *basis* survives entirely: the clone generated
by {∧, ⊕} + constants equals the clone of the canonical basis
{¬, ∧, ∨} + constants — a kernel clone equality, with negation
verbatim as x⊕⊤ and the disjunction witness J_T(x) ⊕ (y ⊕ (x∧y)), where
the truth detector J_T(x) = x∧x (idempotence refuted on the mark, §3.6)
repairs the classical polynomial. The *ring* needs verified ground: the
unit law x∧⊤ = x, idempotence and the distributivity of ∧ over ⊕ are all
refuted on Z (of the laws that take x to itself only x⊕x = ⊥ holds on the mark — it
is an anchor cell; commutativity of ∧ and ⊕, associativity of ∧ and x∧⊥ = ⊥ hold throughout), so no multilinear canonical form exists; the normal-form role
belongs to the J-DNF of the external layer (§3.6).

The census. Lifting each of the sixteen binary Boolean kernels and
closing over projections and constants gives, totally:

| fate | kernels | clone size |
|---|---|---|
| complete alone | →, ←, ↛, ↚ | 514 |
| not complete alone | NAND, NOR | 18 (one shared cage) |
| not complete alone | ∧, ∨ | 7 |
| not complete alone | ⊕, ↔ | 258 |
| degenerate | p, q, ¬p, ¬q, ⊤, ⊥ | 4–8 |

The degenerate kernels are not degenerate after the lift: the projection p
becomes the truth detector J_T(p) — the step from an atom's value to a
verdict, where the mark turns into F — and ¬p becomes ZTL's own negation,
the falsity detector J_F(p). Classically they copy or flip an argument;
here they ask whether it was earned (measured on all nine cells, `ztl.lift2`).

**The census law: a lifted binary connective is complete alone (with
constants) iff its kernel is essentially binary and non-commutative.**
The four directional connectives are complete alone — both implications (the
classical arrow-and-falsum basis of Hilbert systems crosses the lift
intact) and both abjunctions (nonimplication p∧¬q and its converse
¬p∧q, the *credit detector*: its single truth cell is "the consequent
stands, the ground does not" — the very situation the logic is built
to forbid). No commutative kernel is complete alone, the two classical
one-operator champions included: Sheffer's stroke and Peirce's arrow stall in
the *same* eighteen-table cage, each still defining negation on its
diagonal (x↑x = ¬x = x↓x) yet unable to rebuild its own De Morgan
partner. Directionality, not any "mark-killing", is the mechanism:
the lifted implication mints forced truth over marked cells (Z→T = T)
and is complete regardless. Classical completeness theory is untouched
— these are statements about the lifted operations relative to the
lifted clone (for the classical landscape see Post; Martin [33];
Rosenberg [34]). The completeness landscape of the lifted clone itself,
however, is *not* new: this clone is the external-Bochvar class B³ₑₓ,
whose maximal (pre-complete) classes were determined by Finn [35,
Remark 1] — the five lifted Post classes (preserving falsehood,
preserving truth, self-dual, linear, monotone) together with **two
additional maximal classes generated by the NOR- and NAND-type
connectives**. With both constants added, a single binary kernel is complete in B³ₑₓ iff its
lift lies in none of these seven that contain both constants (without them the truth- and the falsehood-preserving class count too: → alone generates 114 tables, with the constants 514); both classical champions are excluded
precisely because both lie in one of the two extra classes — the same one,
B³ₑₓ,¬, as the reconciliation below says — the
fact our census re-derives (the shared eighteen-table cage is machine-checked;
which of Finn's classes it is, is measured). Our contribution here is
therefore not the completeness theory (Finn's) but (i) the explicit
kernel-verified census of all sixteen binary kernels with clone
cardinalities below, (ii) the observation that solo-completeness tracks
non-commutative directionality, and (iii) the reading of the basis ↛ as
the credit detector. (Our census further finds the two
champions sharing a *single* eighteen-table clone, which reconciles with
Finn's two extra classes exactly. There are precisely two external
negations — the mark-intolerant J₀ ("is false": on the mark it gives F) and the
mark-tolerant one ("is not true": on the mark it gives T); Finn's two extra maximal
classes are their respective ∩̇-clones (measured, `finn_reconcile.py`).
Our greedy NOR is J₀x₁ ∩̇ J₀x₂ cell-for-cell, and both zero-trust
champions generate its class B³ₑₓ,¬; the mark-tolerant negation generates
the distinct B³ₑₓ,−. Zero-trust is therefore, at the clone level, exactly
the choice of the mark-intolerant negation — a denial of something dirty is
not granted — and B³ₑₓ,− is the shadow it rejects. Matching
Finn's x̄ to the mark-tolerant negation is forced by elimination; its
verbatim definition is in [35].)

Machine verification (`lean/ZClone.lean`, empty
axiom list throughout): the negative half by the certificate method —
the explicit 18-table cage, its closure under both champions a single
`decide`, with Boolean membership by own recursion (the core
decidability of list membership is propext-tainted); the positive half
by witness terms spliced through table extensionality as data (nine
cell equalities instead of `funext`), giving the kernel clone
equalities clone(↛) = clone({¬,∧,∨}) = clone({∧,⊕}), plus the
seven-table cage banning lone ∧ from negation. The only measured (not
kernel) remainder is the cardinality of the common clone: 514 = 2
projections + all 512 external binary tables, by exhaustive closure.

### 3.9 The order of birth: F before T (MEASURED + Lean)

Classical negation is an involution: ¬T = F and ¬F = T, and neither value is
prior to the other. ZTL breaks the symmetry in one cell, ¬Z = F — the
generating principle's verdict that a negation of the dirty is not
earned — and the tables then carry an **order of birth**. Start from *pure
doubt*: every atom is Z and no constant hands a value in.

* *Doubt yields F first.* One connective over doubt alone gives F — all six
  (`doubt_gives_F`); no connective over atoms ever yields T
  (`no_T_at_depth_one`).
* *T is born only through F.* A formula over pure doubt is T only if some
  proper subformula is F (`T_through_F`) — truth is never made from doubt
  directly, only through a falsehood. The first truth is made exactly so:
  ¬¬p is T when p is Z, via ¬Z = F (`T_second`).
* *Z is made by nothing.* No compound is Z (`evalF_classical`); with the two
  above (`birth_order`): Z is only given, F comes first, T only after an F —
  the Z, F, T part of the genetic order N, Z, F, T of §4, now a theorem about
  the tables rather than a gloss on them (N, the solver's phase, lies outside
  the tables and outside the theorem).

MEASURED before it was proved: over one dirty atom (one atom letter,
ordered pairs, the six connectives), depth 1 gives 0 truths of 6 formulas and
depth ≤ 2 gives 84 of 252 — all 84 at depth exactly 2 (84 of 246), each
through a false subformula. The first step is also stated *inside* the language, where the
mark is expressible (isZ(p) = ¬(p↔p), §3.1): isZ(p) → ¬¬p is valid, while
isZ(p) → p and isZ(p) → ¬p are not — doubt yields neither p nor ¬p: never an
affirmation or a denial of p itself. `lean/ZOrigin.lean`, seven theorems, empty axiom list.

What this is and is not. Classical logic has no such order — not because it
cannot prove it, but because the question does not arise: without Z every
atom hands in T or F alike. The order does not make ZTL prove more on
classical logic's own domain (§3.1: the same validities), and it is not a
claim that falsehood is prior in the world: it is the exact consequence of
the one generating principle, truth never granted on credit, shown total.
Constants are excluded on purpose — ⊤ hands T in without deriving it — and
the theorem speaks of values of formulas, not of the verification of atoms:
¬¬p is T while p stays Z, which is exactly why ¬¬p ⊨ p fails (§4).

## 4. Place in the literature

The pedigree, with the ledger kept honestly. Nothing here was taken
from Bochvar constructively: the tables were generated by the
zero-trust principle (§2; the anchor cells were design axioms), and
the kinship below emerged only in the subsequent literature search —
the repository's commit history is the lab notebook of that order.
What the search found: on {¬,∧,∨} ZTL coincides verbatim with the
external layer of Bochvar's B3 (1938; built against the paradoxes) —
¬ = ⌉ (the ◇-negation), ∧ = ∩□, ∨ = ∪□ — and the truth detector
J_T = p∧p of §3.6, derived here from idempotence refuted on the mark, carries
the table of Bochvar's *primitive* assertion operator: what he
postulated, the principle re-derives. There the coincidence ends. The
delta is 7 cells in →, ↔, ⊕: a systematic closing of the places where
Bochvar's quarantine begets vacuous truth (his ½⊃0 = 1, our Z→F = F).
The internal dynamics are opposite — his meaninglessness is infectious,
our mark evaporates at the first operator — and so is the ontology. That
parting need not be argued at length, because it has a name.
**Suszko's Thesis** (Suszko 1977 [37]) holds that
every structural logic is *logically* two-valued: the many values of a
matrix are *algebraic*, administrative, while the *logical* values are
only two, designated and undesignated. On that thesis Łukasiewicz, K3
and Bochvar are already two-valued as logics, their third value an
algebraic bookkeeping symbol recovered as bivalent by the Suszko
reduction *after the fact*. ZTL's difference is not that it escapes the
reduction — nothing does — but where the reduction has work to do. The discriminator is exact and machine-measurable: does
the third symbol ever appear as the value of a *compound* assertion? In
the neighbours it does — on the reproducible depth-2 pool of 90 compounds
(`publications/ztl/core_logic_checks.py` §8) K3, LP and weak Kleene take the middle value
on 90 of 90, Łukasiewicz Ł3 on 80 of 90 (MEASURED). In ZTL it never does — **0
of 90**, the greediness theorem (`evalF_classical`, empty axiom list):
the mark evaporates at the first operator, so no *compound* assertion is
ever anything but T or F. The reduction's non-truth-functionality in ZTL is confined to connectives
applied directly to atoms: there Z and F are both undesignated yet differ as inputs
(¬F = T but ¬Z = F; F→F = T but Z→F = F), so the bivalent values of the
arguments do not determine the result — for ¬, →, ⊕ and ↔; ∧ and ∨ stay
truth-functional even there. On compound arguments, which are T or F, the
bivalent reduction is truth-functional for every connective (MEASURED on
all argument pairs). Above the atoms the algebraic value already is
the logical value. That is the precise sense in which ZTL is a three-valued
logic whose connectives are two-valued: three values on the atoms, two on
everything built from them. (Versions up to 2.0.0 called ZTL "two-valued with
a mark, not three-valued"; the dirty atom — an assertion whose value is
Z — is why that name was too strong.) ZTL's implication is Bochvar's
◇A⊃□B taken as a primitive; a polarity-adaptive translation (□ in
positive positions, ◇ in negative ones) instead of a uniform one. ZTL
coincides with none of the literal paralogics of the Karpenko–Tomova
lattice (2017), and its position against Tomova's class of **natural
implications** [38] deserves stating precisely, because the loose
version — "it fails p→p" — invites a charge it does not deserve. The
class is defined by four criteria: (1) the restriction to {0,1} is the
classical implication; (2) normality in the sense of Łukasiewicz–Tarski
[39, p. 134] — modus ponens preserves the designated value; (3) if
p ≤ q then p→q is designated; (4) anything elsewhere. ZTL satisfies
(1) — proved for the whole language, not sampled, in
`lean/ClassicalAgreement.lean` (`evalF_agrees`, empty axiom list) — and
satisfies (2), since T→Z = F blocks the only counterexample. It
violates (3), and MEASURED, in exactly **one cell**: (Z, Z). The law
p→p is not a primitive requirement anywhere in the definition; it is the
diagonal case of (3), and (3) presupposes a linear order on the values,
i.e. that the middle symbol is a *degree of truth* standing between
falsity and truth. Under that reading — Łukasiewicz's ½, "possible, not
yet determined" — the condition is compelling: an antecedent no truer
than its consequent should not falsify the conditional. Under ours it
has no subject. Z is not a degree but a value of atoms only, barred from the
value of compounds (the greediness theorem above); Z ≤ Z does not say
"equally true on both sides", it says "neither side has been examined",
and to designate the conditional there is precisely to grant truth on
credit. ZTL is therefore outside the class not by breaking a law of
logic but by falling outside the family the classification is built
for — and the constitutive test of logicality is met elsewhere and
independently: the consequence relation is Tarskian (reflexive,
monotone, closed under cut) by the shape of its definition, so p ⊨ p
holds even where ⊨ p→p fails. The price of that gap is named in §3.2:
only the converse of the deduction theorem holds for the primitive arrow. The *meaning* of the mark, as
against its tables, has a separate and earlier ancestor:
Łukasiewicz's Ł₃ [36] (1920), the first three-valued logic, whose
middle value read *possible / not yet determined* — the nearest
kin to Z's *dirty until verification cleans it.* His motive was future
contingents, not the paradoxes, and his implication keeps p→p, so
the kinship is of intent, not of tables. The two axes separate
cleanly: the tables are Bochvar's external B3, the mark's meaning
is Łukasiewicz's, and no system in the surveyed literature occupied their
conjunction.

The *consequence* relation is separated from each of its four
involutive-negation neighbours by a single rule. Against each of them
(K3, LP, weak Kleene, Łukasiewicz Ł₃) ZTL is incomparable as a
consequence relation, and the witness on the "the neighbour derives it,
ZTL does not" side is the *same* for all four: **¬¬p ⊨ p**, double-
negation elimination as a rule (MEASURED, depth-2 pool; the witness is
of size 3 and exhibited, so underivability is settled, not merely
unfound). Every neighbour keeps it; ZTL breaks it, and the reason
is proved rather than tabulated: an involutive negation *forces* the
rule (`involution_gives_dne`, for an arbitrary negation and designated
set), and ZTL's greedy negation is not involutive — ¬¬Z = T ≠ Z, one
cell — and it breaks the rule at that very cell (¬¬Z = T while Z is not
designated; `lean/Signature.lean`, empty axiom list). The lemma makes a broken
involution necessary for the failure, not sufficient (a negation with ¬Z = T,
designated {T}, is not involutive and keeps the rule). The broken involution is thus
the feature separating ZTL from each of these involutive-negation
neighbours — and, by `involution_gives_dne`, from *any*
matrix, of whatever size, whose negation is involutive, of which the four
are instances. Its non-involutive kin is the exception that keeps the
claim honest: external Bochvar shares the {¬,∧,∨} tables, hence the
broken involution itself, so ¬¬p ⊨ p does *not* separate the two — there
they part in the implication fragment (the seven cells above), not on
this rule. The same greedy ¬¬Z = T (i) makes the compounds T/F-valued
above, (ii) bars ZTL from *expressing* any mark-carrying neighbour —
greediness lets no compound output the mark, while every neighbour's
connectives do (MEASURED) — and (iii) witnesses the separation here. One
feature, three faces; the novelty is that feature and the principle that
generates it, not the shared external tables.
The passport's two non-classical letters carry two distinct
pedigrees accordingly — Z from Łukasiewicz's indeterminate (a
truth not yet settled), N from Kleene's undefined (a computation
not yet run, §10). Kindred in spirit: supervaluationism
(rigid, non-tabular), subvaluationism/Jaśkowski (its dual), SQL NULL
(lazy), IEEE NaN (comparisons), exceptions with try/catch at every node
(greediness). The motivation "greedy local supervaluation / default
deny" was not found in the surveyed literature. The passport spells four
letters, N, Z, F, T, in the genetic order — nothing (pending), the
unsettled (a question with no answer yet), the free denial (default-deny),
the earned affirmation (truth on a ground): nothing → doubt → default-no →
grounded-yes. Z is born second, as raw doubt, and returns last, as the
hardened liar (§10) — the pre-computer genesis, not the solver's lifecycle.

**Devyatkin (2016, "Non-classical modifications of many-valued
matrices").** The {¬,∧,∨} core of ZTL fits the templates
of his class 8Kb\* — the paracomplete duals of the 8Kb family
(Carnielli–Marcos, 8192 matrices): ¬Z=F, Z∧x=F, Z∨T=T land in the
permitted "0 or 1" cells. So our triple is a member of a catalogued
class — a stronger pedigree than previously known. However, the entire
catalogue is built under the Rosser–Turquette standardness conditions
for implication: middle→0 must be designated. ZTL with Z→F = F and
Z→Z = F violates these conditions deliberately — the
implication/equivalence floor of ZTL lies outside the catalogue, and it
is precisely this floor that carries all the system's signatures. The
significance logics of Goddard–Routley [52] (checked at survey level) use
infectious nonsense plus classical external operators — Bochvar's
architecture, not per-operator collapse.

**Database-theory neighbours.** The closest kin is Libkin's line:
(a) certain answers ("true in every completion of an incomplete
database") = global supervaluation, the high-complexity theoretical
gold standard (Libkin, ICDT'15/TODS'16); (b) Libkin–Peterfreund, "SQL
Nulls and Two-Valued Logic" (PODS'23): SQL without the third value —
atomic comparisons with NULL yield false (in both polarities, the same
NaN asymmetry), while the Boolean layer is fully classical, restoring
all laws (their goal is optimization). On the "where does indeterminacy
collapse" scale, three of four positions are taken:

| where the indeterminacy collapses | system |
|---|---|
| at the atom (predicate) | Libkin–Peterfreund 2VL ≈ Bochvar's B3□ ≈ the default "dirty := false" (below) |
| **at every operator** | **ZTL — position not found occupied** |
| over the whole formula at once | certain answers / supervaluation |
| never (it flows) | Kleene / SQL 3VL inside expressions |

The per-operator position is the only one that yields tabularity,
two-valued verdicts and the internal signatures (¬¬Z=T, Z↔Z=F) at once;
its price is the rewriting laws on marked atoms, which the atomic position
preserves (which is why the optimizers chose it), and its gain is the
third outcome of §10's sink, which the atomic position cannot have. A terminological caution:
"local/global validity" in the philosophy of supervaluationism
(McGee–McLaughlin [53], Varzi [30]) is a distinction at the level of inferences,
not of operators; our "locality" is a different notion.

**The engineering default is not naive — on the binary connectives it is Bochvar, and the delta is the floor.** The default an engineer reaches for when a flag cannot be established is
to substitute falsehood and proceed classically. It is worth stating
precisely what that default *is*, because the literature already owns it.
Measured cell by cell over the full tables: **"classical logic with
dirty := false" agrees with the external layer of Bochvar's B3 on
every binary connective — zero divergences of forty-five cells — and
parts from it only at negation.** On the binary connectives the engineering
shortcut is not a shortcut: it is the external layer of a three-valued logic
published in 1938. As logics the two still differ — the default reads ¬Z = T,
Bochvar ¬Z = F; the default's binary clone is 2 + 16 against Bochvar's 2 + 512;
over the pool the default validates 584, Bochvar 548 (measured 2026-09-28).

This relocates the contribution claimed in §1. ZTL parts from external
Bochvar in exactly seven cells of the six primitive tables — `→` at (Z,F)
and (Z,Z), `↔` at (F,Z), (Z,F) and (Z,Z), `⊕` at (T,Z) and (Z,T) — and from the
substitution in eight, those seven plus `¬Z`. (v2.1.3 added "across the ten tables of §2
eleven"; the extra four were cells of the compositions of §2, which repeat the → and ⊕
divergences, and the count is removed.) Which name the substitution bears depends on a
convention for Bochvar's external negation: read as "A is false" (J₀ — Finn; Bonzio and
Pra Baldi [32]; Carrara and Pra Baldi, RSL 18(4), 2025), it sends the third value to F, as ZTL does, and the
substitution parts from Bochvar at ¬ only; read as "A is not true" (∼⊢A, Karpenko and
Tomova's [11] table of Bochvar's external connectives), it sends it to T, and then the
substitution is that table cell for cell, negation included. Every one of the eight is a cell where the
substitution **derives a verdict from the absence of information**:
`¬Z = T`, `Z → F = T`, `Z ↔ Z = T`. The implicational floor is therefore
not a stylistic difference from a neighbour in the three-valued family.
It is the precise set of places where the standard default converts
ignorance into a warrant, and the whole of the delta lives there.

The same measurement answers the sceptic who proposes to keep classical
logic and pick one sensible default for every dirty atom: §10 shows that on the sink
both uniform defaults grant the pass.

## 5. The calculus: signed tableaux (MEASURED + Lean)

Hilbert style over the primitive arrow is not available (axiom K is refuted on the mark, valid formulas are scarce; over the defined arrow E of §3.6 the consequence, being structural and finitary, has one),
the deduction theorem is one-directional — the calculus is built as
signed tableaux (the Rousseau–Hähnle architecture for finitely-valued
logics).

**Signs** — four sets of values:

* strict: **T** = {T}, **F** = {F};
* weak: **P** = {T,Z} ("possibly T"), **N** = {F,Z} ("did not earn T"; a set of values,
  the third use of the letter N listed in §2, not the phase).

**Rules** (branches separated by "|", a comma puts both nodes on one
branch):

```
T:¬φ  →  F:φ                       F:¬φ  →  P:φ
T:(φ∧ψ) →  T:φ, T:ψ                F:(φ∧ψ) →  N:φ | N:ψ
T:(φ∨ψ) →  T:φ | T:ψ               F:(φ∨ψ) →  N:φ, N:ψ
T:(φ→ψ) →  F:φ | T:ψ               F:(φ→ψ) →  P:φ, N:ψ
T:(φ⊕ψ) →  T:φ,F:ψ | F:φ,T:ψ       F:(φ⊕ψ) →  P:φ,P:ψ | N:φ,N:ψ
T:(φ↔ψ) →  T:φ,T:ψ | F:φ,F:ψ       F:(φ↔ψ) →  P:φ,N:ψ | N:φ,P:ψ
```

On compound formulas P≡T and N≡F (the greediness theorem: a compound is
never Z). **Branch closure:** the intersection of some formula's signs
is empty (T against N, F against P, T against F); a pair P and N on an
atom does *not* close the branch — their intersection {Z} yields a
Z-countermodel. **Procedure:** Γ ⊢ φ ⟺ the tableau from
{T:γ | γ∈Γ} ∪ {N:φ} closes entirely.

**The zero-trust signature inside the calculus.** T-polarity rules
demand strict certificates (only T/F); weak signs appear exclusively in
F-polarity. Classical tableaux are these same rules with P≡T, N≡F
glued — the whole contribution of Z is the unglueing of the negative
signs. Proving truth in ZTL costs the same as classically; refuting is
cheaper, because a countermodel may hide in Z.

**Soundness and completeness (MEASURED):** (a) each rule is
machine-checked against the preimage of its table — the branches cover
the preimage exactly; (b) the tableau decisions coincide with semantic
⊨ on 2462 entailments (the rule battery + all pairs of a generated
formula pool + a sample of two-premise sequents). For finitely-valued
tableaux with exact preimage coverage, soundness/completeness is the
standard constructive result; the machine cross-check is an independent
control of the implementation (and §8 upgrades it to a kernel-checked
proof).

**The sequent reading and semantic cut elimination.** Read bottom-up,
the tableau engine is a cut-free sequent calculus for the refutability
judgment ⊢ S ("the signed set S is jointly unsatisfiable"): axioms are
the contradictory atom constraints, the rules are the twelve signed
expansions with premises above the line, derivability is the engine's
closure. The cut rule on a covering sign pair (every value lies in
{T} ∪ {F,Z}):

    ⊢ S, T:φ    ⊢ S, N:φ
    ─────────────────────  (cut)
           ⊢ S

is sound, and the cut-free system is already complete — hence **cut is
admissible**: the classic semantic cut elimination, here with a machine
certificate. Kernel-checked with zero axioms (Lean: `cut_admissible`,
`weakening_admissible`, `identity_refutable` on top of `closes_iff`);
MEASURED directly as well (identity 14/14; weakening 696 checks, 0
violations; cut 406 fired instances on each covering pair, 0
violations). **And the syntactic procedure exists, with its bound as a
function** (E55 — E-numbers name the expeditions, the numbered entries
of the repository's log — `ZCutElim.lean`, empty axiom list): derivations are an
inductive calculus over the engine's own rule table — a rule acts on ANY node,
which makes exchange free and weakening size-preserving; the engine is the
special case that always picks the head (`der_of_closes`). The index is
SIZE, the number of closed branches: in a consuming calculus height cannot
blow up, width is what a cut buys. `cutP`: a derivation of `S, T:φ` with `k₁`
leaves and one of `S, N:φ` with `k₂` leaves yield one of `S` with at most
`B0 true k₁ k₂ (basis φ)` leaves, where `B0` is the recursion of the
procedure — an atom MULTIPLIES (`cut_env`: a cell split two ways, the two
derivations merged leaf against leaf), `¬` flips the pair `T/N ↔ F/P` at no
cost, `∧` and `∨` cut the two subformulas in turn with the second cut fed by
the first — so a chain of `d` connectives multiplies by a leaf count per
level (`bound_or_chain`, `bound_and_chain`: `2·2 → 32` at depth 4). Every step
is an inversion (`inv1`, `inv2`, `inv_atom` — height-preserving, at any
position), a weakening, a permutation or a smaller cut; nothing goes through
a model. The bound has the classical shape: the greedy collapse changes which
ATOMIC sequents are axioms, not the branching skeleton. Where ZTL shows is
the PAIR: the classical cut, `T` against `F`, is refused on atoms
(`tf_cut_fails_on_atoms`: `{N:p, P:p}` is open with `p = Z`, yet `T:p` and
`F:p` both close it) and granted on compounds (`tf_cut_compound`), because on
a compound `F` and `N` are the same two bits (`der_swap`) — the greediness
theorem seen from inside the calculus. MEASURED (`zcutelim.py`: the same
procedure as a program, every tree it builds re-verified against the rule
table): on the 406 cut instances of the E16 pool and on 300 random instances
to depth 3 over three atoms, zero bound violations, the bound met with
equality in 84 and 76 cases — and the procedure's output NEVER exceeded the
engine's direct cut-free derivation (equal in all 300 deep instances), while
the proved bound reached 878 800 for an output of 27 leaves. So the bound is
loose by more than four orders of magnitude on the instances that ran; 253 further
instances whose bound exceeded 10⁶ were not run, and the pool holds none of
the hard tautologies where cut-free tableaux are known to be exponentially
larger, so no improvement of the bound in general is claimed — only that on
these pools the classical recursion overshoots what the procedure does.

## 6. Quantifiers: finite domains and beyond (MEASURED + Lean)

By the generating principle: **∀xφ = T if every instance is strictly T,
else F** (one Z-witness poisons the universal); **∃xφ = T if some
instance is strictly T, else F** (a Z-candidate does not count as a
witness). Greediness extends: quantified formulas never take Z.

Measured over all interpretations (unary P,Q — domains 1..3; binary R —
domains 1..2):

* **Identities:** both distributions hold (∀ over ∧, ∃ over ∨); both
  quantifier De Morgan laws need ground (counterexample: a one-element domain
  with P=Z — Z hides under negation).
* **Instantiation asymmetry:** UI holds even as a **law**
  (⊨ ∀yP(y)→P(a) — the universal has earned its truth, spend it
  freely), EG as a law is refuted (⊭ P(a)→∃yP(y) at P(a)=Z); only the EG
  rule holds.
* **The rules/laws split continues on the quantifier floor, and the
  first rule casualty appears:** ¬∃yP ⊭ ∀y¬P — from "no strict witness"
  it does not follow that "all are strictly false": Z-elements remain.
  This is the quantifier twin of ¬¬-elimination, which needs ground. The
  converse rule ∀y¬P ⊨ ¬∃yP holds, as does the quantifier swap ∃x∀yR ⊨ ∀y∃xR.
* **Classical ornaments:** quantified LEM is refuted on a marked instance;
  the "drinker paradox" ∃y(P(y)→∀zP(z)) — a classical validity — is refuted
  in ZTL (in a bar with
  one Z-patron there is no drinker).

**Quantifier tableaux** (MEASURED + Lean): the finite-domain rules continue
the sign signature — T:∀ unfolds into strict T:φ(aᵢ) on one branch,
F:∀ into weak N:φ(aᵢ) across branches; ∃ mirrors. Tableau decisions
coincide with semantic enumeration on 28 sequents (domains 1–2).
A by-product: ¬∀yP ⊭ ∃y¬P even as a rule — the second quantifier bridge
that needs ground, symmetric to ¬∃ ⊭ ∀¬ (negation hides Z in both directions).
The finite-domain quantifier tableaux are now **kernel-checked** (Lean
module `ZQuant`, zero axioms): over a finite domain the quantifiers are
strict folds expressible in the certified language (∀ as a conj-fold,
∃ as a disj-fold — on a singleton domain both collapse to the J_T guard
φ∧φ of §3.6), the n-ary signed rules are theorems about the folds
(`cover_allF_T/F`, `cover_exF_T/F`), UI/EG hold in membership form over
the whole language (`ui_mem`, `eg_mem`), and eight battery verdicts —
including the failing drinker and quantified LEM — are kernel
evaluations of the certified engine itself.

**Arbitrary domains: parameter tableaux (MEASURED + Lean).** Over arbitrary
domains the finite unfolding is unavailable; the standard cure —
parameter (free-variable) tableaux with γ/δ rules — carries the
zero-trust sign discipline over exactly:

    γ (reusable, every parameter):  T:∀xφ → T:φ(c)    F:∃xφ → N:φ(c)
    δ (fresh parameter, once):      F:∀xφ → N:φ(c*)   T:∃xφ → T:φ(c*)

Fresh witnesses appear exactly where the propositional calculus allows
weak signs (F-polarity) or demands a strict witness (T:∃). Status,
honestly split: **soundness is proved for the rules and the search in
the Lean port (§27; the classical rule F:∀ only outside the corpus) and
measured for this engine** — every sequent the engine proves is re-checked by total enumeration over finite domains, every
saturated open branch yields a countermodel that is verified by
evaluation (battery of 13: UI/EG, distribution, quantifier bridges,
swap and its failing converse, the failing unguarded drinker and
quantified LEM — all 13 verdicts confirmed).

**And the axiom tier of the four rules themselves is now measured, before
the port rather than during it** (`ZParamSound.lean` for three of them,
`inventory/ПАРАМЕТР-ЯРУС.py` for the fourth). Both γ rules and the δ rule
for `T:∃` are sound on the EMPTY axiom list: a universal delivers every
instance, `¬∃ → ∀¬` is constructive, and eliminating an existential to
interpret a fresh parameter chooses nothing. The fourth, `F:∀xφ → N:φ(c*)`,
is not: to interpret its fresh parameter one needs an instance that is not
strictly T, and the premise gives only that not every instance is — which is
`¬∀ → ∃¬`. Proved classically it carries `propext, Classical.choice,
Quot.sound`. *Per-point decidability does not rescue it:* `V` has decidable
equality, so each `φ(d) = T` is decidable, but the quantifier over an
arbitrary domain is not — the obstruction is the survey of the domain, which
is what this logic declines to call an act everywhere else. *And the split
falls where §6 already said the logic breaks:* `¬∀yP ⊭ ∃y¬P` is listed above
as the second quantifier bridge that needs ground, so the calculus's own metatheory
needs, at exactly one rule, the step the object logic refuses. The classical
proof is kept OUT of the corpus rather than exempted in the audit — the
corpus carries one invariant this paper leads with, and an exemption added to
silence one alarm is where the next one hides; it lives in
`inventory/probes/` with a stand that fails in BOTH directions, red if that
rule ever becomes constructive (a finding, not a nuisance) and red if any of
the three stops being clean. What is NOT claimed is that no choice-free route
exists: it is not found by the standard argument, and that is all the
measurement says.

**Completeness splits in two, and its finite half is now a theorem on
the empty axiom list** (E54, `ZParamHintikka.lean`). The standard
Hintikka-saturation argument for finitely-valued signed tableaux [27]
has two halves: a run that STOPS OPEN yields a countermodel read off the
open branch, and a run that NEVER STOPS yields one on an infinite
domain. The first is proved: `stuck_refutes` — for closed Γ and φ, a
`stuck` run of the engine with δ₂ exhibits a total model over `Nat`
making every premise T and φ not T. The model is finite (its values are
the parameters on the branch, every natural normalised onto them, so the
universal quantifier is a fold and totality is COMPUTED), and it is not
classical: an atom carrying only a weak sign, or none, takes the mark Z
— the bridge `¬∀xP ⊢ ∃x¬P` is refuted with `P(c*) = Z`. Each rule
is read backwards through the tables, and the cell the proof stands on
is `Z ∨ Z = F`: under a Kleene lift the weak-sign rule `F:(φ∨ψ) ⟹ N:φ,
N:ψ` would not be complete. And δ₂ — classical in soundness, above — is
FREE in this direction: one instance under N refutes the universal by
determinism (`holds_det`), with no `¬∀ → ∃¬`. One rule, classical one
way and constructive the other; that asymmetry is the measurement. The
second half stays argued, with its parts named: a fair strategy (the
engine has one since E54, §27), König's lemma, and a total model over
an infinite domain — the survey ZTL declines to call an act, the same
step δ₂'s soundness costs. Two honest FO phenomena appear on cue: on invalid sequents whose branches spawn witnesses forever
(the unguarded drinker; the converse quantifier swap) the tableau does
not terminate and invalidity is certified by a finite countermodel
instead; and FO-ZTL is **undecidable** — the J-guard translation
P ↦ P∧P (§3.6) makes every atom classical, embedding classical
first-order validity (the guarded drinker is ZTL-valid and needs the
classic two γ-rounds). The tableaux give semi-decidability, as
classically.

## 7. Limitations and honest caveats

* No new three-valued functions exist or are claimed (functional
  completeness — Finn); the contribution is the choice of primitives
  and the principle. Positively: the chosen primitives generate the
  whole external clone (§3.6), so ZTL is the external layer presented
  by different primitives — its abstract metatheory (algebraizability
  included) is a matter of verification, not invention.
* "Deviation from classical logic" is merchandise here, not defect: on
  classical inputs the deviation is zero (C-extension); all exotica is
  the price of the policy toward Z.
* The fourteen refutations of §3.1 are not negotiable item by item: they
  are consequences of three fixed design forks (¬Z=F; greedy collapse;
  Z↔Z=F); extending any of the fourteen laws to the mark requires flipping
  a fork (see §3.5).
* ZTL proves nothing about verified data that classical logic does not
  (`law_all_iff_classical`, `evalF_agrees`), and nothing further is true there: classical
  propositional logic is complete on two-valued data. Its strength over
  classical logic is in the marked language and is a theorem (§10, `ZStrength.lean`):
  strictly more laws where a law carries its marking, each
  implying the classical law — laws of the matrix; how far their T may be relied on
  with dirty atoms is graded by the judge (§10). As a decision procedure over marked
  input the hereditary verdict is strictly dominant over every classical substitution
  under the dirty criterion (§10, `ZSpeaks.earned_of_forced`,
  `ZDirty.substitution_of_earned`, `ZSpeaks.grant_strict`). The strength theorem is
  proved; the dominance is proved for the verdict it is stated for, and also measured
  on the pool; neither is merely argued.
* The 212 validities of the depth-≤2 pool over marked valuations, beside
  the 584 over verified valuations, measure the price named in §10 — fewer
  formulas hold on every valuation once the dirty are admitted — not
  a loss on verified data. On the wider domain the comparison is with
  external Bochvar's 548 (the default itself keeps all 584 by substitution),
  and the 336 are exactly what Bochvar grants on ignorance.
* The Suszko reduction is not escaped — nothing escapes it. It is not
  needed above the atoms, because every connective already returns a
  verdict (§4).
* Three grades of claim run through the paper and are kept apart: Lean
  (kernel-checked, empty axiom list), MEASURED (machine enumeration over a named
  pool) and argued. The dominance of §10 is a Lean theorem for the hereditary
  verdict and is also measured on the pool and on the sink exhibit; the strict
  dominance of the hereditary grade over the judge's grant is measured only (§10).
  The theorems are the Lean objects named beside each claim.
* ZTL owns no physical clock: duration, tense and "how long" are
  outside its axis; the only clock is the arrival of ground (§21).

## 8. Machine verification in Lean 4

The core is ported to Lean 4 (v4.29.1, no mathlib): the connectives are
generated by the lift (tables are not postulated — computed), the anchor
cells are turned from postulates into theorems, the twelve laws that hold
on the mark and the fourteen `*_needs_ground` refutations, semantic MP, the greediness theorem, the homelessness of
the liar (∀v, ¬v ≠ v), the isZ detector and the quantifier UI/EG
asymmetry — all proven.

**Axiom status: the empty list, audited exhaustively.** `#print axioms`
over the whole corpus returns "does not depend on any axioms": no
Classical.choice, no Quot.sound, not even propext; pure computation.
This is the strictest possible tier.

The claim used to rest on hand-placed prints — 158 of them at the time, against the then-current corpus of 371 —
with the rest covered transitively — a sound argument (a lemma carrying
an axiom infects every theorem that uses it), but an argument, and one
that an unused orphan theorem would escape. It is now a measurement:
`inventory/axiom_audit.py` extracts every theorem name from every
module, generates one `#print axioms` per name, and fails if a single
line reads otherwise. **1194 of 1194 clean**, re-run by CI on every push
(2547 of 2547 at v2.1.3, the repository having grown).
The same stand refuses a module that carries theorems and is built by no
target — the failure mode that let one module (`QuantumWitness.lean`) go
unchecked by any automation until 2026-07-20. Three modules of the corpus
— `Layering`, `RelianceBridge` and `ZReconverge` — serve a downstream
consumer's reliance layer (whether a proof, and a fan-in of proofs, is
eligible for reliance); they are counted and audited here, and not
discussed in this paper.

**New in v2.1.6** (empty axiom list). `ZDirty.lean`: a characterization of the tables —
each ZTL table is the only table for its classical function that is decisive (never Z), sound
(T only where every reading of the dirty arguments gives T) and maximal (T wherever that holds)
(`lift1_characterized`, `lift2_characterized`) — for the lifted tables: the primitives and every
lift of §2, not the four compositions of §2; this restates the definition of the lift as three
properties. ZTL can express "p is established" and "p is marked" inside the language (`ztl_says_evidence`).
(Earlier versions also proved here three comparisons with strong Kleene — `ztl_unique_compositional`,
`verdict_everywhere_excludes_de_morgan`, `kleene_cannot_say_established`; they were stated through a Kleene
evaluator and were removed with it, 2026-11-22.) `ZComplete.lean`: in the language with the constants ⊤ and ⊥,
every function from the values (T, F or Z) of a finite list of atoms to {T, F} is a ZTL
formula, its J-DNF (`ztl_expressively_complete`; earlier proved for one atom and measured for
two), and Craig interpolation holds for every entailment φ ⊨ ψ (`ztl_interpolation`; with no
shared atom the interpolant is a constant; the constant-free case is §3). `ZClone.lean`: with
the constants, each of the four directional connectives generates the clone of ¬, ∧, ∨ and
none of the twelve others does (`directional_complete`, `nondirectional_incomplete`) — Finn's
completeness landscape of §3.8, checked in the kernel. `ZSpeaks.lean`: the judge's
dispositions (§10, §19). `ZBochvar.lean`: the translation ζ of ZTL into Bochvar's external logic B^e and back — every
ZTL formula has the value of its image (`zeta_exact`), every B^e formula that never takes ½ has the value of some ZTL
formula (`external_is_ztl`): by the functions computed, ZTL is the two-valued fragment of B^e in another basis. The
corpus at v2.1.6 was 2,809 theorems across 149 modules. `ZStrength.lean` (v2.1.7): a law as a
formula under a marking; the all-verified layer is classical logic (`law_all_iff_classical`),
every law implies the classical one (`law_implies_classical`), the layer of unverified atoms
is neither empty nor a copy (`lnc_none`, `layers_differ`) — §10. `ZRead.lean` and `ZForced.lean`
(v2.1.7, 2026-11-22): the dirty reading and the forced outcome, with the connective rules derived (§2, §19); and
`ZGround.lean` rewritten for grounding by classics first (§9). The corpus at this version: 6,305 theorems across
317 modules, every one on the empty axiom list (`inventory/axiom_audit.py`, 2027-01-01; of the
modules added since v2.1.6 this paper uses `ZStrength.lean`, `ZRead.lean`, `ZForced.lean` and `ZSolver.lean`).

**The temporal modules** (v1.2): `ZTime.lean` — the verification tree,
with absorption, arrow and ladder-inclusion proven structurally for
every formula and marking; `EpochBoundary.lean` — the epoch boundary
theorem and the separation witness (§§21–22). Both self-contained,
both on the empty axiom list, both verifiable from zero by a bare
`lean` call.

**Part II** (same file): the entailment rule battery (11 hold here — modus
ponens is Part I's semantic MP — + 2 refuted on the mark, `rule_dn_elim_needs_ground`
and `rule_taut_concl_needs_ground`, including the split contraposition-rule vs contraposition-law),
no-gluts, non-monotonicity of the greedy register in the information order, the absence of a greedy carousel
model (all 9 pairs), and the computed revenge bullet. (The Kleene register and "the liar's home" in it,
`knot Z = Z`, were removed from the core, 2026-11-22: ¬Z = Z contradicts ZTL's own table.)

**Part III — the tableau pillars over the whole language.** An
inductive formula type Fm with evaluation; **pillar 1**: greediness is
proven for the entire language (every compound formula is T/F-valued
under every valuation — by constructor analysis, not by battery);
**pillar 2**: the preimage coverage of each of the 12 tableau rules — as
⟺-theorems for arbitrary subformula values (`cover_*`).

**The trade certificate (lean/TableauCert.lean).** The tableau engine
is formalized in full: working rules over the generating basis
{¬,∧,∨} (weak signs only in F-polarity), atoms handled by constraint
intersection, the heavy connectives →,⊕,↔ reduced to the basis by the
identities that hold on the mark (imp_def/xor_def/xnor_def — theorems of the core).
Proven:

* `closes_iff` — **soundness and completeness**: the tableau closes ⟺
  the signed nodes are unsatisfiable (induction on weighted size, for
  all formulas);
* `tproves_iff` — **the entailment certificate**: Γ ⊢ φ by the engine ⟺
  every valuation making the premises T makes the conclusion T.

Six smoke runs of the certified engine coincide with the measured
results (⊬ p→p, MP ⊢, ¬(p∧¬p) ⊢, ⊬ LEM, contraposition-rule ⊢,
¬¬-elimination ⊬). **The certificate's axiom status: the empty list** —
same as the core. This was achieved by disinfecting every known source:
structural recursion on fuel instead of well-founded recursion (the WF
machinery pulls in propext/Quot.sound), signs as functions V→Bool
instead of lists (Lean core's list-membership decision procedure
carries propext), a recursive satisfaction predicate instead of
∀-membership, combinator chains of Iff instead of rewriting by
equivalences (rw with an Iff applies propext), and hand-rolled Nat
arithmetic instead of omega (omega carries propext and Quot.sound).
**The native engine (TableauCertN.lean):** the engine with the native
signed rules for →,⊕,↔ is certified by the same induction
(closesN_iff), and the theorem engines_agree shows both engines return
identical verdicts; the former footnote about their equivalence is
closed by a theorem. Additionally (all with zero axioms): the Lean port
of marked sets (§12: a mark earns membership nowhere; a marked set is
not provably a subset of itself; {Z,Z}≠{Z}; |{Z}|=[1,1]) and a corpus of
facts — domain-2 quantifiers (∀=zand, ∃=zor: the UI law holds; EG,
¬∃⊭∀¬, ¬∀⊭∃¬, quantified LEM, the drinker — need ground) and dynamics (liar
period 2 and carousel period 4, both on classical values, the carousel with no fixed points, Curry homeless
greedily, cycle parity for lengths 2/3, the Yablo-3
truncation with exactly one model, the nullity of the crocodile's
deal). **The algebraic passport (`ZAlgebra`, zero axioms):** the
J-indicators, unary expressive completeness as a single theorem over
all 8 target tables, the full deduction theorem for E over the whole
language with premise lists (`ddt_E`), all Blok–Pigozzi witnesses
(Δ-spec, reflexivity, detachment, congruence for the six connectives,
the truth equation, condition (iv)), the failure of
self-extensionality, the substitution lemma and structurality of ⊨
(`entails_structural`). **The sequent reading (`ZSequent`, zero
axioms):** cut admissibility on top of the engine certificate
(`cut_admissible`), admissible weakening, derivable identity — the
semantic cut elimination of §5, kernel-checked. **Quantifier tableaux
(`ZQuant`, zero axioms):** finite-domain quantifiers as strict folds,
the n-ary signed rules as preimage-coverage theorems, UI/EG in
membership form, and the battery of eight tableau verdicts as kernel
evaluations of the certified engine (§6). **General Knaster–Tarski
(`ZGround`, zero axioms):** the stable step — classics first — over the whole language,
its monotonicity, the least fixed point by bounded iteration, and the
absoluteness of the grounded part (§9). **The readings (`ZRead`, `ZForced`, zero axioms):** the dirty reading
`rd`, EARNED / REFUTED and the two classical verdicts defined by it, their persistence under new data, and the one-pass count
proved equal to the reading (§2, §19). **Expedition twins (`ZExped`,
zero axioms):** streams — the equality atom never earns T, one finite
witness earns apartness and it persists, Cantor's diagonal earns strict
non-membership against every registry entry (§13); one marked pair
collapses the injectivity certificate for every function including the
identity (§14); for a sample, interval decorrelation and unearned
self-identity of a nondegenerate mark, and for a number, one assignment per
name with `m == m` and `m − m == 0` forced (§15); Dempster–Shafer thresholds (§16); atom
verdicts as □/◇ thresholds with the ¬¬-cell separating the local
ladder from global supervaluation (§17). The certified language now carries the
constants ⊤/⊥ (the engines and both certificates extended, the
sequent/quantifier/algebra modules unaffected), which closes the last
expedition remainder: **Russell's grounding half is kernel-computed**
— `lfp RUSSELL = [F,F,T,F,T,F,F,F,N]` by the certified iteration of
§9: eight membership facts ground, exactly R∈R stays undetermined (N), the quarantine
(`russell_grounded`, `russell_verdicts`); ⊢ ⊤, ⊥ ⊢ φ and ⊬ ⊥ run
through the certified engine. **The receipt trio (`Receipt`, `Linear`, `LabelExact`, zero
axioms):** the label's completeness for the forced outcome and for the verdict, the
no-loss theorem at multiplicity ≤ 1, and the label's exactness on
linear claims with a proved counterexample showing the hypothesis is
load-bearing (§19). **The stitch (`bridge.py`):** one questionnaire, two
engines — 611 kernel-computed answers (the greedy tables and the forced-outcome rules cell by cell,
the label battery of §19,
the J-operators, E and Δ, certified-engine verdicts on a shared
propositional and quantified battery with constants, the stable lfp of the
zoo up to the nine-fact Russell system, Curry and the strong liar included) compared mechanically against
the Python stands on every regression run: zero divergences. Two further disinfection
pitfalls surfaced here: an overlapping wildcard row in a match taints
the DEFINITION itself with propext through the compiled matcher
(invisible to theorem-level axiom prints — the then Kleene tables `kand`/`kor`, and since 2026-11-22 the
phase order `phLeq`, were rewritten with explicit cells, and the corpus now prints definition-level axiom
checks too), and core's `List.length_map`/`length_replicate` are
simp-proved and carry propext — replaced by hand-rolled inductions
(likewise the core Int order lemmas, omega-proved: general interval
statements live over Nat, Int stays for computation).

## 9. Quarantine as a fixed point: grounding by classics first (MEASURED + Lean)

The quarantine flag of fork 2 in §3.5 is formalized à la Kripke. A system of sentences with a truth predicate
(λ: ¬Tr(λ) etc.); the "jump" J re-evaluates the sentences under the current valuation; fixed points of J are
self-consistent valuations; the iteration from "nothing determined" reaches the least fixed point, and the
sentences it never determines are the quarantine. The frame is Kripke's; what this section fixes is the STEP —
"has this sentence become determined?" — and it is ZTL's own rule, not a borrowed table:

**Classics first** (curator's decision, 2026-11-22). A sentence becomes determined T (F) when its definition is
classically true (false) under EVERY classical value of every atom it mentions that is still open — an own
sentence not yet determined, or a foreign dirty input — one value per atom. This is ZTL's generating principle
("T only if forced under every classical reading") applied with one value per atom, i.e. the supervaluation
scheme (van Fraassen 1966; Kripke 1975 offers it beside strong Kleene). If classics gives no answer, the sentence
is not grounded, and the VERDICT on it is ZTL's greedy table. An own sentence not yet determined is in the
solver's phase N ("not yet computed" — §10: never a truth value, never an input of a table); a phase that never
resolves hardens, after the fixed point, into the quarantine mark Z.

One value per atom is the *stable* reading of §2 and §10. It is not ZTL's VERDICT — the verdict reads every
occurrence on its own, through the greedy tables — but a grade: the judge reports it (UNEARNED, CLASSICALLY TRUE or UNEARNED, CLASSICALLY
FALSE, §19), and this step uses it to settle self-reference. The two can differ on one formula, by design.
`ZGround.foreign_irrelevant_lfp` is the case: S ≡ J ∨ ¬J with J a dirty foreign input is grounded T, because
J ∨ ¬J is classically true for either value of J — grounding settles the self-reference *classically, one value of J* — while
ZTL's verdict on J ∨ ¬J itself stays F: excluded middle on a mark (§3.1; the judge: UNEARNED, CLASSICALLY TRUE).

Versions up to 2.1.6 used strong Kleene's tables for this step ("the lazy register", ¬Z = Z). That register is
removed from the instrument and from the Lean corpus (`ZTL.lean` no longer defines it). The reason is the
curator's: ¬Z = Z contradicts ZTL's own table (¬Z = F); the role it played — "not yet computed" — is the phase N,
for which ¬N = N is unobjectionable, and N is now a separate type (`ZGround.Ph`) that cannot be confused with the
mark. The replacement also corrected one result (§11: Curry with ⊥ := s∧¬s) and moved three cases from INTRINSIC
to GROUNDED (below).

**Enumeration results** (`fixedpoint.py`; the zoo: liar, truth-teller, Jourdain's carousel, the even cycle, a
grounded chain, the avenger ν ≡ ¬ν ∨ ¬(ν↔ν) of §3.4):

1. **The greedy jump is non-monotone** in the information order (witnesses found on every system except the
   truth-teller, whose jump is the identity) — the
   Knaster–Tarski argument does not apply to it, and it is not used to ground.
2. **On odd cycles the greedy jump has no fixed points at all**; the iteration oscillates: liar — period 2
   (F→T→F...), carousel — period 4 (FF→FT→TT→TF), avenger — period 2. The oscillations of revision theory
   (Gupta–Belnap) arise here not as a postulate but as the behavior of the greedy iteration; the passport records
   them as the second axis.
3. **The stable step is monotone** (more determined sentences only narrow the completions) and has a least fixed
   point everywhere: grounded sentences receive classical values, paradoxical ones stay N. A sentence that is
   classically constant is grounded by its FORM in one step: the strong liar σ ≡ ¬σ∧σ is F, the revenge sentence
   μ ≡ ¬(μ↔μ) is F, the Henkin-style h ≡ (h→h) is T — whatever they are. The avenger ν is not classically
   constant (its definition reduces classically to ¬ν) and stays N.
4. **Verdicts are greedy, read over the finished point** (with the unresolved phase hardened to Z): the content of
   the avenger ¬Tr(ν) ∨ isZ(ν) evaluates greedily to T while ν is denied truth — the "bullet" is paid inside the
   formal construction, not by a disclaimer.

**Conclusion of this stage.** Grounding and verdicts are two roles of ONE principle: grounding asks whether
classics forces a value (two outcomes plus "not forced"), the verdict asks whether ZTL may sign now (two
outcomes). Both are decided in one place in the code (`zread.stable` / `ZGround.evalS`); neither uses a table
other than ZTL's.

**The quarantine passport (MEASURED).** The phase alone is blind: the liar and the truth-teller both stay
undetermined. The passport cures the blindness without touching the logic — verdicts, tables and greediness are
intact; it is solver-side metadata computed per strongly connected component of the dependency graph. Kinds:
**PARADOX** — no act settles the sentence, and the fault is in its own loop (odd cycles; the
greedy oscillation period is recorded: liar 2, carousel 4) — the refusal is *permanent*; **INTRINSIC** — exactly
one classical model exists, yet the stable step does not reach it (since grounding reads classics first, this
occurs only in loops of two or more sentences; a single sentence with one model is grounded by its form);
**UNDERDETERMINED** — classical models exist (≥ 2: even cycles, the truth-teller) — the refusal stands *until
stipulation*; **INPUT** — a plain dirty datum — the refusal stands *until verification* (§19); **DOWNSTREAM** —
inherited quarantine with the culprits listed (the provenance of refusal, §14 again), *conditional* if some act settles the
sentence and *permanent* if none does. An act cleans a dirty input, or stipulates a loop, or a part of it, by values its definitions agree with whatever the rest
turns out to be. The kind is given to each sentence by itself, not to the loop: in a ≡ b ∨ u, b ≡ a → ¬b the liar is b, and u = T settles a; and x ≡ L ∨ u under the
liar L is conditional, though its culprit never will be settled. (v2.1.8 and earlier gave one kind to a component, and a sentence under a paradox was always permanent; an adversarial
review found it on 2027-01-01. MEASURED since, against a reference that says by definition what an act can settle: some 434,000 random systems of up to five open sentences and 10,500 loops of six and seven, no difference. A system too large to be searched is
reported as not examined, and then called neither. Theorems, zero axioms, `ZSettle.lean`: the liar is never settled, whatever stands beside him (`liar_never`); what reads him may be (`beside_the_liar`); two agreements that do not contradict
each other are one (`agree_join`); dropping what does not agree finds the largest one (`largest`).) A sentence over a dirty
input that classics cannot settle — S ≡ ¬J with J dirty — is DOWNSTREAM, waiting on J, while its verdict is ZTL's
(¬Z = F; the judge: F, OPEN). The operational content is the **stipulation theorem** (MEASURED totally on a mixed
zoo carrying every kind at once, with the grounded part untouched), stated for a loop that reads no open sentence outside it: it has classical models
(INTRINSIC or UNDERDETERMINED) iff stipulating any of them grounds it cleanly, and it has none (PARADOX) iff every decree of the whole
contradicts one of its definitions. The passport is thereby a *biography* of the mark — **born** with
the datum (INPUT — lifted by verification), **hardened** out of a solver phase that completed without resolving
(INTRINSIC — lifted by the forced stipulation; UNDERDETERMINED — by a chosen one; PARADOX — by nothing), or
**inherited** (DOWNSTREAM — lifted with the culprits that matter to it, which need not be all). "Completed" is a theorem, not a hope: the iteration
provably terminates within n+1 steps (§8, `ZGround`), so the phase N always dies — the liar is never "still
computing"; what is eternal is not the process but the refusal. The parity theorem of §11 re-derives through the
passport, and Russell (§18) reads, unchanged: R∈R — PARADOX, permanent; the twin S∈S — UNDERDETERMINED; eight facts
grounded. Yablo (§11): every finite truncation has exactly one model, and it is the model F…FT, at every n
(`ZYablo.trunc_grounded`: existence `trunc_exists` and uniqueness `trunc_unique`), the infinite system
admits no verdict assignment (`yablo_greedy_homeless`), and the stable step never determines any of its sentences
(`yablo_never_determined`).

**What a known result says of its inputs (`zdetective.py`; `ZDetective.lean`, zero axioms).** The passport looks from the definitions forward. The opposite question: a
claim's result is known from outside; what were its dirty inputs? If every other value of an input is ruled out, the input had the one that is left (`recovered_right`); two values ruled out together
did not occur together (`tie_right`). A result that comes out whatever the inputs are says nothing of them, a claim the judge grants over its dirty inputs, EARNED or UNEARNED, CLASSICALLY TRUE, included
(`forced_says_nothing`, `earned_says_nothing`), and one that comes out in more than half of the fillings fixes no single input (`common_result_pins_nothing`), though it may still exclude a
pair (`common_result_may_strike_a_pair`). If no single value per input gives the result and the reads gave it all the same, two reads of one input in the formula differed (`someone_moved`): the dirt is caught. All of it
rests on the result being right; a value found this way is a conclusion, not a check, and the input stays Z.

**What need not be checked (`zdetective_plan.py`; `ZPlanKnown.lean`, zero axioms).** When results are known, some checks can be computed instead of made, if each input keeps one value for all its reads and the known results are right; a computed value is a conclusion, not a check. For any test of "enough is known" that passes
once everything is clean, the recursion of `zplan.py` gives the least worst-case cost over all plans, where each next check may depend on the answers so far (`optimal`), and knowing more results never raises it
(`knowing_never_costs_more`). Of three people exactly one took the key: two questions, not three (`key_two_not_three`).

**The architecture, kernel-checked in general form.** `ZGround` (zero axioms) proves, for EVERY finite system of
definitions: the stable step is monotone (`evalS_mono`, from `comps_mono`: fewer open atoms, fewer completions);
the iteration from "nothing determined" ascends and stabilizes within n+1 steps at the least fixed point
(`kt_fixed`, via an information-measure pigeonhole — no classical choice, no well-founded machinery); the least
point lies below every fixed point (`kt_least`); and a sentence grounded in the least point carries the same
classical value in every fixed point (`grounded_absolute`) — quarantine is well-defined, machine-checked. The
cases are computed by the kernel: `liar_lfp`, `truthteller_lfp`, `curry_lfp`, `strong_liar_lfp`,
`foreign_input_lfp` (S ≡ ¬J waits on J), `foreign_irrelevant_lfp` (S ≡ J ∨ ¬J is grounded T, while the verdict on
J ∨ ¬J stays F — above); Russell's nine facts in
`ZExped`. Python and Lean are asked the same 611 questions by `bridge.py` (zero divergences).

## 10. The ontological status of Z: the system's passport

The final and most precise formulation of what has been built:

```
Values:          T, F, Z                (Z, "dirty": the value of
                                          atoms only)
Connectives:     two-valued              (a compound is T or F)
Solver state:    N "not yet computed"    (a computation phase, never a
                                          truth value of the tables;
                                          under self-reference, the phase
                                          grounding leaves undetermined;
                                          the iteration is provably
                                          finite — §9 — and what stays N
                                          hardens into Z)
Reading policy:  local, default deny     (the principle the tables
                                          compute; they are the logic)
```

**ZTL is a three-valued logic whose connectives refuse to lie about the
dirty.** Two-valued connectives do not mean classicality: the entailment
relation is provably different (excluded middle is refuted on the mark,
the deduction theorem is one-directional, ¬¬p ⊭ p — §§3–5). A logic is defined by its
entailment, not by its palette.

**The passport on three axes.** The comparison with classical logic
runs in three different directions at once, and "stronger" or "weaker" said
without its direction loses all three.

* *Classical on verified valuations.* On a mark-free valuation ZTL
  agrees with classical logic formula for formula
  (`ClassicalAgreement.evalF_agrees`): the two-element Boolean algebra,
  with T designated, is a submatrix of the ZTL matrix — where nothing is
  dirty, nothing changes.
* *Equal in strength on verified data; fewer validities over its own
  valuations — the price, named.* Over the wider domain every ZTL validity
  is classically valid, and not conversely:
  `p → p` is a classical tautology and is refuted here on a marked atom
  (`ztl_taut_is_classical`, `not_conversely`). The count must be read
  with its domain named. Over the depth-≤2 pool of §3, classical
  logic and ZTL validate, on mark-free valuations, the same 584 formulas
  (588 entries of the pool list, which counts four tautologies twice) — **the same set, element
  for element; not one classical law fails here where the atoms are
  verified.** The 212 is a count over the *wider* domain, where an atom may
  carry the mark. A law is a claim about every valuation, and ZTL admits
  the dirty ones classical logic cannot take at all; that fewer
  formulas hold on all of them is the price of admitting them — named in
  §3.2, where the deduction theorem runs one way only — and nothing is
  lost on the classical ones. On the wider domain the comparison is with
  external Bochvar, which validates 548 of the same pool (the default
  itself keeps all 584, by substitution): the 336 are what a logic grants when it is willing to assert
  about the dirty.
* *Strict expansion in expressive reach.* The clone is exactly the
  projections plus the external functions — 1 + 8 unary, 2 + 512
  binary, nothing else sneaking in (§3.6, §3.7) — every two-valued binary
  function over the three inputs, against 2 + 16 for the classical default
  "dirty := false", which sees only "true or not", and 2 + 16 for
  ":= true" (measured 2026-09-28). External Bochvar in the J₀ convention is not such a default (in the
  "not true" convention it is the default "dirty := false", §10):
  its own negation reads ¬Z = F where the default reads ¬Z = T, and its
  binary clone is the same 2 + 512 as ZTL's — the two part in seven cells
  (§4), not in expressive reach. The choice is named: Bochvar's external
  operators include Δ₀ "meaningful and false" (ZTL's ¬) and Δ½
  "meaningless" (= isZ); with Δ₀ the external layer has ZTL's clone; with
  the textbook external negation "not true" (¬Δ₁, ¬Z = T) it coincides with
  the substitution default cell for cell, clone 2 + 16. The full logic,
  with its internal, contagious connectives, is wider still: it has
  compounds whose value is the third one, which ZTL's never are. Every uniform classical default (the
  dirty read as F, or as T) yields a two-valued function of the
  three-valued inputs; ZTL defines every such function, as a disjunctive
  normal form over its detectors p ∧ p, ¬p and ¬(p ↔ p); and no uniform
  default defines `isZ` (a default chosen per polarity can — p ∨ ¬p gives
  T, T, F, the complement of `isZ` — and is the one §10's rule shape defeats below). Those external
  functions speak about the **status** of a ground, which classical
  logic has no object to speak about at all — measured on the pool, 1840
  of 2924 compounds are mark-sensitive (§3.1); and single-operator
  completeness moves to the directional kernels (§3.8: NAND and NOR each
  stall; the four directional kernels →, ←, ↛, ↚ are complete alone, with
  ↛ read as the credit detector).

So the one-liner names a direction for each word: **on verified data ZTL is
classical logic; in the language where a law carries its marking it has strictly more
laws than classical logic, each implying the classical one — in that sense it is stronger;
and it is strictly more expressive than any uniform classical default** — identical on
verified data and wider in subject.
And with the heredity check (the hereditary grade, which the judge returns beside its
disposition), **dominant as a solver** over every classical substitution
of the dirty atoms, under the dirty criterion — a theorem since v2.1.5, stated exactly
below; the matrix alone is not.

**The strength theorem (v2.1.7, Lean).** `x == x` and `x === x` are two laws, not one.
So are "φ holds when every atom is verified" and "φ holds when some atom is not". Let a
*marking* say which atoms are verified, and call φ a *law under the marking* when φ is T
under every valuation that puts T or F on the verified atoms; an unverified atom may carry
anything, the mark included. Then, for every formula of the language
(`lean/ZStrength.lean`, twelve theorems, empty axiom list):

* with every atom verified, the laws are exactly the classical laws, in both directions
  (`law_all_iff_classical`);
* verifying more atoms never loses a law (`law_weaken`), so a law under any marking implies
  the classical law (`law_implies_classical`): a law that holds with unverified atoms is
  the stronger theorem, not a rival one;
* such laws exist: non-contradiction holds with no atom verified (`lnc_none`);
* and they are not the classical laws over again: `p → p` is a law when p is verified and
  is not one when it is not (`identity_splits`, `layers_differ`).

Together (`proper_conservative_extension`, `strictly_more_laws`): the classical laws are one
layer of ZTL's laws, kept whole, and there are laws outside that layer. This is the content
of "ZTL is stronger than classical logic", and the only content this paper gives the phrase.
It is not a claim about verified data. There classical propositional logic is complete, a
further law would be false, and `law_all_iff_classical` is the proof that ZTL adds none.
These are laws of the MATRIX — of the tables. How far a T of the matrix may be relied on
while its atoms are dirty is the judge's question, answered by a grade and not by the
theorem: non-contradiction on a dirty atom is a law of the matrix and is UNEARNED, CLASSICALLY TRUE,
not EARNED (below, and `ZSpeaks.lnc_if_stable`). The strength is of the laws; the warranty
is of the verdicts; the two do not compete.

What the twelve are, and what the judge says of them, belongs to the claim (MEASURED
2026-11-13, `audit.py` and `ztljudge.judge`; each of the twelve is also a theorem of
`lean/ZTL.lean`, §3.1). Ten of the twelve are *equalities* —
implication through ∨, the distributive forms of ⊕ and of ↔, ↔ as two implications,
commutativity and associativity of ∧ and of ∨, both distributivities. The two sides take the
same value under every assignment of T, F and Z, so each is a rewriting rule that may be used
on dirty data; and as a formula, left ↔ right is a law with no atom verified. Two are
validities: non-contradiction and the transitivity of →. For those two the judge's report
(§19: verdict, disposition, warranty grade) reads verdict T, grade *hereditary*: the truth is
issued now, before any verification, and no verification takes it back. For the four
validities among the fourteen — excluded middle, p → p, Peirce's law, q → (p → q) — it reads
verdict F, grade *until-verification*: not established until the atoms are verified. That is
the difference between the two groups, and classical logic has no word for it. The
disposition is the same for all six, UNEARNED, CLASSICALLY TRUE: each is true in every cleaning of the
dirty atoms, and none is settled read by read — if the owner changes p between two reads,
non-contradiction itself can fail, and the judge says so. With an atom verified the picture
changes: modus ponens with a verified true conclusion is EARNED outright, whatever the dirty
premise does. The theorem above is about the layers, not about the count of twelve.

A logician may keep "stronger" for an extension that proves more about the *old* domain, and
call this one conservative and more expressive. That is a choice of word; the theorems are
the same under either, and this paper does not argue with it. What that reading has to
account for is §3.9. Strong Kleene never turns doubt into a verdict, and so has no law on
dirty atoms at all: with every atom Z, every formula without constants is Z. ZTL has laws
there, and §3.9 says how they are born: F first — one connective over doubt gives F — and T
only through an F (`ZOrigin.lean`). Non-contradiction on a dirty p shows it: ¬p is F,
p ∧ ¬p is F, and its negation is T. Classical logic has no counterpart of this order: its
negation is an involution, and the question of which value comes first does not arise there.
"Classical logic with a wider input" names the new layer; it does not say where the truth in
it comes from.

**The relation that does hold, and its name.** Those three axes answer
"which is the larger logic". They do not answer the question an engineer
actually asks, which is whether the other logic could be used instead.
That question has a sharper answer, and a standard name. Consider the
shape the tool builds for every sink it finds (§19): `safe := ¬Tr(tainted)
∨ Tr(sanitized)`, with a parameter arriving from the network. ZTL returns
three outcomes — earned, refuted, and *open with the missing ground
named*. Classical logic has no third outcome, so the dirty case must
be mapped onto one of the other two by a default, and **both uniform
defaults grant the pass**: `¬F ∨ F = T` and `¬T ∨ T = T`. The "cautious"
default is the dangerous one here, because caution is a property of the
atom's polarity rather than of the analyst's intent. Nor does choosing per
polarity rescue it: in `(¬tainted ∨ sanitized) ∧ (tainted ∨ logged)` —
an ordinary rule shape — the first conjunct needs `tainted` true to avoid
a free pass and the second needs it false. Up to v2.1.3 this paragraph concluded
"no conservative default exists", and from it that ZTL strictly **dominates**
classical logic as a decision procedure, "and none the other way round". **Both are
withdrawn in v2.1.4.** A conjunction is refused when either conjunct is, so the
per-atom choice tainted := T, sanitized := F, logged := F refuses that rule, and
tainted := T, sanitized := F refuses the bare sink: on these rules what fails is only a
*uniform* default. (A per-atom choice is no general substitute for the mark either:
on p ∨ ¬p every classical assignment grants, while ZTL refuses.) And the other way round does exist: on ¬¬p with p dirty
the matrix grants T where "dirty := false" refuses, and the cleaning p := F overturns
the grant; on ¬(tainted ∧ ¬sanitized), the sink rule rewritten by the classical equivalences of De
Morgan and double negation, the matrix grants T with both atoms dirty. So the matrix alone does not dominate. **The checked verdict does, and this is proved
(v2.1.5, `lean/ZDirty.lean`, empty axiom list).** Take as the criterion of a right
answer the one this paper adopts: a grant is right iff the dirty reading earns it,
that is, iff the formula is true under every reading of its occurrences — the forced T, EARNED
(`ZRead.earnedR`). This criterion is the JUDGE'S: it asks which verdicts may be relied on while the
atoms are still dirty, and it is not a criterion for laws of the matrix. By it, the T of
non-contradiction on a dirty p is not a right grant of EARNED, though ¬(p ∧ ¬p) is a law of the
matrix with no atom verified (`lnc_none`); the strength theorem above stands untouched. Call φ *hereditarily true* at v (Lean `Earned`; the
judge's EARNED of v2.1.5, a weaker thing than its EARNED since v2.1.6) if it is T at v and under every refinement of the marks. Then for every
valuation v, formula φ and classical substitution σ of the dirty atoms (uniform, like
"dirty := false", or chosen atom by atom):

> (a) forced T ⇒ hereditarily true (`ZSpeaks.earned_of_forced`: readings only narrow under refinement, `rd_mono`, and the
> matrix never refuses what every reading grants, `never_stricter`);
> (b) hereditarily true ⇒ σ grants (`substitution_of_earned`: a substitution is a total refinement).
> So if the right answer is to grant, the judge grants, by (a); if the right answer is
> to refuse and σ refuses, the judge refuses, since by (b) a grant of the judge would
> make σ grant. Wherever σ answers right, the judge answers right. Strictly: whatever
> value σ gives a dirty p, it grants one of p, ¬p, which the judge refuses and the dirty
> reading does not earn (`ZSpeaks.grant_strict`).

The hereditary verdict is not always right: ¬(p ∧ ¬p) is hereditarily true on a dirty p, yet not forced — a reading of its two
occurrences makes it false (`ZTopology.not_a_and_not_a_not_forced`) — and there every substitution grants it too. Since
v2.1.6 the judge reports it as UNEARNED, CLASSICALLY TRUE (`ZSpeaks.lnc_if_stable`), below.

MEASURED on the regression pool, 14,530 cells with a dirty atom, against the two
uniform substitutions, for the hereditary verdict: right and "dirty := false" wrong in 4,408 cells,
"dirty := true" wrong in 5,638, and the reverse zero for both, as the theorem requires; for the matrix alone the reverse counts are 1,458 and 1,606. Dominance
is relative to the criterion: under the stable one (a grant is right iff every cleaning
grants) the hereditary verdict refuses p ∨ ¬p, which "dirty := false" rightly grants; since
v2.1.6 the judge reports it, as UNEARNED, CLASSICALLY TRUE. On verified
data ZTL is classical logic (`evalF_agrees`); every refusal of the matrix is witnessed
(§2); a grant survives every cleaning where no dirty atom stands under a negation, in an
antecedent of →, or under ⊕ or ↔ (`no_gift` with `negFree`, a sufficient condition), and where it
does not, the warranty grade says so:
not hereditary.

**Since v2.1.6 one label carries both criteria** (`lean/ZSpeaks.lean`, empty axiom list). The forced T and
truth in every cleaning are the compositional and the thorough semantics of three-valued model checking [48, 49];
ZTL's verdict, which separates ON CREDIT from OPEN, is the third reading:
EARNED holds by both, UNEARNED, CLASSICALLY TRUE by the stable one only, ON CREDIT and OPEN by neither.
The stable reading is not ZTL's VERDICT. It is a grade: the judge reports it, and UNEARNED, CLASSICALLY TRUE
states what holds under it as a condition still to be verified; the grounding step of §9 uses the
same one-value-per-atom reading to settle self-reference. EARNED is the forced T, by definition
(`earnedR`). Under the criterion above it is never a wrong grant, and by that criterion one pass of
the reading is already the perfect decider: the judge's EARNED is that pass (`foC_eq_fo`), and ZTL adds
nothing to it *as a decider of the dirty criterion* — a question about warranty. What ZTL adds over
classical logic is in its laws (the strength theorem above), which this criterion does not measure.
UNEARNED, CLASSICALLY TRUE: the reading does not force T, but every completion of the dirty atoms does —
the claim is true once every dirty atom is verified, to either value; for a claim about the world,
if each dirty atom stands for one fact at all its occurrences. For a formula about the mark itself
the cleaning decides: on a dirty p, isZ(p) = ¬(p ↔ p) has ZTL's value T and is UNEARNED, CLASSICALLY FALSE
(after cleaning, p is not dirty), and p ∨ ¬p ("p is established") has the value F and is UNEARNED, CLASSICALLY TRUE. The dispositions read a claim through the readings and the cleanings — classics first, decided in one place
(`zread.settle`, which calls `zread.stable`); ZTL's verdict
is reported beside them, and on such formulas the two differ by design. The judge names the
repeated dirty atoms: enough for that, not necessarily the fewest ((r ∨ r) ∨ ¬(p ∧ ¬p) names r
beside p). REFUTED and UNEARNED, CLASSICALLY FALSE mirror them; ON CREDIT is T now with the completions
disagreeing, OPEN not T now with the completions disagreeing. Both say how the completions stand, so neither
is said unless something checked says how the completions stand. Where too many repeated dirty atoms meet at one node
of the formula (more than the cap of `zreach`, the pass that decides the cleanings), our conflict-driven searcher
`zcdcl` looks for a completion each way and for a refutation; a completion is re-evaluated by the judge and a
refutation is an LRAT certificate checked by the twin of `ZLrat.check` (proved sound on the empty axiom list). What it
does not bring within its limit leaves the claim UNSEARCHED, its verdict still given (2026-11-30; ZFL's validator
refuses such a claim before the judge, so only a direct call of the judge meets it).
The judge's grant (EARNED, or "UNEARNED, CLASSICALLY TRUE": a grant by the stable criterion only) is exactly classical evaluation over all completions (`grant_iff_enum`). Under the
dirty criterion every UNEARNED, CLASSICALLY TRUE is a wrong grant — wrong as a warranty of the reading, not a
failed law: the laws of the matrix among them, non-contradiction first, remain laws; under the stable
criterion every one is right; the label says which criterion a grant needs. Wherever a classical substitution of the
dirty atoms answers right by the dirty criterion, so does the judge's grant
(`grant_right_where_substitution_right`), and strictly (`grant_strict`: on a dirty p the
judge grants neither p nor ¬p, while every substitution grants one of them).

**A measure other than EARNED (v2.1.8, `lean/ZSolver.lean`, empty axiom list).** In the statement above an answer
is right when it agrees with EARNED, so a reader may object that the judge is measured by itself. Take instead a
measure that names no verdict of ZTL. A *check* of v keeps what is verified and gives every dirty atom a value, one at
all its occurrences. A yes to φ is *safe* if no check makes φ other than T (safety is thus of the one-value kind; see the end of this passage). A *guess* assigns to every marking one of
its checks and answers by the value of φ there; "dirty := false" and "dirty := true" are guesses. Then

> (a) the judge says yes (EARNED or UNEARNED, CLASSICALLY TRUE) to exactly the safe claims (`yes_iff_safe`), and keeps
> the yes after any further check, a partial one included (`yes_kept`);
> (b) every guess says yes to every safe claim too (`guess_yes_of_safe`), but for every guess there is a claim, p or ¬p
> with nothing verified, to which it says yes, which a check overturns, and to which the judge does not say yes
> (`guess_errs`). Together: `judge_dominates`.

*Proof.* A claim is safe iff every completion makes it T, and that is the judge's yes (`grant_iff_enum`), which was built
to answer this question: what (a) adds is that it does. A guess is one of the completions. A completion of a refinement of v is a completion of v, hence `yes_kept`. With nothing verified a
guess gives p the value T or F; it then says yes to p or to ¬p, and the opposite value overturns it. ∎

The scope is in the word *guess*: it may look at the marking and treat the atoms differently, but not at the claim. Values chosen
anew for each claim can be safe, since they can be chosen to make that claim fail whenever something does; that is
trying all the cases, and there the judge is level with classical logic, not above it: its yes is classical evaluation
over all completions. The theorem is about the judge as specified; the program may leave a claim UNSEARCHED when its
search reaches its limit, and then says neither yes nor no. What the judge adds to classical evaluation is the division of the yes into EARNED and the part that rests on
one value per atom. Safety here is of the one-value kind: where the owner may change a value between two reads, only
EARNED stands. The theorem is elementary and is not claimed as new.

By the dirty criterion, more
exactly, the grant is right iff some classical substitution is right: the best substitution cell
by cell, never better. The hereditary grade, the judge's EARNED of 2.1.5, does better than that
and strictly dominates the grant (MEASURED: 1,490 cells of the pool where the grant is wrong and the grade right;
the Lean statements `earned_dominates_enum` / `enum_strict` of earlier versions went through the Kleene evaluator
and were removed with it — the measurement stands, the proof is to be redone on the readings); the judge returns it beside the disposition. Unlike the hereditary verdict, the grant is never right where each
substitution is wrong: where every completion gives T, every substitution grants too. Under the
dirty criterion it is wrong more often than the hereditary verdict (2,440 cells against 950); that
is the price of reporting the stable criterion, and EARNED, its strict part, is never wrong. Bochvar: in the "not true" convention (external negation ∼J₂) his
external logic is the default "dirty := false" (`bochvar_is_default_false`), one of these
substitutions; in the J₀ convention used elsewhere in this section (¬Z = F) it is not a default.
MEASURED on the same 14,530 cells, with 0 disagreements against brute force: EARNED 2,450 and
REFUTED 1,274, exactly the forced T and F cells; UNEARNED, CLASSICALLY TRUE 2,440; UNEARNED, CLASSICALLY FALSE
1,470; ON CREDIT 2,296; OPEN 4,600. Against the uniform substitutions the judge's grant is right
and "dirty := false" wrong in 2,918 cells, "dirty := true" wrong in 4,148, the reverse zero for
both. And over the T verdicts of compound formulas on the same cells, ZTL and Bochvar's external connectives in both
conventions issue the same 2,448 T's that the forced reading gives; ZTL issues 3,738 that it does not give,
Bochvar's connectives 5,090 (J₀ convention) and 5,358 ("not true" convention): equally complete, and ZTL's basis has
the fewest wrong T's — by count, not cell by cell.

Deductive strength, finally, has to be read with its domain named. On verified data there is
no new law, and none can exist: classical propositional logic is complete there, and the
all-verified layer of ZTL's laws is exactly the classical one (`law_all_iff_classical`). Over
all valuations of ZTL's own, fewer formulas are valid (`ztl_taut_is_classical`, `not_conversely`).
The strength is in the marked language, where a law carries its marking: there ZTL has strictly
more laws, each implying the classical one (`strictly_more_laws`, `law_implies_classical`).

**Local versus global reading of the mark.** "Z is a mark on the atom"
admits two readings of verdicts: the global one ("a formula is
assertable if true under all substitutions into the marked atoms at
once" — classical supervaluation) and the local one ("every operator
consults the mark on the spot" — ZTL). The anchor cells separate them
unambiguously: on ¬¬Z (ZTL: T, globally: F) and on Z↔Z (ZTL: F,
globally: T); the other five cells coincide. The global reading returns
all classical tautologies but loses tabularity (supervaluation is not
truth-functional) and both signature cells — the ladder of floors and
the NaN signature "not equal to itself". The anchors choose locality.
The reason behind the choice is what Z is (§2): a dirty parameter, not
ours, which its owner may change between two reads. "All substitutions
at once" gives every occurrence of the atom one value — it assumes the
parameter holds still, which is what nobody has earned. So the global
reading answers for the parameter *after it is cleaned*, whichever way
the cleaning goes, the local one for the parameter as it stands. On Z↔Z the reason decides by itself: two
reads may differ, so the local F is the right answer *now* and the
global T is right after cleaning. On ¬¬Z it does not: one occurrence, no
second read, and the dirty reading does not force T there, as the global one does not;
ZTL's T is the greedy collapse, kept for the reasons of §4, not
explained by dirt.

**The global reading now has a branch of its own, with theorems.**
Asked by a downstream consumer whether a *partial disclosure* suffices
for the conclusion drawn from it, the global reading becomes an
operational question: does the verdict survive every admissible
completion of what was withheld? `lean/ContextClosure.lean` answers it
for this calculus, on the empty axiom list. The local and global readings **coincide** for one
withheld atom where it occurs under no negation, no antecedent and no
xor/xnor (`closure_coincides` — a sufficient condition, not a characterisation), and outside that
fragment they can part company — a proved instance is `¬¬Z`, the very cell named above
(`outside_fragment_fails`, one witness, not every formula outside). No condition on the formula *alone* can be
exact, because the property belongs to the pair (formula, disclosure)
(`no_syntactic_characterisation`). Rewriting into a normal form
restores agreement in one direction — no verdict is then granted that a
completion could defeat (`normal_form_sound`) — at the cost of
verdicts every completion upholds, `b ∨ ¬b` being the witness
(`normal_form_incomplete`). Prior art for the *problem* is fourteen
years deep in attribute-based access control (attribute-hiding attacks,
PTaCL, POST 2012 [54]; policy resistance certified in Isabelle, 2013;
extended evaluation, 2019); what belongs to this calculus is the
behaviour of the **greedy** lift. The contrast with PTaCL is not that
its logic is immune — it is where the collapse is authored. PTaCL's
unary operators, read from its own table (Fig. 1(e)), are `¬⊥ = ⊥`
and a separate `∼` with `∼⊥ = 0`: turning a dirty ground into a
false one is an explicit act the policy author performs locally, by
writing `opt`. Under the greedy lift the same collapse is the
semantics, applied everywhere and unwritten. So the exposure is not
their oversight and not our discovery; it is the price of a default,
and it is bounded in their calculus by where `opt` appears and
unbounded in ours.

**Why not four values.** The temptation to include N as a fourth value
(precedent: Codd's two NULLs for RM/V2, rejected by industry) is
declined: values are not multiplied, non-values are typed. N is never a truth value of ZTL's
tables. As the solver's phase it is the ⊥ of the fixed-point iteration (§9), the pending of any
promise; under self-reference it is the phase that grounding leaves undetermined, and what stays N
after the fixed point hardens into the quarantine mark Z. Where N does reach the outside, it is as a
report, not a value: the judge's forced outcome N, "not forced" (§2). Read N as
**Not-yet** — Kleene's undefined *by intent*, at last housed as a
phase rather than a value: since 2026-11-22 it is a separate type in the code (`ZGround.Ph`, `zread.N`), and it never
enters ZTL's tables (the code refuses it).
¬N = N is unobjectionable for a phase; ¬Z = Z was not, which is why the Kleene register that wrote the phase as Z
was removed.

**Kleene, read through this passport.** Kleene's third element was
epistemic by intent — "undefined, not yet computed" — but his logic
has a single register, so the status had no home except inside the
value algebra, where it was forced to flow (¬N = N: negation passes
the unknown on). Typed by our passport, his element conflates two
roles: the *mark* on a datum (external, static, lifted only by
the act of verification) and the *phase* of a computation (internal,
dynamic, lifted by the iteration itself — and hardening, when it never
resolves, into the quarantine mark with its own passport of kinds,
§9). Strong Kleene logic is what results when both non-values are
made to share one symbol *as a value of compound assertions*; SQL NULL's
notorious ambiguity — "unknown", "not applicable", "pending" in one
symbol — is the same conflation observed in the wild. The fault is
not a shared symbol as such (our own solver reused Z positionally during
iteration until 2026-11-22, when the phase became a separate type, `ZGround.Ph`)
but the promotion of a status to a truth value: ZTL splits
the *role*, and since then the alphabet too, and revokes the status's right to be
what a *compound* evaluates to — an atom may be Z, nothing built from
atoms may.

A closing note on errors: the system has no error letter, and none is
missing. An *error* is an interface event — the premature read of a
phase: any value returned for a still-pending N is wrong whatever it
is, because nothing has been computed yet. The engineering cousin pair
makes the split visible: IEEE's quiet NaN behaves like the mark Z
(carried, tested, lifted by verification), while the signaling NaN is
the alarm on touching the phase. The alphabet stays four letters;
E is hardware, not logic.

That last sentence is about the alphabet of the LOGIC, and it does not
change. What it leaves open is whether the seam itself has letters, and
a candidate register is recorded outside this system rather than inside
it (in a private design note, staked and deliberately unimplemented):
two marks — `M`, no ground was ever offered, and `O`, the world's own
indeterminacy — beside two states, `E` for the world's silence and `σ`
for the world's answer. The register reads ONE WAY, from the physical
into the operational: a boundary letter arrives and becomes an internal
one, so the four letters above are what the seam delivered rather than a
second alphabet competing with them, and each is paired by what it is
ABOUT — `E` with the phase `N` it reads too early, `M` with `F`, `σ`
with `T`, `O` with `Z`.

Read that way, this section's own claim is explained rather than
weakened. `E` carries no logical content of its own precisely because it
is an interface accident concerning a phase that has no value yet — not
a value of any kind, and so not a letter the system is missing. The
other three arrows do carry content, `O` most sharply, since ontic
vacancy (a value that does not exist) is not the epistemic mark `Z` (a
value that is not ours and may change between two reads) — a distinction this repository measured on
hardware before it had a name for it. None of the register is built, and
it is mentioned here only so that a reader meeting `E` does not take it
for a fifth truth value.

Consequence for positioning: ZTL is a three-valued logic, and its nearest
*policy* neighbours are the two-valued assertability policies of the
supervaluation family — from which it differs by locality, tabularity,
and greedy collapse.

## 11. Expeditions: Curry, parity, Yablo, the crocodile (MEASURED + Lean)

**Paradox as an operator — the expeditions are one construction (MEASURED,
`pengine.py`).** A self-referential net is a system Sᵢ = fᵢ(S₁…Sₙ); to read it
is to ground it (§9). So a paradox is *paradox(f) = ground(S = f(S))* — feed an
operator, form its self-reference, ground it — and the specimens below are that
one construction on chosen operators: the liar is paradox(¬S), the truth-teller
paradox(S), Curry paradox(S→⊥), Russell's propositional shadow again
paradox(¬S). Three measured layers read a net, coarse to fine:

1. *Grounding* — the stable step, classics first (§9): a self-reference whose definition is
   classically constant is grounded by its form (the strong liar F, h ≡ h→h T, §9); every other
   pure self-reference stays undetermined (N). Coarsest; it does not separate paradoxes.
2. *Solutions* — the classical models of the net: 0 = contradictory, ≥2 =
   underdetermined, 1 = determined. This is the content of the parity theorem
   below; for a ring in which every sentence denies the next, having a model is being 2-colourable.
3. *Dynamics* — the period spectrum of the greedy jump: finest. On {T, F} the period-1
   points are exactly the solutions (the greedy jump of the truth-teller also fixes Z), so dynamics refines (2); the higher periods
   separate what the model count merges — the liar and Curry are the *same*
   2-cycle, an odd k-ring carries 2k, the crocodile a 4-cycle.

On one-sentence nets grounding and the unique model coincide: measured over all
9015 one-sentence nets up to six symbols, the stable step reaches a classical value exactly when the net has a
unique classical model (0 exceptions; for S = f(S) this is a triviality — the step grounds S to c iff f(T) = f(F)
= c, and then f(c) = c). Versions up to 2.1.6, grounding with strong Kleene's tables, counted 1068 nets with a
unique model that grounded to Z (e.g. S = S∨¬S): that strictness was an artefact of reading each occurrence of S
apart inside one definition, and it is gone with the Kleene register (2026-11-22).

**Curry without negation.** c = (Tr(c) → ⊥) is the paradox that breaks
naive paraconsistent theories (it uses no ¬, so taming negation does
not help). Measured: no greedy fixed points, iteration of period 2,
the stable step leaves it undetermined. **The same mechanics as the liar**: quarantine
does not care which operator a sentence used to invert itself — only
the non-existence of a fixed point matters. Our construction silences
Curry for free, where naive theories with a detachable conditional must give up
contraction (in LP itself the conditional is material and is not detachable). With ⊥ defined as s∧¬s over an undetermined s (the
encoding of the Paradox Docket's case 7-bis), ⊥ is grounded F by classics — s∧¬s is false for either s — and
Curry is the same PARADOX; earlier versions, grounding with strong Kleene, reported a "conditional" DOWNSTREAM
refusal there that no stipulation of s could lift. A genuinely suspended ⊥ (⊥ := s) is DOWNSTREAM, culprit s.

**The parity result (a theorem for a ring of any length: `odd_ring_has_none`, `even_ring_has_two`, `ring_from_first`, `ZSettle.lean`, zero axioms; first MEASURED on all cycles of length 1–5, 62 systems).** Classical models exist ⟺ the number of
inversions around the ring is even (the XOR-sum of the edges is 0). Odd
rings are carousels (liar n=1, Jourdain n=2), even rings are
truth-tellers (underdetermination).

**Yablo: a third source of ungroundedness.** sᵢ = "all sⱼ, j>i, are
false" — a paradox without a single cycle. Measured: **every finite
truncation is fully grounded** (the unique model F…FT, empty
quarantine, exactly one greedy model). Yablo's paradox lives only at
actual infinity — a finite instrument cannot see it in principle (the
limit itself is a theorem below: `ZYablo.lean`). So
there are three distinct sources of ungroundedness: the odd cycle (the
liar), the odd infinite progression (Yablo), and the underdetermination
of even structures (the truth-teller); the first is caught finitely,
the second only in the limit.

**The crocodile.** "I shall return the child ⟺ you predict what I will
do"; the mother: "you will not return it". Formalization: R = Tr(M),
M = ¬Tr(R) — Jourdain's carousel in disguise (cycle 2, one inversion,
odd). MEASURED: no greedy models, iteration of period 4, mutual
quarantine under the stable step, and — the key measurement — **the
greedy verdict on the deal itself, R↔M, at the grounded point: F**. The
zero-trust reading of the ancient dilemma: the deal's condition cannot
be grounded — the contract is void, no obligation ever arose; the
crocodile is not "unable to comply" but "never contracted". The control
case (an optimistic mother, M = Tr(R), an even cycle): classical models
exist — (T,T) and (F,F), the word is kept in both — but the least fixed
point is still quarantine and the deal's verdict is still F: an
enforceable self-referential contract does not self-enforce — which
model realizes is decided by an external choice, not by logic. The
difference between paradox and underdetermination is the difference
between "the contract is void" and "the contract is valid but requires
the parties' will".

**Kernel-checked (`Facts.lean`, zero axioms).** The load-bearing dynamic facts of
this section are theorems, each with its scope: Curry is homeless in the greedy
register without any negation (`curry_homeless`); the liar oscillates with period two
on classical values (`liar_period2`); Jourdain's carousel has no fixed point
(`carousel_no_fp`) and period four on classical values (`carousel_period4`); the Yablo
truncation at n = 3 has exactly the model F, F, T, existence and uniqueness both
(`yablo3_unique`); and the crocodile's deal R↔M is F at the hardened point (Z, Z)
(`crocodile_deal_void`). The parity result has since become a theorem for every length (above). Others stay measured: the crocodile's period four as such, and the 9015-net census above.

**Yablo at the limit** (`ZYablo.lean`, empty axiom list). Three theorems
replace the single truncation check. EVERY finite truncation has exactly one
model, for every n, and it is `truncModel` — the last sentence true and all
earlier ones false (`trunc_grounded`: `trunc_exists` shows `truncModel` is
admissible, `trunc_unique` that no other model is; at n = 3 also `yablo3_unique`) — so the finite instrument is
not too weak to see a paradox; there is nothing at any finite stage to see. The INFINITE system
admits no verdict assignment whatever (`yablo_greedy_homeless`). And the stable step never determines any of
its sentences: each has two completions of the others on which its definition differs (`yablo_never_determined`)
— the diagnosis the liar receives, reached here for a system no finite stage could diagnose. (Earlier versions
stated this as "satisfiable in the lazy register", `yablo_lazy_home`; removed with that register.)

*The classical step is avoided, and that is the point of doing it here.* The
textbook argument moves from "not every later sentence is false" to "some
later one is true", which is `¬∀ → ∃¬` and would have taken the file to the
classical tier. It is unnecessary: from "every j > i is false" it already
follows that every j > i+1 is false, so the fixpoint condition makes
`s_{i+1}` true outright, contradicting its falsity. No witness is extracted.
A paradox of infinite regress, refuted without a single classical step.

*Two things are assumed rather than derived, and the module says so:*
bivalence of the sentences is written into the admissibility condition as a
clause — it is §6's greediness, but posited here rather than re-derived from
an evaluation of an infinite quantifier, which would need the infinite half of completeness for the
parameter tableaux, the one part of that port §27 still lists as open; and the rendering of `sᵢ` as "T exactly
when every later sentence is F" is the strict universal of §6 with the greedy
denial inside it. The truncation results are the positive control: an
impossibility result is worthless if its definition is unsatisfiable by
construction. The control is proved: the same shape restricted to any
finite n has exactly one model (`trunc_grounded`), so the definition is satisfiable
wherever the quantifier is bounded, and the impossibility lives at the limit only.

## 12. Sets with dirty elements (MEASURED + Lean)

Sets are not postulated — they are derived: element equality is an atom
(T/F for verified elements; Z whenever a mark is involved, including a
mark with itself), membership is an ∃-fold, inclusion an ∀-fold, set
equality mutual inclusion; everything computes through the core tables,
with not a single special rule. Representation: (a core of verified
elements, a quarantine multiset of marks).

**Measured:** {Z,Z} ≠ {Z} (merging is not earned — two dirty
witnesses are not one); **Z ∉ {Z}** even for the same mark (SQL: NULL
IN (NULL) is not true); on clean lists membership is classical and ⊆ and = are
reflexive (C-extension, for these relations — not the whole of classical set
theory); a mark refutes exactly the **identity laws** —
idempotence S∪S=S and S∩S=S, self-subtraction S∖S=∅, reflexivity S=S
and S⊆S — the same families that need ground in the logic: sets inherit
the census from the tables.

**Cardinality is an interval:** |{1,2,Z}| ∈ [2,3], the exact value is
not earned (verdict F); but |{Z}| ∈ [1,1] — **cardinality is earned
even where identity is not**: one mark is exactly one thing.
Cardinality and identity have split into different currencies of trust.

**SQL's inconsistency is not inherited** (a theorem now: `ZNull.two_equalities`, §27): SQL holds NULL≠NULL in
comparisons yet merges NULLs in DISTINCT/GROUP BY — swapping equality
of values for equality of marks inside one syntax. Here the core
deduplicates classically and the marks live with multiplicity — each
operation honest about its own business.

**Kernel-checked (`ZSets.lean`, zero axioms).** The load-bearing claims are
theorems: a mark belongs to nothing, itself included (`memZ` — SQL's NULL IN
(NULL)); a marked set is not a subset of itself and not equal to itself
(`sub_marked_false`, `seteq_self_marked`), so the identity laws need ground
exactly as they do in the tables; and on clean sets membership, inclusion and
equality are classical (`memL_classical`, `subL_refl_clean`,
`seteq_refl_clean`) — the C-extension, proved rather than sampled. And the
cardinality interval now has its general law (`ZTaint.card_earned_iff`): it
collapses to a POINT precisely when there are no marks at all, or exactly one
mark over an empty verified core. So |{Z}| = [1,1] is not a curiosity but the
second of exactly two cases — one mark is exactly one thing, and two marks
are not two things. The four instances above are consequences of it rather
than samples. The restatement used is proved equal to the corpus's own
`cardLo` rather than assumed so, which is the whole point of stating it.

## 13. The reals: two failures of enumeration (MEASURED + Lean)

A real-in-the-making is a stream of digits; at time t a prefix is
verified. Stream equality is an atom with a pinned fate: prefixes
diverged — **F earned** (apartness, a finite witness); they agree —
**Z**; **T is never earned at any t** (the comparison is infinite).
Finitely-presented objects (fractions p/q) are the contrast: equality
decides finitely, the atoms are T/F.

**Measured — uncountability splits into two distinct impossibilities:**

1. **Non-registrability (zero-trust, about presentation).** Membership
   of a stream in any registry — an ∃-fold of atoms from {F,Z} — is
   eternally F: even streams literally standing in the list (including
   a duplicate!) earn no membership. No enumeration of streams can
   certify coverage of a single element — including its own rows.
   Registries of fractions, by contrast, certify every element: the
   countability of ℚ is the earnability of presentation identity.
2. **Incompleteness (Cantorian, about cardinality).** The diagonal is
   an apartness-earning machine: against the i-th entry a finite
   witness is found by time i+1. The diagonal's non-membership is not
   postulated — it is earned.

Classical usage merges both impossibilities into the single word
"uncountable". The Z-optics splits them: the first fits into Z entirely
(it is a property of extensional presentation and strikes even
countable stream families), the second remains a cardinality fact which
the diagonal renders *earned*. Resonance: the split "how many / which
exactly" of §12 (cardinality earned without identity) is the same split
seen sideways.

**Kernel-checked (`ZExped.lean`, zero axioms).** Both failures are theorems.
The stream atom never earns T at any time (`eqStream_never_T`), not even a
stream against itself (`eqStream_self`); one finite witness earns apartness
(`eqStream_apart`) and earned apartness is never revoked
(`eqStream_F_persist`). Failure #1: no registry certifies membership of
anything, its own rows included (`mem_never_T`). Failure #2: the diagonal
earns its non-membership against every entry (`diag_not_member`). What is
*not* formalised is the contrast case — that registries of fractions certify
every element — so the countability of ℚ as earnable presentation identity
remains measured.

## 14. Functions: taint mode (MEASURED + Lean)

A function is a computation, not a verdict ⇒ **the mark flows through the function** with
a growing pedigree (f(m) is a new mark "f applied to m"). Measured:

* **Images:** verified collisions *earn* merging (f(1)=f(2) is a proven
  fact, the core deduplicates), marks keep multiplicity:
  |f({1,2,3,Z})| ∈ [2,3].
* **Composition:** taint is transitive (pedigree g(f(m))); the image is
  associative at representation level while verdict-equality is F
  (regularity R1, §26).
* **The preimage splits** into a verdict version (marks dropped —
  default deny) and a solver version (marks as candidates) —
  regularity R2 (§26).
* **The pearl: even the identity function is not certifiably injective
  on a marked domain** — pairs with a mark give Z-atoms, the
  implication Z→Z = F, the ∀-fold collapses. An injectivity certificate
  requires a fully verified domain; the echo of S ⊆ S needing ground.
* **Laundering is forbidden:** unary functions do not remove marks — in the
  pedigree model, where applying a verified function to a mark yields a new mark
  by definition (`ZExped.taint` ignores the function on a mark) — and the only
  sanitizer is external verification of the value. In security terms:
  declassification only through proof. The one exception is earned, not laundered:
  §15's 0 · mark = 0, a value forced for every reading of the mark.

**The third engineering twin.** After IEEE NaN and SQL NULL — **taint
tracking / information flow control** (Denning's lattice 1976, Perl
taint mode, TaintDroid): the Z-mark is taint, its flow through
computations is taint propagation, greedy verdicts are sanitizer
checks, the laundering ban is no-declassification.

**Kernel-checked, and now in two places.** The pearl is a theorem:
`ZExped.inj_cert_marked` shows that ONE marked pair collapses the
injectivity certificate for EVERY function — the identity included —
resting on `eqAtom_z_right` (an atom against a mark is Z). And the
laundering ban is a theorem too (`ZTaint.no_laundering`; and the tradition's
own model is embedded in `ZFlow.lean`, §27): applied to a
dirty reference, a chain of verified unary functions OF ANY LENGTH returns a
dirty reference. The pedigree grows; the mark never comes off. The scope is
the model's: `taint` is defined to ignore its function on a mark, so the theorem
says that the pedigree model admits no laundering, not that no arithmetic
function could ever clear a mark (§15's 0 · mark = 0 does, by forcedness). The
sanitizer is not an application at all — a verified value is a different
ELEMENT, put there by an act of checking, and that is stated beside it. In
security terms: no declassification without proof, proved.

The rest of this section — images and multiplicity, transitivity of the
pedigree at representation level, the preimage split, the merge of verified
collisions — is measured on worked cases and is **not** formalised. The tag
stays MEASURED for that reason.

## 15. Arithmetic with marks (MEASURED + Lean)

Numbers: verified values and marks with an interval of partial
knowledge [lo,hi] (ignorance = (−∞,∞)). Operations are computations ⇒
intervals flow through them. **A name is one number across the whole claim**
(decided 2026-09-24): its occurrences co-refer, so the floor reads the
difference of the two sides in one pass — exactly on the linear fragment
and on sums of parabolas, one per name — and falls back to decorrelated
interval arithmetic only outside them. Decorrelation is kept by
declaration for a `sample`, where each occurrence is a separate act of
measurement. `==` over numbers is arithmetic; the logical biconditional
keeps its own table (Z ↔ Z = F): in logic a mark is not compared with
itself, it is XNOR-ed. Comparison atoms follow the generating principle
extended to intervals: **T if forced under all readings; F if falsehood is
forced; else Z**. Measured:

* **Forcedness earns even on marks:** 0·w = an earned 0 even for a wild
  mark (forced on ℤ by all readings) — a point of deliberate divergence
  from IEEE (their 0·NaN = NaN: their domain contains inf/nan). The substantive
  part is a theorem, `ZFlow.zero_forced` (0 · n = 0 for every integer reading n);
  `ZNaN.zero_times_mark` is `rfl` on the definition of `zmul`, which returns 0 there,
  and `emb_mul_not_hom` records where the embedding into IEEE fails (§27).
  For a number m ∈ [0,9], m−m = 0 is earned (one number); for a
  `sample` s ∈ [0,9], s−s ∈ [−9,9] is not forced to 0 — decorrelation, like
  NaN−NaN, like {Z,Z}.
* **Three fates of an atom:** [3,5]<[10,12] — T earned; [3,5]=[10,12] —
  **apartness earned by intervals** (the echo of §13: difference is
  finitely witnessable); overlap — Z. A number against itself is T
  (`m == m`: one number), while two samples whose bounds coincide are
  still Z — coincidence of bounds ≠ coincidence, and identity of two acts
  is earned by nothing short of full verification [x,x].
* **Verification = interval narrowing:** the atom "4 < m" travels
  Z → Z → T along [0,9]→[3,7]→[5,7]; what is earned is never revoked —
  the monotonicity of the forced reading, now in numbers.
* **Census inheritance, split by what a name denotes.** For numbers
  commutativity and the unit are earned: x+y == y+x and x+0 == x are
  forced true, and so is m−m == 0 (`ZNumNames.comm_forced_numbers`,
  `unit_forced_numbers`, `sub_self_forced_numbers`). For samples the E62
  census holds (regularity R1, §26), a theorem in both halves
  (`ZNumPrice.lean`): the reading sets of x+y and y+x, and of x+0 and x,
  coincide (`add_comm_readings`, `add_zero_readings`), yet on a sample
  with two readings neither equation is forced true or forced false
  (`comm_not_earned`, `unit_not_earned`; the cell x∈[1,3], y∈[2,4] is
  `zarith_instance`).

**The fourth twin: abstract interpretation** (Cousot & Cousot, 1977) —
interval value analysis (abstract values flowing through
computations) + assertion checking (greedy verdicts). Of the four
engineering traditions named so far — NaN, NULL, taint tracking, abstract
interpretation — all four are now embeddings (`ZNaN.lean`, `ZNull.lean` — its comparisons and boundaries,
`ZFlow.lean`, §27; and this one, below).

**Kernel-checked embedding** (`ZAbsInt.lean`, empty axiom list). Their Galois
connection is formalised as they state it — α(S) = the least interval
containing the value set, γ the concretization — and proved in both
directions: α(S) ⊑ [a,b] ⟺ S ⊆ γ([a,b]). Against it our verdict is not
merely *sound* on the abstract value, which is what abstract interpretation
normally buys and pays precision for; it is **exact**. For a threshold atom,
the verdict computed from the interval alone equals the verdict computed over
the whole concrete value set, in all three cells. Nothing is paid.

*And the price appears exactly where this section already said it does.* The
moment one variable occurs twice the exactness is gone: over the value set
[1,3] every concrete `v − v` is 0, so the concrete verdict of `v − v < 1` is
T, while the decorrelated interval computation gives [0,2] and returns Z. The
witness is mechanical, not narrated — the concrete image and the abstract
interval are both computed in the file. So decorrelation is not an aside
about intervals; it is the exact boundary of the exactness theorem. It is
also where the floor stopped paying it: a name occurring twice is read as
one number, so on the linear fragment and on sums of parabolas `v − v < 1`
is T, as over the concrete set (`ZNumNames.lean` states the joint reading;
the exact range of a parabola — ends and vertex — is measured,
`test_quadratic.py`, not yet a theorem; the solver's refusal at a negative
discriminant is: the form a p² + b p q + c q² is positive definite when
b² < 4ac, `ZParabola.form_pos`, over `Nat`, with the sign cases argued). The decorrelated computation, the
classical one this embedding maps, remains for samples and outside the two
fragments.

*What is not done:* the framework — widening, narrowing, fixpoint transfer —
is not formalised. One atom over one abstract domain is mapped, not the
method.

**Kernel-checked (`ZExped.lean`, `ZNum.lean`, `ZNumCoherent.lean`,
`ZNumNames.lean`, zero axioms).** Under the separate reading — a sample's —
identity is earned by nothing short of full verification: a mark against
itself is Z even when the bounds coincide (`mark_self_not_earned`). A number
named twice is one assignment for the whole claim, and `m == m` is forced
true (`ZNumNames.self_eq_joint`), which the separate reading does not give
(`self_eq_not_separate`). Narrowing-heredity — what is earned is never
revoked as intervals shrink — is a theorem for every comparison atom under
both separate readings (`forcedLE/NotLE/LT/NotLT/EQ/NE_hereditary`, twice
over) and under the joint one (`jforcedLE/…/NE_hereditary`), together with the
transitivity of narrowing and the endpoint case. Decorrelation has a named
witness (`decorrelation_witness`). Forcedness on products (0·w) is
`ZFlow.zero_forced`, with `ZNaN.zero_times_mark` the definitional cell (§27), and the census inheritance for
commutativity and the unit is `ZNumPrice.lean`.

**The judge reads a name as one number, four ways (MEASURED 2026-09-24).**
The joint reading of the difference of the two sides runs, in order: on the
linear fragment; on sums of parabolas, one per name (ends and vertex); on
multilinear polynomials — every name at most to the first power, x·y − x —
from the corners of a finite box, where their extremes sit; and on a
polynomial of degree up to eight in one name, from its ends and its critical
points, the roots of the derivative isolated by Sturm in exact rationals, an
irrational one bounded by interval Horner over its clamp. Outside all four the
separate interval arithmetic runs, wide and sound. Each reading is exact or
outwardly bounded, so it never overturns a verdict the separate bounds gave;
on exhaustive integer pools it decided 1563, 944 and 230 claims the separate
bounds left open, with none unsound (`test_quadratic.py`,
`test_multilinear.py`, `test_higher_degree.py`). A `sample` keeps a key per
occurrence in every reading: s·s stays decorrelated.

**The solver: what a claim commits to, and nothing else (MEASURED
2026-09-24).** The numeric solver narrows the unknowns of a claim (`x = ?`)
backwards to a fixed point and judges the claim on what is left
(`znumsolve.py`). It may use only the comparisons the claim commits to:
those joined by `&` at the top level. Until this date it took every
equality of the claim as a constraint wherever it stood, and `x == 2 | x ==
3`, `~(x == 2)` and `x == 2 -> x == 3` came back REFUTED: on 336 claims built
from atoms with every connective, 71 were refuted though an integer made them
true, and 126 after the same day's quadratic path inherited the flaw; its own
docstring had always said "conjunctions only". With the rule enforced the
count is 0 of 336, and 0 of 520 with cubic atoms (`test_solver_logic.py`,
brute force over −6..6). A top-level disjunction of equalities of one
unknown is a set of alternatives it commits to — `x == 2 | x == 3` is x = 2 or
3 — and is read as such; any other disjunction constrains nothing.

Within that: exact elimination treats each power of each name as its own
column (x and x² separately), so `area == s·s & area − 2s + 5 == 0` reduces to
s² − 2s + 5 = 0; a parabola in one unknown is solved from its discriminant —
D < 0 refutes, D = 0 pins, D > 0 keeps both roots and judges the claim at
each; an irrational root is held exactly as p + q·√d, closed under + − × ÷
with its sign decided without approximation, so `x·x == 2` is EARNED at
x = ±√2; a polynomial of higher degree gives its real roots by Sturm —
rational ones exact, a quadratic factor left over exactly, a cubic irrational
only clamped (`x³ == 2` stays OPEN, ≈1.25992104989). The refusal at D < 0 is a
theorem: the form a p² + b p q + c q² is positive definite when b² < 4ac
(`ZParabola.form_pos`, over `Nat`, the sign cases argued).

**Provenance over grounds.** A solved value is earned exactly when every
ground it rests on is earned; the unknown asked for with `?` spans the line and
grounds nothing — it is the question, not a source — so x + y = 10,
x − y = 2 gives 6 and 4 EARNED where it gave them on credit. "No solution"
resting on a ground still on credit is not a refutation yet: `x == k & x == j`
with k on credit is ON CREDIT, toward F, with "document k". Building this
exposed a leak: a pinned row read as a constant dropped out of the provenance
of the bound it produced (`x <= t` with t on credit gave x an EARNED bound from
nothing), and 28 cases of the solver's own sweep carried an earned bound from
a credit total, invisible to its invariant (`conformance/solver_table.py`, re-
blessed after the diff was read; `test_solver_provenance.py` checks the claim
independently of the solver's record).

**The validator speaks before the run.** A name the claim reads as a number
without a value is `E_NO_VALUE`, with the cure (`?` if it is what the question
asks for); a name with a value standing where a statement goes — `x^2`, where
`^` is XOR — is `E_NUMBER_AS_STATEMENT`. Both were measured on a live model's
translations of one question in prose, where they had reached the person as
"stray character '*'" or a silent OPEN; the translator's repair loop, which
runs on the validator's issues and now also on the run's own refusal, corrects
them itself.

*What is not done:* a product of different names with a square in it (x²·y)
and polynomials of several names beyond the multilinear corners are read
separately; a cubic irrational is not held exactly; the parabola's range is
measured, not a theorem, and the passage of `form_pos` to signed coefficients
is argued, not checked, because the core's `Int` multiplication laws carry
`propext` in this toolchain.

## 16. The probabilistic bridge: Z ≠ p = 0.5 (MEASURED + Lean)

Three measurements answer how a mark of ignorance differs from a
uniform prior.

**Reparametrization (a discrete Bertrand).** Given only w ∈ [0,1]; the
question "w ≤ 0.25?". A Bayesian with a uniform prior on w answers 1/4;
a Bayesian with a uniform prior on w² (the same ignorance!) answers
1/16 (in the continuum; on the discrete grid the Lean module counts, five points for
w and seventeen for w², the two numbers are 2/5 and 2/17, below). One ignorance — two contradicting numbers: the choice of
parametrization is smuggled information. The ZTL atom at w∈[0,1] is Z
in both parametrizations: **ignorance does not convert into a number
without importing information**, and this is invariant.

**Dempster–Shafer.** On masses m({a})=m({a,b,c})=1/2 it is measured
that the ZTL verdict of an event is the threshold of belief functions:
**T ⟺ Bel = 1** (forced by all readings of ignorance), **F ⟺ Pl = 0**
(excluded by all), else Z. The generating principle of ZTL is the
{0,1}-threshold of Dempster–Shafer theory; the interval cardinality of
§12 is the elementwise [Bel-count, Pl-count].

**Ellsberg.** An urn with a verified 50/50 versus an urn of unknown
composition: EV(K)=[50,50] is an earned number, EV(U)=[0,100] an
interval. Each urn is asked the same question, "is it worth at least 50?": for K that is forced, for U it is not → default deny
→ choose K (`ellsberg`, `ZIgnorance.lean`). Comparing the two with each other would not do: neither "U is no worse than K" nor the converse is forced. The famous "irrationality" of Ellsberg's subjects (1961) is
the distinction between risk (verified p) and ignorance (a mark),
inaccessible to a point prior: zero-trust rationality.

**The second "SQL theorem" — about Bayesians.** A point prior made from
ignorance is a greedy laundering of Z into a number, the same
substitution as merging NULLs in DISTINCT, and it is punishable
(reparametrization). The honest architecture is two-registered:
ignorance lives in mass intervals (where the mark flows — Dempster–Shafer
and **the fifth twin: Walley's imprecise probabilities, 1991**), while
decisions are verdicts by forcedness (the greedy one). Bayes remains
honest on verified probabilities — his C-extension; only minting
numbers out of emptiness is forbidden.

**The Dempster–Shafer bridge is now a theorem** (`ZDempster.lean`, empty
axiom list). Their side is formalised as they define it — a mass assignment
is a list of focal subsets of a finite frame with positive weights, Bel(A)
sums the focals lying inside A, Pl(A) those meeting it. Our side is defined
by the generating principle alone, with neither Bel nor Pl appearing in it:
forced true when every reading of the ignorance lands in A, forced false
when none can, marked otherwise. The two are then proved to agree in all
three cells, for every finite frame, every proper mass assignment and every
event — so what was measured on one assignment holds on all of them. With
it the fifth twin (Walley's imprecise probabilities, whose lower/upper pair
specialises to Bel/Pl on belief functions) becomes an embedding rather than a
correspondence, through the Dempster–Shafer case only.

*The properness condition is not decoration, and finding that out is what
the theorem was for.* The first draft required only positive weights and was
FALSE: on the empty mass assignment the verdict comes out T vacuously while
Pl = 0, and the F-cell fails; an empty focal breaks it the same way. That is
Dempster–Shafer's own `m(∅) = 0`, which held silently on the one assignment
that had been measured. A single checked instance cannot show you the
condition it happens to satisfy.

**And the other two claims are now theorems as well** (`ZIgnorance.lean`,
empty axiom list).

*Reparametrization.* The two Bayesian numbers are computed and shown
different — on a discrete grid, where they are 2/5 and 2/17 rather than the
continuum's 1/4 and 1/16 (`prior_on_w`, `prior_on_w_squared`, `bertrand_two_numbers`),
and by cross-multiplication, so that no division enters a file about
not importing what one was not given. Our verdict is Z in both, and not by
luck: it is proved invariant under EVERY strictly monotone relabelling, not
only under the squaring the example uses. A monotone map carries the gap to a
gap; the number moves and the verdict does not.

*Ellsberg.* The verified urn earns the claim "no worse than fifty-fifty" and
the unknown urn does not — and the module proves WHY it does not, which is
the whole content: the atom itself is Z, neither forced nor excluded, and the
denial of an unforced claim is classical (`¬Z = F`, §3.1). Default deny, with
no judgement passed on the unknown urn's merits. What Ellsberg's subjects
were reading is a mark, and a point prior has no place to put one.

## 17. The modal layer: local □ versus global (MEASURED + Lean)

Worlds are the classical completions of the dirty atoms; □φ = in
all, ◇φ = in at least one. Measured:

* **Atom verdicts are modal thresholds** (totally): T ⟺ □p, F ⟺ □¬p,
  Z ⟺ contingency; the duality ◇ = ¬□¬ holds; nested modality collapses
  (□p is classical ⇒ □□=□) — the frame is S5-like. This is §16 one
  floor up: □/◇ are the Bel/Pl thresholds in probabilistic dress.
* **The tableau signs are modal claims**: strict T/F are □φ and □¬φ,
  weak P/N are ◇φ and ◇¬φ. The calculus signature reads modally: proof
  demands necessity, refutation settles for possibility.
* **Three logics on one formula** (classical, the value at p = T | global □ over
  a dirty p | ZTL on a dirty p): p→p and
  LEM: T | T | F — supervaluation (one □ over the whole formula)
  preserves all classical tautologies, the local per-operator □ fells
  them. But ¬¬p: T | Z | T — **ZTL gives a verdict which global
  supervaluation cannot give** (the ladder of floors): the systems are
  incomparable, not ordered by strictness.

Result: **ZTL is a locally-modal logic over the S5 frame of
completions**; every operator carries its own □-collapse. Bochvar's
translations (→ = ◇A⊃□B, ¬ = □¬) acquire world semantics; the
supervaluation/ZTL split turns out to be the global/local modality
split. The theoretical relative is epistemic S5 (□ =
"known"; after Hintikka, whose own system for knowledge is S4): ZTL asserts only the known, but its modality is per-operator.

**Kernel-checked (`ZExped.lean`, zero axioms).** The threshold reading is a
theorem in all three directions at once — T ⟺ □, F ⟺ ¬◇, Z ⟺ contingency
(`atom_thresholds`) — with the duality ◇ = ¬□¬ over completions
(`box_dia_duality`). And the separating cell is machine-checked
(`ladder_vs_global`): the local ladder gives ¬¬Z = T exactly where the global
□ goes mute, so the two layers are incomparable rather than one refining the
other.

## 18. Russell: containment instead of explosion (MEASURED + Lean)

Russell is the liar dressed in membership: R = {x : x∉x} ⇒ R∈R ⟺
¬(R∈R). The test universe: a = ∅, b = {b} (a lawful eccentric), R; a
system of nine membership facts, with Russell's definition referring to
the facts x∈x. Measured:

* **The greedy jump**: zero models, iteration of period 2, and exactly
  one cell oscillates — R∈R; the whole storm is localized.
* **Grounding (the stable step)**: 8 of 9 facts grounded; a∈R = T (does not contain
  itself — admitted), b∈R = F (contains itself — rejected). **Russell's
  set works as a set for everyone except itself**; quarantine is one
  cell.
* **Verdicts**: "R∈R?" — not earned, refusal; "R∉R?" — the greedy
  reading of ¬(R∈R) is F — also refusal. The NaN signature reaches set
  theory: neither membership nor non-membership is earned.
* **The twin S = {x : x∈x}**: three greedy models (T, F, Z), never
  determined by the stable step — the truth-teller of set theory, underdetermination.
  Even and odd, now in sets.

The contrast with the classical outcome is maximal: for Frege one cell
R∈R blew up the whole system (from an asserted contradiction everything
follows). In ZTL the same cell goes into quarantine and the rest of the
universe stays grounded: **explosion requires an asserted
contradiction, and quarantine asserts nothing**. The grounding is
kernel-checked: the certified least-fixed-point iteration of §9
computes the nine-fact system to [F,F,T,F,T,F,F,F,N] — eight facts
classical, the phase N left exactly at R∈R, which after the fixed point hardens
into the quarantine mark Z (§9) (Lean `russell_grounded`, zero
axioms). A comparison with an
earlier system of the author is instructive: in VR-Sets [Zenodo
10.5281/zenodo.20592428] Russell is excluded by grammar (forbidden to
write), in ZTL he is admitted and defused pointwise. Two honest answers
to one calamity: keep it out, or let it in under guard.

## 19. The verification operation and verdict warranties (MEASURED + Lean)

The act of verification — removing a mark and writing in the earned
value — exposes a narrow place: **greedy verdicts are non-monotone
under verification**. Not only refusals flip (p∨¬p: F → T upon p:=T —
expected: default deny until checked) but **T flips too**: ¬¬p = T (a
ladder report) dies at p:=F. A verdict without a warranty is a Frege
cell: an unfenced spot where a consumer who read T as "settled forever"
builds on sand.

**The fence is a warranty — and (corrected in v1.1) it is a ladder of
two grades, not one bit.**

* **The SOUND grade** (the stability bit of v1.0): all completions
  give one classical answer equal to the current greedy verdict — the
  global supervaluation of §17. It buys *never lies*: a sound verdict
  agrees with every possible resolution of the marks, so no truthful
  verification can ever reveal it to have been false. Cheap: one pass
  over the completions.
* **The HEREDITARY grade**: the verdict is unchanged under *every
  partial refinement* — any subset of the marks verified to any
  classical values. It buys *never spoils*: no verification path can
  revoke the verdict. Hereditary ⟹ sound (completions are among the
  refinements); the converse is **false**.

**Correction of the v1.0 claim (MEASURED).** v1.0 asserted an
equivalence — "stability-by-supervaluation ⟺ invariance under every
sequence of verifications (totally, 90 formula×marking pairs)" — and
a monotonicity corollary. Both were facts about that 10-formula pool,
not laws. The separating shape, found by the identity atoms of the
operational-sets expedition (E21) on a 3303-formula pool and
cross-checked with this section's own instruments, is
**or(ladder, gap)**:

> ¬¬p ∨ (q ∨ ¬q) — greedy T via the ¬¬ ladder, insured by a gap that
> is true in ALL completions yet greedy-F; verifying p:=F kicks the
> ladder away before the gap closes. The verdict was sound — and died.
> A simpler cell: (¬p) → (q→q), where the gap is the law of identity
> itself, refuted on the mark.

Measured on the extended pool: hereditary-without-sound 0 (the ladder
is real), sound-without-hereditary > 0 (the grades separate); the
hereditary grade is monotone — never revoked, never degraded (0
violations, totally) — while sound-only verdicts are revocable.
Subsequently stress-tested at scale (2026-07-12): a 151.8-million-pair
hunt over four atoms at depth three, all six connectives, found 0
violations of the ladder inclusion and of hereditary monotonicity;
the grade separation is generic (1.2 million cells), not exotic.

**The fence depth is exactly m−1 (MEASURED + Lean).** How deep must a
verification-invariance check look before the hereditary grade is
certain? For a *sound* verdict all full completions agree with it by
definition, so heredity violations can live only at partial
refinements of size at most m−1 (m the number of marks): depth m−1
always suffices. This half is now a theorem too
(`ZFenceDepth.resolved_all_marks_agrees`, empty axiom list): a
refinement that has resolved every mark the formula *depends on* has
become an ending, and endings agree by soundness. It is stated
positively — "resolved everything relevant ⟹ agrees" — rather than as
the existential "a violation leaves a mark unresolved", because the
latter is an ∃ drawn from a negation and would have to come through
`Classical.byContradiction`, taking the whole file to the classical
tier for a cosmetic gain. The content is the same, read by
contraposition. It is also necessary: the guard family

    (b₁ ∧ … ∧ b_{m−1}) → (a → a)

— a conjunction guard of m−1 marks standing over the law of identity,
refuted on the mark — is sound, invariant under every verification of fewer than
m−1 atoms, and dies the moment all guards are verified true, when the
door opens onto the greedy-F gap a→a. This was checked deterministically
for m = 3, 4, 5, with the m = 2 witness (¬p)→(q→q) above; **it is now a
theorem for every m at once** (`ZFenceDepth.lean`, empty axiom list),
because the guard family is uniform in m and so generalises whole. Three
clauses are proved: the cell is sound at every m; it is invariant under
every refinement leaving any single guard dirty — and that clause came
out *stronger* than the argument needed, since a sunk guard makes the arrow
vacuously true whatever happened to the gap atom; and it dies exactly when
the full guard set is verified. The violation is therefore not merely
reachable at depth m−1, it is reachable nowhere else. One step was
left as prose at E33 rather than smuggled into the formalisation — that
a check inspecting fewer than m−1 atoms must leave some guard dirty
is finite counting, not logic — and E58 later proved it
(`length_ge_of_all_below`, below). Hence
**no constant-depth characterization of the hereditary grade exists**;
the cost of the full warranty grows with the number of dirty
inputs.

**And no structural criterion cheaper than enumeration exists either, unless P = coNP — the check
IS a tautology check** (E57, `ZHeredTaut.lean`, empty axiom list). The
fence family read the other way: put a classical formula ψ in the gap and
make the guard the *meter of verification* — excluded middle, which is not
a law here, reads `Z ∨ ¬Z = F` at a mark and T on any verified value, so
`G = ∧ᵢ (xᵢ ∨ ¬xᵢ)` is F while any guarded atom is dirty and T once
all are. The witness `G → ψ` reads T at the all-marked start (F → _ = T),
stays T under every refinement that leaves a guard marked, and reads
`T → ψ = ψ` at every full completion. So its T verdict is hereditary
exactly when ψ is true at every classical point: `hereditary_iff_taut`
— heredity of the witness ⟺ tautology-hood of ψ, for every ψ over the
guarded atoms. The witness has the size of ψ plus the guard, so a
procedure deciding the hereditary grade in time polynomial in the formula
would decide TAUT: the grade is coNP-hard, and a cheap exact criterion
would put coNP in P. (Membership in coNP — a revoking refinement as a
certificate, one greedy pass — is argued in prose and not formalised, so
the claim stops at hardness; "coNP-complete" is not claimed.)
What exists are SUFFICIENT structural conditions —
`NoGift.no_gift`, no mark under a negation, in an antecedent or under ⊕/↔ — and the reduction says the
gap between sufficient and exact is not one more theorem away but a
complexity class. MEASURED (`zheredtaut.py`): on all 2928 formulas of
depth ≤ 2 over two atoms as the generator enumerates them (2906
distinct — it lists 22 depth-1 formulas twice, which moves no verdict;
588 tautologies counting that list, 584 as a set; a second enumeration,
beside the regression pool's 2926 entries) and 2000 random formulas of
depth ≤ 3 over three atoms (171 tautologies), the brute-force hereditary
grade of `zverify.py` and classical tautology-hood agree on every one —
zero divergences.

**Result: a verdict is a pair (value, warranty grade).** The value is
greedy (local, fast); the warranty grades are global. Six verdict
classes now, and the honest advice differs by grade: **hereditary T —
build your house** (no verification path can revoke it); **sound T —
never a lie, but may stall to refusal before verification completes**;
T-until-verification — a ladder report (¬¬p), alive till the first
check; symmetrically for F, with F-until-verification as default deny.
The Frege cell is fenced by the top grade only; the middle grade
fences lying, not spoiling.

**The judge's report since v2.1.6: six dispositions, and E.** Beside the warranty grade of
ZTL's verdict, which this section defines and the judge still returns (field `grade`), the
judge reports a disposition of the claim: EARNED and REFUTED where every reading of every occurrence gives T,
resp. F (the forced outcome); UNEARNED, CLASSICALLY TRUE and UNEARNED, CLASSICALLY FALSE where it does not, but every completion of the dirty
atoms gives T, resp. F; ON CREDIT and OPEN where the completions disagree, with ZTL's verdict T,
resp. not T; E for a ground with no subject (§25). The dispositions are not the grades: p → p
on a dirty p has the verdict F, graded until-verification, and is UNEARNED, CLASSICALLY TRUE. For every
formula, each of the six dispositions other than E is the T-value of a ZTL formula over the
atoms of that formula (`ZSpeaks.judge_speaks_ztl`, empty axiom list) — a corollary of
expressive completeness, not a compositional translation: the formula is a J-DNF with 3^n
leaves. Every case falls under at least one of the six (`dispositions_partition` — coverage only; that
they exclude one another is not part of the theorem); the
implementation, past its search caps, reports UNSEARCHED and says so. Cost: EARNED and
REFUTED take one pass of the reading (`ZForced.foC_eq_fo`). The rest needs the completions, but only of the repeated
dirty atoms: with those fixed, every other dirty atom occurs once, and on such a formula the reading is exact —
when each dirty atom occurs once, the readings of the occurrences are exactly the completions — so 2^r passes
decide it, r the number of repeated dirty atoms; both the judge and the passport take this decision from ONE
function (`zread.stable`) (argued; checked against brute force on the pool, 0 disagreements; the judge caps the search by the form of the claim and then hands it to its own SAT search, §9). That a formula in which each atom occurs once is its own semantic minimization, so
that its compositional and thorough values coincide, is known [50, 51].

**A verdict carries a warranty; a refusal carries a receipt** (Lean,
`Receipt.lean` and `LabelExact.lean`, zero axioms). The forced outcome
answers N ("not forced") together with a label — which dirty atoms the answer is
still waiting on. That label is what makes a refusal accountable rather
than merely withheld, and it is now bounded from both sides.

*Nothing that could matter is omitted* (`receipt_complete`): for every
formula of the language, every valuation and every dirty atom, if
the label leaves that atom out then no value of it changes the answer.
Contrapositively — the reading that matters — **an atom that could
change the answer is always named.** The same holds in the register
that actually issues verdicts (`receipt_complete_greedy`). That second
theorem was predicted in writing to be FALSE, by us, before the census,
on the ground that the greedy lift is non-monotone and
connective-local; the census refuted the prediction (zero misses in
296,161 cells carrying a dirty atom) and the reason turned out to
be `greedy_agrees_when_decided` plus the shape of the greedy tables.
The prediction is recorded rather than dropped.

*And nothing idle is named — on a linear claim* (`label_exact_linear`):
if no dirty atom is read twice, every atom on the receipt is one
the answer is genuinely waiting on — there is a definite reading of the
other dirty atoms under which answering this one T and answering
it F give different verdicts. Two theorems carry that sentence. The
kernel's `pivotal` lets the reading of the others stay partial, and
`label_exact_linear` is proved with it; the definite form is
`label_exact_linear_definite` (`LabelExactDefinite.lean`, E60), proved
over the partial one rather than by a second induction: a side whose
forced outcome is N is a pending linear claim at a marking of its own, so `drivable`
pushes it to the value the other side does not have, the definite side
stays where it was by the monotonicity of the forced outcome (`ZForced.foC_def_mono`), and the
remaining marks inside the claim are filled. (For a day this sentence
said "definite" with only the partial theorem behind it; E59 found the
gap, softened the sentence, measured the strong form — 57,969 named
atoms on 48,759 pending linear cells, no failure — and E60 proved it.
Outside the linear class the same census finds 56,370 named atoms of
153,522 that no definite reading moves, `p ∧ ¬p` first among them.)

Three things this pair does not say, each of them measured.

* **Relevance cannot be tested one atom at a time.** `p ⊕ q` is linear,
  both atoms are named correctly, and neither moves the answer alone
  (the forced outcome of p ⊕ q is N at (Z, Z), (T, Z) and (F, Z) alike, and the greedy
  verdict F at all three). Single-atom probing — the
  notion we first measured against, which produced our own inflated
  over-approximation figures of 16% at depth 2 and 35% at depth 6 —
  systematically reports jointly relevant atoms as idle. Against the
  joint notion (the union of minimal jointly moving sets) the label is
  exact in 93% of 14,530 pending cells and never once too small.
* **The linearity hypothesis is load-bearing, not decorative**, and
  this is proved rather than asserted: `clash_names_an_idle_atom`
  exhibits `p ∧ ¬p`, where the receipt names an atom that no reading
  can move. All of the residual inexactness (7% — 994 of the 14,530 pending
  cells above, `lab/label/bench.py`) sits in cells where a marked atom occurs more than once — the same
  occurrence-independence that costs `p → p` and `p ∨ ¬p`.
* **The residue was attacked and did not yield.** A demand-driven label
  computed against reachable sibling values was built as a prototype
  and matched the existing label cell for cell — the existing analysis
  already IS that analysis. Closing the gap needs relational tracking
  of shared occurrences across branches, which is not cheap.

**And the residue cannot be closed cheaply at all — the exact receipt
is NP-hard** (E59, `ZReceiptHard.lean`, empty axiom list). Put a formula
ψ that does not read `a` beside the false that keeps the mark, `ψ ∧ ¬ψ`
— forced F wherever ψ is settled, N (not forced) wherever it still waits — in the witness
`(a ∨ (ψ ∧ ¬ψ)) ∧ ψ`. At the all-marked start the receipt names `a`
(`named`), by its own rule, both branches pending; and `a` was worth
naming exactly when ψ has a classical point (`pivotal_iff_sat`): with
`a := T` the claim reads ψ, with `a := F` it reads `ψ ∧ ¬ψ`, the two
differ precisely where ψ reads T, and a partial reading on which ψ
reads T lies below a classical one by the monotonicity of the forced
outcome. So deciding whether a named atom is idle is deciding SAT(ψ):
the exact receipt is NP-hard (membership in NP — a pair of readings as
a certificate — is argued in prose and not formalised, so the claim
stops at hardness and "NP-complete" is not claimed). The simpler
`a ∧ ψ` is no reduction, and the kernel says so (`conj_always_pivotal`):
under a reading that leaves ψ waiting, `a := T` gives the forced outcome N and `a := F`
gives F (the greedy verdict is F at both), so `a` is pivotal for every ψ without constants (with ψ = ⊥ it is not) — the false that keeps the
mark is what makes both sides wait together. Hence `labF`, complete and
exact on linear claims, is the forced cut, as `joint` is for the width:
with E57 and E58, the three grades the judge does not compute are the
three it cannot compute cheaply unless P = NP — hereditary (coNP-hard), exact width
(NP-hard), exact receipt (NP-hard). MEASURED (`zreceipthard.py`, the
judge's own forced outcome, and `pivotal` read literally, partial
readings included): on all 2906 formulas ψ of depth ≤ 2 over two atoms and 600
random formulas of depth ≤ 3 over three, `a` is named on every one,
"pivotal ⟺ satisfiable" holds on every one, and `a ∧ ψ` is pivotal on
every one — zero divergences.

Two auxiliaries carry the result. `drivable`: a pending linear claim
can be driven to T and to F (48,759 pending linear cells, every one
reachable both ways) — so a refusal never hides a foregone conclusion;
this is also what makes the exactness proof go through, since holding a
pending sibling at Z would hide the pivot. And `Linear.linear_no_loss`,
from the other direction: at multiplicity ≤ 1 no truth is lost.
Together, **on a linear claim the judge is exact in both directions —
it loses no truth and names no idle ground.** What remains imperfect
there is the over-grant, and that one comes from the collapse ¬Z = F
rather than from multiplicity (`¬¬p` has one occurrence and still
grants).

**And the over-grant has its own fence (Lean, `NoGift.lean`, zero
axioms).** The gift is the dangerous half — an unearned T is
indistinguishable from an earned one, where a refusal at least announces
itself — so the question is which claims cannot produce one. The answer
is an axis orthogonal to multiplicity: **negation.** If every dirty
atom of a claim stands under no negation (`ContextClosure.negFree` for
each mark — which also bars it from an implication's antecedent and from
`⊕`/`↔` entirely), then a greedy T survives every refinement of the
marks:

    no_gift : posMarks v φ → refines v w →
              evalF v φ = T → evalF w φ = T

`closure_coincides` was the one-atom case; what is added is all marks at
once and all PARTIAL refinements, which is what the hereditary grade
actually asks for.

Three things must be said with it, and each is proved rather than
asserted. **Only T is protected** (`F_is_not_protected`): `p ∧ p` sits
inside the fragment, is greedily F, and revives at `p := T` — measured,
950 of 1700 in-fragment F cells are revocable. The asymmetry is the
point: a refusal that later becomes a verdict is inquiry working. **The
fragment is sufficient and narrow** (`fragment_is_not_necessary`):
`p → q` with `p` dirty and `q` verified true cannot be moved by any
refinement, and sits outside — and outside is where most safe verdicts
live, 66% of hereditary verdicts at depth 2, rising to 99% at depth 6.
Outside is unguaranteed, not unsafe. **And the two fragments are
incomparable**: gifts do not need multiplicity (594 linear cells gift at
depth 2) and in-fragment claims may read a mark twice without gifting
(184 such cells). Negation is the axis of the gift; multiplicity is the
axis of the loss.

Measured before the proof was attempted, predictions frozen in
`lab/nogift/PREDICTIONS.md`: 323,530 cells over three pools, zero gifts
inside the fragment; all five predictions held, including the one
recorded as the weakest.

Measured before each proof was attempted, in the order the method
requires: 412,593 cells for completeness, 14,530 pending cells for the
joint-exactness figure, 128,372 linear cells for exactness (zero
inexact), 48,759 for drivability. Label propagation of this kind is old
— de Kleer's ATMS [40] — and is named here rather than presented as
new; what is ours is the pair of bounds on this particular label.

**What the receipt cannot answer: how many at once (MEASURED).** The
label says which grounds could matter. It never says how many must be
settled *together* before anything moves, and the difference is
operational. Define, for an unsettled claim, its **width**: the size of
the smallest set of dirty grounds that, filled together, moves the
verdict. Width 1 is ordinary incremental inquiry — go check this one.
Width ≥ 2 means no partial progress is possible: the whole
configuration must be produced before anything at all happens.

**Width 1 dominates, and the judge's one-ground order is usually
honest**: 93% of unsettled cells over the exhaustive depth-2 pool, 91%
over random depth-5 formulas across five atoms. **But width is not
bounded.** The hunt found width reaching the number of available
grounds — 4 of 4 at four atoms, 5 of 5 at five, over ~24,000 unsettled
cells. The honest statement is a limit rather than a defect:

> **Step-by-step inquiry is not always possible.** There are claims of
> any size for which nothing moves until every dirty ground is
> filled at once.

That is Meno's second horn in a measurable form, and it is measured
narrowly: the claim is about this calculus's own pool, not about
inquiry in general.

**The prediction behind this was right in its conclusion and wrong in
its witness**, which is worth recording. We predicted unbounded width
with xor chains as the witnesses, having worked `p ⊕ q ⊕ r` by hand.
That formula has width **1** — the inner xor collapses to a definite
value and the outer one is sensitive to the last ground alone; the
hand-calculation had tested two atoms of three. Wide cases exist for every n:
p₁ ∧ … ∧ pₙ, all dirty, stays F until every conjunct is verified true, so its width is n. Among formulas in which no single ground looks decisive the wide
ones are irregular, and were hunted.

**Width is invisible to the label**, and this is the
over-approximation half of §19 showing its operational face: `p ⊕ q ⊕ r`
names all three grounds and has width 1; `p ⊕ q` names both and has
width 2. So the fix could not be a better label — it had to be a new
computation. The judge now reports a `joint` field: when no single
ground moves the matter, it names the grounds that must be filled
together and says plainly that a one-at-a-time order would be empty
work. The exact width is **deliberately not computed** — that search is
exponential in the number of marks, and what a reader needs is the
difference between "go check this" and "no single check will move
this", not the cardinality.

**And the restraint is forced, not chosen** (E58, `ZWidthHard.lean`,
empty axiom list). On E57's witness `(∧ᵢ xᵢ∨¬xᵢ) → ψ` at the all-marked
start, nothing short of the whole guard moves the verdict — a refinement
that leaves any guarded atom marked keeps the guard F and the verdict T,
so every moving set contains all n+1 guarded atoms (`no_move_below`,
with the counting step E33 left as prose now proved:
`length_ge_of_all_below`) — and the whole guard moves it exactly when ψ
has a falsifying classical point (`width_iff_refutable`). The width of
the witness is therefore n+1 or nothing, split precisely by whether ¬ψ
is satisfiable: "is the width ≤ k?" is NP-hard (the witness carries
SAT(¬ψ); that a moving set with its values is a certificate, one greedy
pass, would give membership in NP — argued in prose, not formalised, so
the claim stops at hardness and "NP-complete" is not claimed). Width 1 is
cheap — 2m evaluations, which is what `joint` does — and the exact width
cannot be, unless P = NP. Together with E57 (no width at all ⟺ hereditary
⟺ a tautology check) and E59 above, the three grades the judge does not
compute are the three it cannot, unless P = NP: one coNP-hard, two NP-hard. MEASURED
(`zwidthhard.py`, the instrument's own `width`): on the same 2928-entry
enumeration of depth ≤ 2 over two atoms the witness's width is 2 on the 2340
non-tautology entries and undefined on the 588 tautology entries (584 as a
set); on 600 random
formulas of depth ≤ 3 over three atoms, 3 on 544 and undefined on 56 —
zero divergences from the theorem.

**Somebody's will: a dirty name that is a decision (MEASURED + Lean, 2027-01-01).** "Verify it" is the right advice for a fact nobody has checked and an empty one for a
decision nobody has made: "the supplier delivers on Friday". Write W for such a name. W is not a fourth value: it answers T or F at each occurrence, as its owner decides, and never
appears at the output; nor does it have tables of its own, since what it can make of a formula is exactly the dirty reading of §2 (`says_iff`). The judge therefore keeps the verdict and
changes the advice. The theorems (`ZWill.lean`, zero axioms, for every propositional formula): the mark moves neither the verdict nor EARNED, REFUTED or the classical reading
(`mark_moves_nothing`); a formula without constants whose every name is a will can come out true and can come out false, a classical law or not (`breaks_every_law`); an earned side
settles a disjunction and a refuted side settles "not both", whatever the will answers (`fact_binds_or`, `fact_binds_nand`); and a claim classically true in every completion is EARNED
once the names that occur in it more than once are answered the same throughout, whatever the answer (`a_promise_settles`), and not before (`promise_is_needed`). So a mark of this kind is
cleaned not by a check but by a deed; and a promise, if kept, settles what was open only because the answer could change between two reads. Two limits. To call an unchecked fact a will silences the request to check it, though it
does not get the claim through: the owner is named in every answer, and which names are decisions is said by whoever lays the document. And the judge does not assume that a promise is kept. In the table of §11
the crocodile becomes plain: his deed is free, his word is broken by either deed (`crocodile_breaks_his_word`), while the liar has no deed at all. Near by: logics of agency (Belnap, Perloff and
Xu 2001) reason about the choices themselves; non-deterministic matrices (Avron and Lev 2005) let a table leave the answer open. To be added to the references.

## 20. Evidence combination: conflict is not laundered (MEASURED + Lean)

Pieces of evidence about one value are constraints; **combination =
intersection**. Measured:

* **The unification result** (a theorem for interval constraints,
  `ZCombine.lean`; measured beyond them): verify of §19 is a special case of
  combination (a singleton witness [v,v]); verification and evidence
  fusion are one operation. An honest side effect: the act of checking
  can itself earn a conflict (verify 7 against m∈[0,5] — the checker
  against the prior evidence).
* **An empty intersection is an earned contradiction of sources** (a
  sound F for the verdict "both are honest"), not noise for
  renormalization.
* **Zadeh's paradox (1984), resolved in Smets' favor.** Two doctors
  almost exclude a tumor (0.01 each); Dempster's rule renormalizes the
  0.9999 conflict away and outputs "tumor = 1" — an unshakable false
  certainty. Smets' conjunctive rule (TBM) keeps the conflict in m(∅) —
  our approach: the conflict is exhibited, the diagnostic verdict is
  refusal until the doctors are sorted out. **Renormalizing conflict is
  the same laundering of ignorance as the uniform prior (§16), in the
  chapter on combination: one principle, two diseases.**
* **The sixth twin: provenance polynomials
  (Green–Karvounarakis–Tannen, 2007).** The pedigrees of marks (§14)
  grow into polynomials over sources: a fact with derivations A·B + C
  stays alive while at least one monomial lives; retracting a source
  zeroes a variable. An algebra of trust in derivations, measured on
  retraction scenarios.

The twin count: **six** — NaN, NULL, taint/IFC, abstract
interpretation, imprecise probabilities, semiring provenance.

**The sixth twin is a proved obstruction, not an embedding; this section's own
claims are kernel-checked below.**
`ZProv.lean` (empty axiom list) proves that the greedy operations admit no semiring
structure — no neutral element for `zor`, none for `zand`, the mark being the
obstruction (`greedy_no_additive_unit`, `greedy_no_multiplicative_unit`,
`greedy_obstruction`); the embedding earlier versions proved went into the Kleene
register and was removed with it. See §27 for what that says and what it does not.
It locates the twin, and does not settle this section. The section's own
three claims — combination as intersection, the earned contradiction of an
empty intersection, and the Zadeh case — were measured on worked scenarios
with `zcombine` first and are kernel-checked below (`ZCombine.lean`, E39); the tag stays MEASURED + Lean for what the closing
paragraph names as measured only. One further thing belongs here and is not
comfortable: our own probe against the installed package
(`db/probe_provenance.py`, PostgreSQL 16.14 / ProvSQL 1.13.0-dev) found that
semirings already do the cascade, the alternatives and the exposed set, and
that ProvSQL also carries magnitudes through aggregation — which an earlier
version of this corpus denied in print. That denial is withdrawn. Anyone
needing those four things should use ProvSQL; what this paper adds is
where their algebra provably cannot sit: in ZTL's verdict register.

**Kernel-checked** (`ZCombine.lean`, empty axiom list). Combination is the
meet of constraints and its members are exactly the values both sources
allow; an empty meet is an EARNED contradiction in the sense that makes the
word mean something — no value whatever satisfies both, so the refutation
holds under every reading; and verification is that same operation against a
singleton, which is why the act of checking can itself earn a conflict when
the checked value lies outside what was already known. One operation, proved,
not two.

**And Zadeh's paradox is now a theorem rather than an anecdote.** Two doctors,
three diagnoses, each giving the tumour one part in a hundred and disagreeing
about the rest. Dempster's rule intersects the focal elements, discards what
intersects to nothing — 9999 parts of 10000 — and what survives sits on the
tumour alone. By the threshold theorem proved for their own theory in §16,
the verdict is then T and belief is full: an unshakable diagnosis
manufactured from two one-percent opinions. *The certainty is derived inside
our machinery, from their rule, using our theorem about their theory* — not
criticised from outside. Retaining the conflict instead puts the mass on the
empty focal, and the assignment is then improper: no verdict is issued and
the conflict stays visible. That is the refusal this section describes, and
it is a theorem about the precondition rather than a further verdict.

*Still measured, not proved:* the unification of verify with combination is
proved above for interval constraints only, and the provenance-polynomial
bullet stays measured: `ZProv.lean` (§27) proves only that its algebra has no home in the
greedy operations. The Smets/TBM reading of
`m(∅)` as a modelling decision rather than an error is a position, not a
theorem, and is not claimed as one.

## 21. Logical time: verification is the only clock (MEASURED + Lean)

ZTL owns no physical clock, and §7 keeps it honest: duration, tense and
"how long" are outside the system's axis. Yet one clock was inside the
calculus all along, unnamed. The verification operation of §19 is a
tick: one act `verify` resolves one mark into an earned classical
value. A moment is a marking; the past is the verified prefix; the
future is a tree — every remaining mark can resolve either way, so
time branches, and "everyone's time differs" is just the choice of a
path through one tree.

**The ladder is a temporal logic.** The central identification costs
nothing and buys the whole layer: the warranty ladder of §19, read on
the verification tree, is a system of temporal quantifiers —

* *until-verification* — true **now** (the present tense of a verdict;
  credit);
* *sound* — true **at every ending** (all completed traces agree; the
  road may wobble);
* *hereditary* — true **always along every path** (the invariant of
  the tree; never revoked).

The modal layer of §17 is the statics of this structure (worlds =
completions); the temporal layer is its dynamics — the paths through
the partial refinements between here and the endings.

**Measured** (`ztime.py`; the grade automaton over the exhaustive
depth-≤2 pool, 2,906 formulas, 29,812 ticks): the hereditary states
absorb — not one tick leaves them (0 violations); no compound formula
is ever caught waiting (greediness in temporal costume); ground can
arrive all at once (14,818 direct U→H jumps) and credit can worsen
before it settles (108 S→U demotions); every completed trace ends
hereditary — the arrow of logical time points at the shelf (130 of
130); and settlement can come early — 68 of 130 traces reach a
hereditary verdict with marks still unresolved (after `p:=T` the
verdict of p∨q no longer cares about q). Settling times run from 0
(¬(p∧¬p) is born on the shelf) to every-mark (⊕ needs them all).

**Lean** (`lean/ZTime.lean`, empty axiom list, structural — for every
formula, marking and tick, not an enumeration): absorption (a
hereditary verdict survives any tick with its grade), the arrow (a
fully verified marking is hereditary), and the ladder inclusion
(hereditary ⟹ sound; an ending is a refinement). The proofs are
pointwise throughout — no function extensionality enters.

**A conjecture that lived one hour** — kept, as the method demands.
The first sweeps found no tick that ever *enters* the sound-only
grade, and for an hour the conjecture stood: *sound is a birth grade —
verification spends it but cannot mint it*. The proof attempt broke at
a specific spot, and the spot folded into a counterexample: the pools
had been shallow. The selector φ = (a ∧ X) ∨ (¬a ∧ p) with
X = ¬¬p ∨ (q ∨ ¬q) walks F/U → (a:=T) → T/S → (p:=T) → T/H from the
all-marked start: soundness is *earned* — by the tick that verifies
which world you are in — and the full strict ladder U→S→H is realized
rung by rung (`ztime.py` §§5–6, the record of the death included).

**The consumer sentence of the layer:**
once a verdict is hereditary, every remaining check buys nothing —
stop paying.

## 22. Epochs: expiry and the boundary theorem (MEASURED + Lean)

The time of §21 is monotone: ground only arrives. Institutions live in
non-monotone time — confirmations lapse, registries are re-pledged,
facts are authoritatively changed. The anti-tick `expire` returns an
earned value to the mark, and with it the layer splits into two
chronologies that must never be conflated: the *knowledge* chronology
(verify — learning more about the same world) and the *validity*
chronology (expire — the world becoming different). A maximal
verify-only stretch is an **epoch**; an expiry opens a new one. A
composite event — authoritative revocation — is deliberately a
composition, expire + verify of the new value, so that one event
cannot hide two institutionally different facts.

**Measured** (`zexpire.py`): hereditary is a warranty against future
*verification*, not against the *loss of ground* — a fully verified
conjunction (T/hereditary) falls to F/until-verification on a single
expiry; and the "checks saved" of §21's early settlement are revealed
as a loan against the expirable ground: the settled verdict survives
the death of its shortcut iff the saved checks were verified before
the clock ran out — expiry-insurance, priced by the core.

**The Epoch Boundary Theorem** (`lean/EpochBoundary.lean`, empty axiom
list, structural). Call a verdict *epoch-blind* at a marking if it is
invariant along every finite chain of verify and expire events — i.e.
if the protocol refuses to distinguish epistemic refinement from
validity change. Then, within this model (markings over {T, F, Z}, the
greedy evaluation, the two event kinds):

> a verdict is epoch-blind **iff** it is constant over all markings
> whatsoever (`epoch_boundary_iff`) — its value does not depend on its grounds.

(Constant is not the same as containing no atoms: ¬(p ⊕ p) contains p and is T under
every marking, so it is epoch-blind.)

Contentful conclusions cannot survive unrestricted epoch crossing; the
empirical census (2,906 formulas, 0 contentful survivors) is thereby
upgraded from evidence to a theorem for every formula of the language.
A separation witness (`epochs_matter`) completes the picture: a
hereditary verdict destroyed by one expiry — so intra-epoch warranty
and cross-epoch persistence are provably different notions, and the
epoch boundary is a logical necessity, not an administrative
convenience.

**The institutional reading.** For an admission formula over grounding
atoms the layer yields a three-coordinate cell — epistemic status
(the global supervaluation of §17: Z is *not established* and is never
conflated with falsity), operational decision (the greedy verdict:
default deny), and warranty grade — and an event ledger in which every
verification tick carries its source. The closed-world loan — "no
proof of revocation, hence not revoked" — is refused in the form
in which it is made: ¬R at R = Z evaluates F/until-verification. (Other forms of it, such as ¬(R∧R), do come out T on the mark; the judge then says ON CREDIT, not EARNED.) As a
fact it can enter only as a tick without a
source, which the ledger exposes as an *ungrounded verification
event*. A worked, frozen artifact (admission condition; expiry branch;
revocation branch; the rejected ungrounded tick) ships in the
repository (`vrg/epoch_artifact.py`, deterministic JSON ledger).

## 23. The price of derivations: transport, not creation (MEASURED + Lean)

The census of §3.1 concerns laws; it extends to *paths*. Take the 12
entailment rules of §3.2 that hold on marked data as the only links, the
2 that do not (¬¬-elimination and tautology-in-conclusion) as a loan
library, and
close premise sets under chains, bounded to a 153-formula pool over
three atoms; every closure is cross-checked against the semantic
entailment of §3.2 (0 violations — the chains never lie;
`zderive.py`). Three facts emerge.

**From nothing, nothing — even on credit.** The closure of the empty
premise set is empty, with and without the loans: the battery has no
axiom rule. And yet ZTL-tautologies *exist* — the guarded forms
¬q → ¬q and ¬(p ⊕ p) are true under every assignment, because denial
is classical (¬Z = F; §3.1's "a denial is free") — and the battery
cannot mint even those. The twelve rules are *transport, not creation*:
classical logic mints truth from form; ZTL's free truths must *enter*,
as verified premises.

**The one-way street, priced.** From {p} the ladder ¬¬p is earned
(¬¬-introduction holds); from {¬¬p} the closure under the twelve is {¬¬p}
itself, and the ¬¬-elimination loan unlocks fourteen formulas — the
first measured *on-credit derivations*, p among them. What
classical logic cannot even see (the step is invisible inside it) is
here a priced borrowing with a named creditor.

**The gap, honestly.** The rules are incomplete for the semantic
entailment even on the small pool ({p}: 24 entailed, 15 derivable) —
part pool-boundedness, part missing law-rewrite links, part genuine;
the split needs a bigger pool, not a claim.

**Kernel-checked** (`ZNoAxiom.lean`, empty axiom list), and in the general
form the 153-formula closure could only sample. Two halves that say something
only together.

*The tautologies exist under EVERY valuation, marks included.* `¬q → ¬q` and
`¬(p ⊕ p)` are T for every assignment, not merely across a pool — this is
where the greedy denial earns its keep, since `¬Z = F` is classical and no
mark can drag a formula built on denials down.

*And nothing is derivable from nothing — for ANY closure calculus whose every
rule demands a premise.* The theorem is about Hilbert-style closure systems: a rule
maps premises to a conclusion and discharges nothing. Not "these twelve rules
happen not to derive it": no such system can, whatever its rules are. A calculus
that discharges assumptions is outside it — natural deduction's →I derives ⊢ p → p
from the empty set by discharging p. Together: **there is a formula true under
every valuation that no premise-requiring closure calculus derives from the empty
set.** Truth of that shape has to be brought in, not minted — which is what
"transport, not creation" says.

*What is hypothesis and what is conclusion.* That the twelve rules of
§3.2 all have non-empty premise sets is a fact about the battery, recorded
and measured there; it is the HYPOTHESIS of the theorem, not its conclusion.
What is proved is that the hypothesis suffices, for every rule set at once.
The one-way street and the incompleteness gap in this section remain measured.

## 24. Identity: a `=` predicate on credit (MEASURED + Lean)

The first-order layer of §6 had quantifiers but no identity. We add it,
and the zero-trust principle turns the classical axioms of identity —
reflexivity and Leibniz's substitutivity — from free laws into *earned
verdicts*. The reading is the native one: a domain individual is a
*reference*, and a **marked** individual is one whose reference is not yet
verified — the individual-level face of Z (§10), a null pointer, an
unresolved description, `1/0`. Equality inherits the mark:

    Eq(a, b) = T   if a, b are grounded and denote the same object,
             = F   if a, b are grounded and denote different objects,
             = Z   if a or b is a marked (dirty) reference.

Four facts, all measured total in `zeq.py` over a domain of grounded and
marked individuals, and all kernel-checked in Lean (`ZEq.lean`, nine
theorems, **empty axiom list**) — on a fixed five-individual model (three
grounded, two marked), as instance certificates rather than structural
theorems over a class of models; the exhaustive statement is the
measurement. The positive half is no longer instance-bound:
`ZEqGeneric.lean` (§25) proves it for an arbitrary type with decidable
equality; what stays exhaustive is the failures, which need only a
countermodel. (Leibniz here is a one-line `congrArg`: once an equality is
earned, `=` is genuine identity, so substitution is congruence — the
content is in *when* it is earned, not in the substitution.)

- **Reflexivity is earned.** `Eq(a,a)` is T for a grounded reference but
  **Z** for a marked one — self-identity is not free; a dirty
  reference is not even certified equal to itself. This is the applied
  regularity R3 (§26), *identity is not earned*, now made a predicate: it
  is the same phenomenon as the uncertified `id` on a marked argument
  (§14), the non-registrable stream `x ≠ x` (§13), and `1/0 = 1/0 → Z`
  — where `1/0` is a reference whose denotation fails (§25), not a numeric
  expression of §15, whose numbers read `e == e` as jointly forced T. Reflexivity is therefore *not a law* (`refl_not_free`), the exact
  identity analogue of `¬¬p = p`, which needs ground.

- **The rule/law split (§3.2), on identity.** Symmetry holds as a rule
  (`Eq(a,b) ⊨ Eq(b,a)`, no violations) but the biconditional *law*
  `Eq(a,b) ↔ Eq(b,a)` fails wherever the equality is Z — because `↔` over
  Z is F (quarantine is detectable, `↔(Z,Z)=F`). Transitivity holds as a
  rule.

- **Leibniz substitutivity survives as a rule — salva veritate, not salva
  Z.** `Eq(a,b), P(a) ⊨ P(b)` for every generic predicate P, and `Eq(a,b) ⊨ P(a) ↔ P(b)` if P is two-valued on grounded references, as in `zeq.py` (a P that is Z at a grounded a gives ↔(Z,Z) = F; zero
  violations of the licensed substitutions): an earned equality means the
  two references are literally the same object (`eq_forces_same`), so
  substitution is congruence (`leibniz_congr` is a one-line `congrArg`).
  Where a reference is dirty the equality is never T, so the
  substitution is simply never licensed — you cannot launder a mark
  through identity (`no_laundering`).

- **Identity of indiscernibles fails on the mark.** Two distinct marked
  references are indiscernible — Z under every generic predicate — yet
  `Eq(m₁,m₂) = Z`, not T. Dirty references are not made equal by the
  mere absence of a distinguishing predicate.

So ZTL keeps the *consequence relation* of classical identity (Leibniz,
symmetry, transitivity as rules) and loses exactly the free half —
reflexivity-on-credit and indiscernibility-on-credit — by the same coin as
everywhere else. And the marked individual is the seed of the next
section: a non-denoting term is a dirty reference.

## 25. Free logic and definite descriptions: the mark as non-denotation (MEASURED + Lean)

Classical logic assumes every singular term denotes; *free logic* drops
that assumption. Its schools disagree on what an atomic statement about a
non-denoting term is worth — negative free logic says **false**, positive
says some are **true**, supervaluational leaves a **gap** (but keeps
excluded middle super-true), and the neutral school (Lehmann; weak-Kleene
on non-denoting atoms) gives it a **third value**. ZTL's answer is the
neutral one made operational — the atom takes the **mark** Z — with one
decisive difference: the mark is **greedy**. It does not propagate as a
gap and does not complete to a super-true middle; it evaporates at the
first operator, so excluded middle on a non-denoting atom is **F**, not a
gap and not super-true. Z was always the value of "dirty until
verification cleans it"; a description not shown to denote is precisely that.

The spine is a bridge back to §24, and it is Quine's *"no entity without
identity"* made literal:

        E!(t)  :=  Eq(t, t)          — existence *is* earned self-identity.

A grounded reference is equal to itself, so it exists (E! = T); an
unresolved reference is not, so E! = Z. Non-existence is therefore not
asserted through E! — `¬E!(τ) = ¬Z = F`, always — but it is still sayable:
a domain verified to be empty of φ earns `¬∃x.φ = T`, so "the F does not
exist" is asserted Russell's way, as a denied existential. E! and ∃ part
company on the negative side, and Russell's paraphrase is the honest way to
deny. A definite description
`ιx.φ(x)` — "the x such that φ" — denotes the unique grounded satisfier of
φ, uniqueness decided by the `=` of §24; with zero or several satisfiers
it is a marked reference. This is Russell's uniqueness, but failure lands
on the mark, not on falsity.

Measured in `zdesc.py`, with the first-order core in Lean (`ZDesc.lean`,
eight theorems, **empty axiom list**):

- **The sharp divergence: excluded middle.** For a non-denoting atom,
  `P(τ) ∨ ¬P(τ) = F` in ZTL, whereas supervaluational free logic makes it
  *super-true*. ZTL marks the gap rather than completing it; the mark is
  the atom's value and never a compound's: Z ∨ ¬Z = Z ∨ F = F, so the middle
  is not excluded (`lem_fails_nondenoting`).
- **Divergence from Russell.** "The present king of France is bald" is
  **F** on Russell's `∃x(Kx ∧ unique ∧ Bx)` and **Z** in ZTL: same
  sentence, Russell asserts falsity, ZTL refuses the assertion and marks
  it. (Compare §18, where Russell's *paradox* is contained rather than
  exploded — the same refusal to assert on unearned ground.)
- **Greedy propagation.** `P(τ)` alone is Z, but `P(τ) ∨ ⊤` is T
  (`mark_evaporates_in_compound`): a non-denoting term poisons only the
  atom, never a compound.
- **An internal witness.** `1/0 = ιx.(0·x = 1)` has no grounded x, so it is
  a marked reference and `1/0 = 1/0` is Z. Here `1/0` is a reference whose
  denotation fails, not a numeric expression of §15: §15 has no `1/0`, and its
  numbers, which denote, read `e == e` as jointly forced T.
- **Free universal instantiation.** The classical law `∀xφ ⊨ φ(t)` FAILS
  for a non-denoting t (`∀xφ` is T over what exists, `φ(τ)` is Z, and
  `T → Z = F`); the repaired free-logic law `∀xφ, E!t ⊨ φ(t)` holds, with
  existence the earned self-identity of the spine. Quantifiers range over
  what exists.

The nearest ancestor is Kleene's partial logic (an undefined term takes
the third value, motivated by partial recursive functions); ZTL's delta is
that the mark is **greedy**, so a non-denoting term inside a
tautology-shaped compound still collapses to a verdict rather than staying
undefined. *Where this stands:* the identity-of-indiscernibles failure and the
free instantiation law are now theorems in Lean on the empty axiom list
(`ZIndisc.lean`, `ZFreeUI.lean`), alongside the `ι` operator, the existence
bridge, and the excluded-middle divergence. Both were measurements until
2026-09-04; the gap was never the size of the domain but the order of the
quantifier — indiscernibility ranges over predicates, and a finite named
list of them keeps the check decidable where the function type would not
be. *Where the boundary now runs:* a falsified law needs one countermodel and
has it, so those failures hold generally. The positive half of identity is
no longer domain-bound either — `ZEqGeneric.lean` proves it for an arbitrary
type with decidable equality and an arbitrary choice of marked references:
an earned equality is genuine identity, substitution through it is
congruence, equality is never earned through a mark, reflexivity holds
exactly on the verified, and indiscernibility forces identity among grounded
references. The positive half of the instantiation schema went the same
way the next day — `ZFreeUIGeneric.lean` proves it for an arbitrary type
with decidable equality, an arbitrary marking, an arbitrary V-valued
predicate and an arbitrary range: wherever the premise `∀ᴳφ ∧ E!t` is earned
so is `φ(t)`; on a marked term the premise is never designated, so the schema
licenses nothing there; the repair is not vacuous; and an empty range is no
loophole, since the refusal comes from the mark rather than from the range
being inhabited. *What is still finite is the RANGE, not the domain*: a
strict universal has to be computed, and computing one over an unsurveyable
range would be exactly the survey this logic refuses to call an act. What
remains proved by exhaustion is now only the failures, and necessarily so:
over an arbitrary domain they are false, since a domain without marks is
classical and there the laws hold. A countermodel belongs in a witness, not
in a general theorem.

**The indefinite description, and choice as an act.** The definite `ι` has
a companion: Hilbert's ε, the choice term `εx.φ` — "*an* x such that φ".
Where `ι` demands uniqueness, ε demands only a witness and picks a
canonical one; where none exists, the choice is unearned and `εx.φ` is a
marked reference. Three facts (measured in `zeps.py`, core in `ZEps.lean`
on the empty axiom list). First, the **ε–∃ bridge**: `E!(εx.φ) = T` exactly
when `∃x.φ` — the choice term denotes precisely when the existential is
earned, and in ZTL the existential is itself the strict-T witness of §6, so
the two coincide. Second, `ι` and ε **divide the labour of reference**: on
a uniquely-satisfied φ they agree, but on a multiply-satisfied one `ιx.φ`
is marked (no unique referent) while `εx.φ` denotes a choice. Third, **the
empty choice is the mark** — `εx.(⊥)` earns Z, never a free F: to choose
from nothing is not an act. This is the operational reading of the
Hilbert operator — a choice is an act, and only an act grounds a term —
the same discipline the whole logic runs on, now at the level of singular
terms.

**Note (v1.4): three kinds of non-denoting are marked alike, and that is
the right answer at the level of value.** A description can fail to denote
in three ways — no satisfier, several satisfiers, or a satisfier whose
denotation is simply dirty — and `zdesc` gives all three the same
mark. The Lean theorems say so directly: `iota_empty_marked` and
`iota_multiple_marked` both return Z, and they are right to. Both are
non-denoting, neither earns existence, and *as a value* nothing separates
them. The distinction between the three is real, but it does not live in
the calculus.

We looked, because it seemed as though it should. Measured 2026-08-19
against the published code, imported and unmodified: **no verdict changes
anywhere.** `E` is a typed evaluation event, not a value; it does not
enter connectives; every compound answers exactly as before. So the
honest headline is the negative one — *the distinction buys no logical
power at all*, and nothing in the published semantics of this section
needs correcting.

**Where it does live is one floor up, in the work order.** The judge does
not only answer; it names the next check. In all three cases it named the
same one, and only one of the three can be carried out. With no
satisfier there is nothing to examine and never will be. With several
satisfiers examining does not help either, for a different reason: the
world is not missing anything, the claim is, and what is owed is a
*stipulation* rather than a check — the corpus already had the word and
was not using it here (`zpassport`: UNDERDETERMINED, several classical
models fit; stipulate one and the claim grounds). Only where the
denotation is merely dirty is "go and check" a real instruction.
Worse, the first two were marked OPEN — a status asserting the question
can be opened.

That is a defect of instruction, not of verdict, and the two are
different objects. It was invisible from inside the calculus precisely
because the calculus was behaving. The repair is in the disposition
layer: a new disposition — the fifth at the time of v1.4, a historical count; the
judge now reports six dispositions and E (§19), and this one is E (the judge's
dispositions are the kinds of work order it can issue) — for "this ground has no subject", a rule that
no order is issued which is already known to be unfillable, and — since a
declaration of absence is a premise rather than a discovery — a bill: on
declaring that a ground has no subject, the judge names which settlement
that declaration foreclosed. Where the ground would have decided the
matter, the bill is heavy and the declaration becomes contestable on the
world; where the matter stands on other grounds, the bill is empty. A
missing subject halts its own predicate, never the proceeding. None of this is an erratum against the published
record, and it is recorded here rather than quietly folded in, because
the temptation to inflate a correct verdict with a wrong instruction into
a semantic correction is exactly the kind of over-claim this paper spends
its caveats resisting.

## 26. Cross-cutting regularities

Three facts recurred in every applied chapter; we fix them once.

**R1. Two levels of equality.** On every floor (sets, functions, samples of
arithmetic; for numbers x + y = y + x is forced, `ZNumNames.comm_forced_numbers`) the operations coincide at the representation level (the
machine sees equality), yet verdict-equality refuses: the very act of
recognizing identity is default deny. The engineering level serves the
solver, the verdict level serves assertions.

**R2. Two-registeredness reproduces itself.** The verdict and solver
variants of each construction (preimages, cardinalities,
probabilities) arise without special design — as consequences of the
generating principle and of the split between the verdict and the solver's phase
(§9, §10: a phase that is never a truth value of the tables).

**R3. Apartness is earned, identity is not.** The difference of two
dirty objects is earned by a finite witness (diverged intervals,
diverged prefixes); identity is earned by nothing short of full
verification. Hence in one stroke: {Z,Z} ≠ {Z}, s−s ≠ 0 for a sample s (two
acts of measurement are two numbers), the non-registrability of streams
(§13), and the NaN signature x ≠ x. A name is not two objects: for a number
m, m−m = 0 and m == m hold (§15, `ZNumNames.lean`) — R3 speaks of what is
dirty, not of what is named twice.

## 27. Roadmap

~~a syntactic cut-elimination procedure with complexity bounds~~ — DONE,
E55 (`ZCutElim.lean`, §5): the procedure, its bound `B0` as a function, the
classical pair refused on atoms and granted on compounds; what remains open
there is whether the bound can be tightened — measured loose by more than four orders
on the pools, and a tightening would need the hard instances the pools lack;
the mining of the equivalent
quasivariety scouted in §3.7 (axiomatization, subquasivariety lattice,
a representation theorem replacing Plonka sums — a separate work);
a cheap characterization of the hereditary warranty grade of §19
(sound is one pass over completions; is hereditary computable without
enumerating refinements? — MEASURED narrowing, 2026-07-12/13: the
fence depth is exactly m−1 in the number of marks — sufficient for
every sound verdict (violations cannot hide in full completions) and
necessary by the guard family (b₁∧…∧b_{m−1}) → (a→a), checked at
m = 2,3,4,5 (`zverify` §§5–6) and since proved for every m
(`ZFenceDepth.lean`, §19); hence NO constant-depth
characterization exists — and E57 (`ZHeredTaut.lean`, §19) closes the
remaining question: no structural, non-enumerative criterion exists
either, unless P = coNP, because heredity of the guarded witness
`(∧ᵢ xᵢ∨¬xᵢ) → ψ` is exactly tautology-hood of ψ — and E58
(`ZWidthHard.lean`) does the same for the width: n+1 iff ¬ψ is
satisfiable, so the exact width is NP-hard and `joint`'s width-1 cut is
the right one — and E59 (`ZReceiptHard.lean`, §19) does the same for the
receipt: a named atom is idle exactly when its sibling is unsatisfiable,
so the exact receipt is NP-hard and `labF`'s candidate list is the right
cut);
A Lean port of the parameter (arbitrary-domain) tableaux of §6 — BEGUN,
and the two pieces done are the ones that decide what the rest costs.
`ZParamSound.lean` measures the tier of the four rules (see §6): three are
sound on the empty axiom list and the fourth is not. `ZParamSyntax.lean`
lays the ground BOTH quantifier rules stand on — the monadic syntax with
parameters, satisfaction as a RELATION rather than a computation (forced:
the greedy ∀ over an arbitrary domain is not decidable), and the two lemmas
without which neither rule is licensed. FRESHNESS: reassigning a parameter
that occurs nowhere in a formula leaves every verdict of it unchanged,
quantifiers included — this is what lets δ name a witness. INSTANTIATION:
putting a parameter into a formula is the same as putting its value on the
evaluation stack — this is what lets γ and δ instantiate at all. Every
soundness argument for these rules is those two plus bookkeeping. (The
instantiation lemma REPLACES a stack position rather than inserting one,
because `inst` does not shift the other indices; written the other way the
two sides disagree above the substituted depth, and the error would surface
only in the tableau, files later.) The RULE STEPS are then proved on branches
(`ZParamTableau.lean`): γ on T:∀ instantiates with any parameter already in
play and the model does not move at all; δ on T:∃ points a FRESH parameter at
the witness, and that this disturbs nothing else on the branch is exactly the
freshness lemma earning its place. Both preserve satisfiability, which is
what a sound step has to do. The third, γ on F:∃, is stated with an explicit
TOTALITY hypothesis about the model rather than proved outright: it needs a
value for the instance, and over an arbitrary domain the existence of a value
for a quantified formula is itself classical. The hypothesis is visible in
the statement instead of hidden in the definition of satisfaction, where
every other theorem would have paid for it — the same split measured in
`ZParamSound`, reappearing one level up. CLOSURE is proved too
(`ZParamClosure.lean`): a closed branch — two clashing signs on one formula —
has no model. That needed a lemma which is not a definition once satisfaction
is a relation: A FORMULA HAS ONE VALUE. Determinism is proved
constructively, and the quantifier case is where it could have failed — two
admissible values could differ only if one were T and the other F, and then
the T one forces the universal, which forces the other to T as well. The two
specifications are played against each other rather than deciding the
undecidable universal.

The PROPOSITIONAL steps are carried over to the quantified language too
(`ZParamProp.lean`), each read off a cover lemma of §5 rather than invented,
which is why the weak signs appear exactly where the tables put them:
`F:¬φ` yields P and not F, because `¬v = F` holds at T AND at Z, and writing
F there would claim more than the table allows. Branching and non-branching
steps are different theorems — a non-branching step says the extended branch
is satisfied, a branching one says AT LEAST ONE successor is, which is what
makes closure of every branch a proof.

So the soundness argument for the quantified calculus is complete IN ITS
PARTS, and now for the whole language rather than its quantifier fragment:
every rule carries satisfiability forward, closure denies it. THE SEARCH IS NOW
BUILT AND PROVED SOUND (`ZParamEngine.lean`, E48), on the layer E47 found
missing: nodes carry a TAG from a four-element inductive (`t f p n`) instead
of a function, a translation sends tags to signs, formulas have decidable
equality, and `closedB` decides closure — with `closedB_sound` proving that
what it calls closed is closed in the sense above, hence has no model. The
four tags are not four values: ZTL's values are T, F and Z, its verdicts two, and a tag says
which VERDICTS a node admits (`n` = "not T": F, or the still unanswered Z);
P and N do not clash precisely because both admit the mark. The search runs
a fuel-bounded worklist: a closed branch is discharged, otherwise the first
node with a rule that adds something new is expanded and its successors
return to the list; running out of fuel claims nothing, as §6's
undecidability requires. It applies EXACTLY the rules proved sound on the
empty axiom list — the eight propositional steps, γ on T:∀ and F:∃, δ on
T:∃ — and F:∀, the rule that needs `¬∀ → ∃¬`, is deliberately absent. The
end-to-end theorems: `search_sound` (a run that closes every branch shows
no initial branch has a model, under any assignment, for a total
interpretation) and `entails_of_closed` (a closed run on Γ ⊢ φ, premises
tagged t and the conclusion n, proves that every total model making each
premise T makes φ T — constructively: the conclusion's value is PRODUCED by
totality and shown to be T, not obtained by refuting its negation). Three
runs are kernel-evaluated: ∀xP(x) ⊢ P(c) closes, P(c)∧Q(c) ⊢ Q(c) closes,
and ¬∀xP(x) ⊢ ∃x¬P(x) — the bridge that needs ground — returns `stuck`, not `closed`.
The fresh parameter is a theorem, not a side condition: it is a SUM of the
indices on the branch, and `freshFor_fresh` proves it occurs nowhere. E51,
the same day, gave the atoms any number of places (`atom : Nat → List Trm`,
with `trmVals_fresh` / `trmVals_inst` carrying the two load-bearing lemmas
over argument lists) and the two rules the first search lacked: in the
greedy register EVERY COMPOUND ANSWERS T OR F (`compound_two_valued` —
`evalF_classical` for the parameter language), so N on a compound is F and
P is T, and only atoms keep a weak sign; before that a compound conclusion
had no rule and `P(c) ⊢ P(c) ∨ Q(c)` was `stuck`. Three more runs close by
the kernel — `P(c) ⊢ P(c) ∨ Q(c)`, `∀x∀y R(x,y) ⊢ R(a,b)`, `∃x R(x,x) ⊢
∃x∃y R(x,y)` — and the VALID swap `∃x∀y R(x,y) ⊢ ∀y∃x R(x,y)` returns
`stuck` for the honest reason: its conclusion N:∀ promotes to F:∀, the one
rule this search does not have, because it is the classical one — the split
of `ZParamSound`, now visible in a whole run. Two repairs came from the
kernel runs and not from reading: γ's candidates are the parameters in play
(a bound growing with the branch made γ spawn instances forever), and δ
fires once (it re-fired with a fresh parameter every round). E54
(2026-09-06) turned to completeness and found, before proving anything,
that the search as shipped could not REPORT an open branch: probed on
invalid sequents — which none of the runs above did — `P∨Q ⊢ P` returned
`noFuel` at fuel 10, 40 and 200 (a branching rule fired whenever ONE
successor was absent, so on the open successor it re-fired forever),
and the valid `∀x∃y R(x,y), P∧Q ⊢ Q` returned `noFuel` with the
generator first among the premises and `closed` with it last (new nodes
went to the head and `pick` scanned from the head; `sat_rotate` of E47
was proved for exactly this and never wired). Neither touched
soundness, which speaks only of `closed`; both made the Hintikka half
unreachable. Both are fixed and kernel-checked (`run_or_elim_open`,
`run_generator_first`). δ₂ then entered BEHIND A FLAG: `search false`
is the engine above, `search true` adds `F:∀xφ → N:φ(c*)`; its
soundness enters the corpus as the hypothesis `Delta2Step`, discharged
classically OUTSIDE it (`inventory/probes/delta2_step_classical.lean`,
measured by `ПАРАМЕТР-ЯРУС.py`) — the corpus keeps its invariant, the
swap closes (`run_swap_with_delta2`), and that bridge stays
`stuck` even with δ₂, since N against P is not a clash. What remains of
the port is the INFINITE half of completeness, stated in §6 with its
parts named; the finite half is `ZParamHintikka.lean`;
a fragment-embedding theorem for each of the six traditions of §1 — FIVE are now
embedded (NaN, NULL, taint, Dempster–Shafer, abstract interpretation) and the sixth,
provenance, ended in a proved obstruction instead (below); the entry stays as the record of what it
asked for and what was delivered against it. The first
twin — IEEE 754's NaN, the first tradition of §1 — is embedded in `ZNaN.lean`
(E49, empty axiom list): the fragment as the standard states it (data, the
four mutually exclusive relations of §5.11, the predicates of Table 5.1, the
§6.2.3 propagation rule); their Boolean layer proved classical (`!=` is the
complement of `==` on every relation, the unordered one included); infection
proved to be the mark flowing (`emb` is a homomorphism for `+` and `−` into the mark-carrying integers);
every ordered predicate proved to be `SignT` of a ZTL atom (`<=` and `>=` of
the GREEDY disjunction — `zor Z Z = F`, and IEEE's `<=` is false on a NaN too);
the unordered predicate proved to be `SignT (isZ …)` — quarantine detectable
from inside, §3.4, under IEEE's name; and `!=` proved to be `SignN` of the
equality atom and NOT the T-sign of the greedily negated one: off the mark
the two coincide, on the mark IEEE affirms `x != y` while ZTL's `¬(x = y)` is
`¬Z = F`. So the NaN signature "not equal to itself" is shared on `x == x` and
splits on its complement — one refusal and an affirmation against two
refusals (§18). The arithmetic boundary sits in the same file: `0 × NaN = NaN`
against the earned `0 · mark = 0` of §15, two `rfl`s on the definitions (the forcedness
behind ours is `ZFlow.zero_forced`). Not modelled: rounding,
signed zero, infinities, the signaling NaN — one algebraic core, not the
standard. Every `Int` order lemma measured carries propext, so both sides read
the order off one three-way comparison and no such lemma is used. The second
twin — SQL's NULL — is embedded in `ZNull.lean` (E50, empty axiom list): the
truth values TRUE/FALSE/UNKNOWN with the standard's three tables, the
comparison predicates, WHERE, CHECK and the `<boolean test>`. Proved: the comparison with NULL is the SAME mark atom IEEE's `==`
landed on — two traditions, one ZTL atom; the boundaries are the four
signs — WHERE keeps iff `SignT`, CHECK passes iff `SignP` ("satisfied iff
not False": UNKNOWN passes), IS TRUE / IS FALSE / IS NOT TRUE / IS NOT FALSE
are `SignT / SignF / SignN / SignP`, IS UNKNOWN is the mark test `isZ`. So
SQL runs TWO boundaries with opposite defaults — `x < NULL` and `x >= NULL`
are both dropped by WHERE (§4's "false in both polarities") and both PASS a
CHECK — while ZTL's collapse is WHERE's alone: the mark falls to F, never to
T (`collapse_is_where`). (Earlier versions also proved that at the WHERE boundary SQL and ZTL's greedy verdict agree on every
negation-normal search condition and part exactly on `¬¬Z` — `where_agrees_nnf`, stated through SQL's Kleene
expression layer as a ZTL register; removed with that register, 2026-11-22.) And SQL's two equalities: `NULL = NULL` is
UNKNOWN while `NULL IS NOT DISTINCT FROM NULL` is TRUE (the rule DISTINCT
and GROUP BY run on) — ZTL has one equality and it withholds (§12's
"inconsistency not inherited", as `two_equalities`). Not modelled: tables,
joins, aggregates — the truth-value layer and its boundaries, not the
language. The second embedded core. The third
twin — taint tracking / information flow — is embedded in `ZFlow.lean` (E52,
empty axiom list), with Denning's lattice (1976) in its two-point fragment
as the COMMON TARGET: its join proved a lattice join; Perl's taint
propagation (perlsec) proved to be that join, and so are ZTL's pointwise
functions on pedigreed elements (E7's `taint`) and `+ −` on marked
integers; Denning's flow check into a low object is Perl's sink and is
`SignT` of ZTL's "verified" atom. Where the three part is DECLASSIFICATION,
and each position is a theorem: Denning's rule never lowers a class
(`join_absorbs_H`); Perl lowers it BY CONVENTION — `regexCapture` clears the
bit while its payload is the tainted input's, a flow the lattice forbids
(`perl_launders`); ZTL lowers it BY PROOF or not at all — no chain of
pointwise functions clears a mark (`ztl_no_laundering`, E40 restated in the
lattice), and the one clean value `×` returns from a marked operand, `0 ·
mark = 0`, is the value forced for every reading (`zero_forced`), where
Denning's syntactic join still says H (`denning_overtaints_forced`):
dependence in the syntax against independence in the value. Not modelled:
multi-level lattices, implicit flows through control, TaintDroid's sources
and sinks. The third embedded core. With Dempster–Shafer and abstract
interpretation (§15) the embeddings number five, and with provenance's obstruction
the §1 claim rests on six theorems — five embeddings and one obstruction — rather
than six worked cases. The
Dempster–Shafer twin is embedded too: `ZDempster.lean` formalises Dempster–Shafer
as they define it (focal elements, Bel, Pl) and proves our verdict to be
their {0,1}-threshold in all three cells, for every finite frame and every
proper mass assignment — see §16, including the properness condition the
first draft got wrong. `ZProv.lean` (empty axiom list) formalises the ALGEBRA of
semiring provenance — the free commutative semiring on sources, `+`
for an alternative derivation, `·` for a joint requirement — and asks where it sits in ZTL. The sharp result is negative and belongs to us: the GREEDY
operations carry no semiring structure at all — no constant whatever is neutral for `zor`, none for `zand`, the
obstruction being the mark (`zor F Z = F`, `zand T Z = F`; `greedy_no_additive_unit`,
`greedy_no_multiplicative_unit`, `greedy_obstruction`): an algebra of trust in derivations cannot be the
verdict register on all three values (on mark-free trust, {T, F}, the operations are the Boolean semiring, as
classically). (Earlier versions also mapped the
semiring homomorphically into the Kleene "lazy" register and proved the semiring laws there; that half was removed
with the register, 2026-11-22.) What is NOT formalised is their database
semantics: K-relations and the annotated relational operators. So one
tradition's algebraic core is located outside the verdict register, not embedded, and not the tradition;
a practical zero-trust validation library (verdicts with warranties +
evidence combination + provenance); temporal operators over the
verification tree (□/◇/until against the grade semantics of §21) once
a concrete user forces them, and the grade automaton at scale; the interactive studio — natural
language negotiated into ZFL and judged by the measured engines —
already exists, in the companion repository `inventor1975/ztlstudio` (moved out of this one in
v2.0.0); a possible essay,
"Reinventing Bochvar through NaN", remains on the horizon.

## References

1. Bochvar, D. A. On a three-valued logical calculus and its
   application to the analysis of the paradoxes of the classical
   extended functional calculus. *Matematicheskii Sbornik* 4(46):2
   (1938), 287–308. English translation: *History and Philosophy of
   Logic* 2 (1981), 87–112.
2. Kleene, S. C. *Introduction to Metamathematics*. North-Holland,
   Amsterdam, 1952.
3. Jaśkowski, S. Rachunek zdań dla systemów dedukcyjnych sprzecznych.
   *Studia Societatis Scientiarum Torunensis*, Sect. A, I:5 (1948).
4. van Fraassen, B. C. Singular terms, truth-value gaps, and free
   logic. *Journal of Philosophy* 63:17 (1966), 481–495.
5. Kripke, S. Outline of a theory of truth. *Journal of Philosophy*
   72:19 (1975), 690–716.
6. Priest, G. The logic of paradox. *Journal of Philosophical Logic*
   8:1 (1979), 219–241.
7. Gupta, A., Belnap, N. *The Revision Theory of Truth*. MIT Press,
   Cambridge MA, 1993.
8. Rosser, J. B., Turquette, A. R. *Many-Valued Logics*.
   North-Holland, Amsterdam, 1952.
9. Sette, A. M. On the propositional calculus P1. *Mathematica
   Japonicae* 18 (1973), 173–180.
10. Sette, A. M., Carnielli, W. A. Maximal weakly-intuitionistic
    logics. *Studia Logica* 55:1 (1995), 181–203.
11. Karpenko, A., Tomova, N. Bochvar's three-valued logic and literal
    paralogics: their lattice and functional equivalence. *Logic and
    Logical Philosophy* 26:2 (2017), 207–235.
12. Devyatkin, L. Yu. Non-classical modifications of many-valued
    matrices of classical logic. Part I. *Logical Investigations* 22:2
    (2016), 27–58 (in Russian).
13. Libkin, L. SQL's three-valued logic and certain answers. *ACM
    Transactions on Database Systems* 41:1 (2016), Article 1.
14. Libkin, L., Peterfreund, L. SQL nulls and two-valued logic. *Proc.
    PODS 2023*, 11–20. doi:10.1145/3584372.3588661.
15. Codd, E. F. *The Relational Model for Database Management: Version
    2*. Addison-Wesley, Reading MA, 1990.
16. IEEE Standard for Floating-Point Arithmetic (IEEE 754-2019). IEEE,
    2019.
17. Denning, D. E. A lattice model of secure information flow.
    *Communications of the ACM* 19:5 (1976), 236–243.
18. Cousot, P., Cousot, R. Abstract interpretation: a unified lattice
    model for static analysis of programs. *Proc. POPL 1977*, 238–252.
19. Dempster, A. P. Upper and lower probabilities induced by a
    multivalued mapping. *Annals of Mathematical Statistics* 38
    (1967), 325–339.
20. Shafer, G. *A Mathematical Theory of Evidence*. Princeton
    University Press, 1976.
21. Zadeh, L. A. Review of Shafer's *A Mathematical Theory of
    Evidence*. *AI Magazine* 5:3 (1984), 81–83.
22. Smets, P., Kennes, R. The transferable belief model. *Artificial
    Intelligence* 66 (1994), 191–234.
23. Walley, P. *Statistical Reasoning with Imprecise Probabilities*.
    Chapman and Hall, London, 1991.
24. Green, T. J., Karvounarakis, G., Tannen, V. Provenance semirings.
    *Proc. PODS 2007*, 31–40.
25. Hintikka, J. *Knowledge and Belief: An Introduction to the Logic
    of the Two Notions*. Cornell University Press, Ithaca, 1962.
26. Ellsberg, D. Risk, ambiguity, and the Savage axioms. *Quarterly
    Journal of Economics* 75:4 (1961), 643–669.
27. Hähnle, R. Tableaux for many-valued logics. In: *Handbook of
    Tableau Methods*, ed. M. D'Agostino et al. Kluwer, Dordrecht,
    1999, 529–580.
28. Yablo, S. Paradox without self-reference. *Analysis* 53:4 (1993),
    251–252.
29. Tarski, A. The concept of truth in formalized languages (1933).
    In: *Logic, Semantics, Metamathematics*. Clarendon Press, Oxford,
    1956.
30. Varzi, A. C. Supervaluationism and its logics. *Mind* 116:463
    (2007), 633–676.
31. Blok, W. J., Pigozzi, D. *Algebraizable Logics*. Memoirs of the
    American Mathematical Society 77:396. AMS, Providence, 1989.
32. Bonzio, S., Pra Baldi, M. On the structure of Bochvar algebras.
    *The Review of Symbolic Logic* (2024), doi:10.1017/S175502032400008X.
33. Martin, N. M. The Sheffer functions of 3-valued logic. *The
    Journal of Symbolic Logic* 19:1 (1954), 45–51.
34. Rosenberg, I. G. Über die funktionale Vollständigkeit in den
    mehrwertigen Logiken. *Rozpravy Československé Akad. Věd* 80
    (1970), 3–93 (the classification of maximal clones).
35. Finn, V. K. A criterion of functional completeness for B³.
    *Studia Logica* 33:2 (1974), 121–125 (abstract: *Bulletin of the
    Section of Logic* 2:1 (1973), 3–6). Remark 1 gives the seven
    pre-complete classes of the external class B³ₑₓ.
36. Łukasiewicz, J. *O logice trójwartościowej* (On three-valued
    logic). *Ruch Filozoficzny* 5 (1920), 170–171. English in: *Jan
    Łukasiewicz: Selected Works* (ed. L. Borkowski), North-Holland,
    1970. The first three-valued logic; its middle value "possible /
    not yet determined" is the meaning-ancestor of the mark Z, as
    Bochvar's external tables are of the {¬,∧,∨} fragment.
37. Suszko, R. The Fregean axiom and Polish mathematical logic in the
    1920s. *Studia Logica* 36 (1977), 377–380. Suszko's Thesis: every
    structural (Tarskian) logic is logically two-valued; the many values
    of a matrix are algebraic, the logical values only two (designated /
    undesignated). ZTL takes this as architecture — the mark is barred
    from the value of assertions by construction (greediness) — rather
    than recovering bivalence by the Suszko reduction after the fact.
38. Tomova, N. E. A lattice of implicative extensions of regular
    Kleene's logics. *Reports on Mathematical Logic* 47 (2012), 173–182;
    and *Estestvennye trekhznachnye logiki* [Natural three-valued
    logics], Moscow: IFRAN, 2012. The definition of a **natural
    implication** by four criteria (C-extension, Łukasiewicz–Tarski
    normality, the order condition p ≤ q ⇒ p→q designated, freedom
    elsewhere); see also Tomova, N. E. Natural implication and modus
    ponens principle. *Logical Investigations* 21 (2015), 138–143, where
    the normality criterion is weakened to the tautologousness-preserving
    form of modus ponens (a distinction due to Rescher, *Many-Valued
    Logic*, 1969, p. 70). ZTL meets criteria (1) and (2) and violates
    (3) in the single cell (Z, Z) — §4.

39. Łukasiewicz, J., Tarski, A. Investigations into the sentential
    calculus. In: J. Łukasiewicz, *Selected Works*, ed. L. Borkowski,
    Amsterdam & Warszawa: North-Holland & PWN, 1970, pp. 131–152. The
    normality of a logical matrix (p. 134): modus ponens preserves the
    designated value — criterion (2) of the natural-implication class.

40. de Kleer, J. An assumption-based TMS. *Artificial Intelligence*
    28:2 (1986), 127–162.
41. Lehmann, S. Strict Fregean free logic. *Journal of Philosophical
    Logic* 23:3 (1994), 307–336 — the neutral school of free logic (§25).
42. Quine, W. V. O. *Ontological Relativity and Other Essays*. Columbia
    University Press, 1969 — "no entity without identity" (§25).
43. Hilbert, D., Bernays, P. *Grundlagen der Mathematik*, vol. II.
    Springer, 1939 — the ε-operator (§25).
44. Płonka, J. On a method of construction of abstract algebras.
    *Fundamenta Mathematicae* 61 (1967), 183–189 — Płonka sums (§3.7).
45. Senellart, P., Jachiet, L., Maniu, S., Ramusat, Y. ProvSQL:
    provenance and probability management in PostgreSQL. *PVLDB* 11:12
    (2018), 2034–2037 (§20).
46. Enck, W., Gilbert, P., Chun, B.-G., Cox, L. P., Jung, J.,
    McDaniel, P., Sheth, A. N. TaintDroid: an information-flow tracking
    system for realtime privacy monitoring on smartphones. *Proc. OSDI
    2010*, 393–407 (§§1, 14).
47. *perlsec — Perl security* (the taint mode), Perl 5 documentation,
    perldoc.perl.org/perlsec (§§1, 14).
48. Bruns, G., Godefroid, P. Model checking partial state spaces with 3-valued temporal logics. *CAV'99*, LNCS 1633
   (1999), 274–287.
49. Bruns, G., Godefroid, P. Generalized model checking: reasoning about partial state spaces. *CONCUR 2000*, LNCS 1877
   (2000), 168–182.
50. Reps, T., Loginov, A., Sagiv, M. Semantic minimization of 3-valued propositional formulae. *LICS 2002*, 40–51.
51. Godefroid, P., Huth, M. Model checking vs. generalized model checking: semantic minimizations for temporal logics.
   *LICS 2005*, 158–167.
52. Goddard, L., Routley, R. *The Logic of Significance and Context*, vol. 1. Scottish Academic Press, Edinburgh,
   1973 (§4).
53. McGee, V., McLaughlin, B. Distinctions without a difference. *The Southern Journal of Philosophy* 33, suppl.
   (1995), 203–251 (§4).
54. Crampton, J., Morisset, C. PTaCL: a language for attribute-based access control in open systems. *Proc. POST
   2012*, LNCS 7215 (2012), 390–409 (§10).

## Acknowledgements and AI disclosure

The author is Vitaly Reznik. The work was done with substantial help from AI, Anthropic's
Claude; this version with Claude Opus 5.6. In dialogue with the author the system generated
the text, the test-bench code, and the Lean proofs; the author directs the work and answers for it. Across versions the
dialogue ran on seven Claude models (Opus 4.8, Fable 5, Opus 5, Fable 5.1, Opus 5.5,
Fable 5.2, Opus 5.6), and the attribution is kept honest,
read from the commit trailers: Claude Opus 4.8 — the original corpus
(v1.0), the 2026-07-14/15 additions (the three-laws capstone §3.1, the
Finn attribution and reconciliation in §3.8, the paradox-engine synthesis
opening §11, the Łukasiewicz pedigree and the genetic order in §4), the
kernel-checked theorems of §§13, 14 and 17 in `ZExped.lean`, and the v1.3
assembly and PDF build, applying a fresh-eyes review by Claude Fable 5;
Claude Fable 5 — the v1.1 same-day correction and the v1.2 assembly (the
census of sixteen and its Lean clone equalities, the fence-depth theorem,
the warranty ladder at scale, the naming of the lift, the temporal layer
§§21–23 with `ZTime.lean` and `EpochBoundary.lean`, the expiry and
derivation stands, and the v1.2 PDF build), the kernel-checked facts of
§§11 and 12 (`Facts.lean`, `ZSets.lean`), `ZNum.lean`, and the
warrant-grade case studies of the corpus (`Plato_Equality.lean`,
`Plato_Conservativity.lean`, `Hume_Guillotine.lean`); Claude Opus 5 — the
first wave of v1.4, from the fence-depth theorem for every m to the
foundation of the parameter-tableau port: `ZFenceDepth.lean`; the
embeddings `ZProv.lean`, `ZDempster.lean`, `ZYablo.lean` and
`ZAbsInt.lean`; `ZTaint.lean`, `ZCombine.lean`, `ZIgnorance.lean` and
`ZNoAxiom.lean`; `ZParamSound.lean`, `ZParamSyntax.lean`,
`ZParamTableau.lean`, `ZParamClosure.lean` and `ZParamProp.lean`; the
receipt results of §19 with `Receipt.lean`, `Linear.lean` and
`LabelExact.lean`; `NoGift.lean`, `ContextClosure.lean`,
`ClassicalAgreement.lean`, `ZIndisc.lean`, `ZFreeUI.lean`,
`ZEqGeneric.lean`, `ZFreeUIGeneric.lean` and `ZNumCoherent.lean`; the
reliance bridge (`RelianceBridge.lean`, `Layering.lean`); the position
against Tomova's criterion in §4; the accompanying benches; and the
2026-09-18 measurements of the relation to classical logic — the 588 = 588
identity of validity sets, the refutation census of the twenty-six laws,
the engineering default identified as external Bochvar, the taint-sink
exhibit and the naming of dominance — with the `*_needs_ground` rename;
Claude
Fable 5.1 — the search and the last three embeddings (`ZParamEngine.lean`,
`ZNaN.lean`, `ZNull.lean`, `ZFlow.lean`), the finite half of completeness
(`ZParamHintikka.lean`), cut elimination (`ZCutElim.lean`), the three
hardness results (`ZHeredTaut.lean`, `ZWidthHard.lean`,
`ZReceiptHard.lean`), `LabelExactDefinite.lean`, `ZReconverge.lean`,
`ZNumPrice.lean`, the claim-grade correction of the complexity
statements, the v1.4 assembly, and the v2.0.0 frame — the relation to
classical logic carried into the header, abstract, §1, §3.1, §7 and §10
with `core_logic_checks.py` (now `publications/ztl/core_logic_checks.py`) wired into the regression, the
mark-sensitivity census placed beside its definition, and the v2.0.0
assembly; Claude Opus 5, after publication, also the v2.0.0 deposit draft
(publication itself the author's step) and its verification against the
Zenodo API, the loss-framing pass over twenty-one
sites, the square root as a proved rational enclosure, and the judge's
verdict/warranty guard; Claude Opus 5.5 — draft 2.1.0: the numeric floor of
§15 with `ZNumNames.lean`, `ZParabola.lean` and `ZIntExtremes.lean`, the
integer refinement of numeric comparisons, the resolution of three cloud
red-team reports and of the judge's worst cases, the warranty grade without
the walk (`ZOnly.lean`), the "equal in strength on classical's own domain"
correction, and on 2026-09-28 the thesis correction (three-valued, every
connective two-valued), the order of birth (§3.9, `ZOrigin.lean`) and the
v2.1.0 assembly, applying a fresh-context review of the draft by a second
Claude Opus 5.5 session; and v2.1.3 — the dirty reading of Z carried into the
abstract, §2 and §10, the occurrence-reading census (`publications/book/checks/dirty_census.py`)
and the v2.1.3 assembly; and v2.1.4–v2.1.6 — the corrections of v2.1.4, the dominance
theorem (`ZDirty.lean`), the split of the earned verdict, `ZComplete.lean`, `ZSpeaks.lean`,
the directional completeness in `ZClone.lean`, and the translation into Bochvar's external
logic (`ZBochvar.lean`, v2.1.6); the word "dirty" and its meaning are the
author's; and v2.1.7 — Claude Fable 5.2 (Anthropic): the Lean module `ZStrength.lean` and the
text of the strength revision (abstract, §1, §7, §8, §10); the reading of a law as a formula with its
marking, `==` against `===`, the decision to say "stronger", and the appeal to the order of
birth are the author's, reached against two months of the AI's reading of the same inclusion
as "weaker"; Claude Opus 5.5 — the removal of the Kleene register in the same draft
(2026-11-22/23): `ZRead.lean`, `ZForced.lean`, the rewrite of `ZGround.lean` for grounding by
classics first, the Kleene-free rewrites of `ZYablo`, `Facts`, `ZDirty`, `ZNull`, `ZProv`,
`LabelExact`, `ZReceiptHard` and `LabelExactDefinite`, and the text of §2, §9, §11 and §19 on
it; and the 2026-11-28 correction pass over a referee's findings; the decisions "only ZTL"
and "classics first" are the author's; and v2.1.8 — Claude Opus 5.6: the renaming of the two
verdicts, on the author's decision, and `ZSolver.lean` with its text in §1 and §10. All design
decisions, fork choices, hypotheses, and the final responsibility for
the content rest with the human author. In accordance with COPE/ICMJE
recommendations, the AI system is not listed as an author. The
reliability of the results does not depend on trusting the AI: the
numerical claims are recomputed by the repository code (`run_all.py` —
full regression), and every Lean claim by the Lean 4 kernel (empty
axiom list, `#print axioms`).

---

## Version history

### Notes on versions 2.1.6–2.1.8

*Version 2.1.8 renames two verdicts of the judge and adds one theorem; no table, verdict or earlier theorem changes. EARNED IF STABLE is now UNEARNED, CLASSICALLY TRUE; REFUTED IF STABLE is now UNEARNED, CLASSICALLY FALSE. The old names begin with EARNED and REFUTED, and in our own use, by the author's AI among others, they were taken for earned and refuted. They never meant that: the claim is true (false) in classical logic, where a dirty atom has one value at all its occurrences; in ZTL it is settled neither way. The refusal now stands first. The added theorem is a second dominance, of the grant instead of the hereditary grade, by a measure other than ZTL's own EARNED: as specified, the judge says yes to exactly the claims whose yes no check can overturn, a check giving each atom one value, and every guess of the unknown values made without looking at the claim says yes somewhere where a check overturns it and the judge does not (`ZSolver.lean`, `judge_dominates`; empty axiom list). In the notes on earlier versions the old names are kept, as are the names of theorems (`lnc_if_stable`, …).*

*Version 2.1.7 states the relation to classical logic as one theorem and, with it, uses a word the earlier versions refused. A law is a formula together with a marking — which atoms are verified — as `x == x` and `x === x` are two laws and not one. Classical logic has the laws of one marking only: every atom verified. On that marking ZTL's laws are exactly the classical laws; under every other marking a law of ZTL implies the classical law and is the stronger statement; such laws exist, and they are not the classical laws over again (`ZStrength.lean`: `law_all_iff_classical`, `law_implies_classical`, `lnc_none`, `layers_differ`, `proper_conservative_extension`, `strictly_more_laws`; empty axiom list). In this sense, and in no other, ZTL is stronger than classical logic: strictly more laws, none lost, and none added about verified data — there classical propositional logic is complete and nothing can be added. These are laws of the matrix; how far a T of the matrix may be relied on while its atoms are dirty is the judge's question, answered by a grade (non-contradiction on a dirty atom: EARNED IF STABLE, §10). Earlier versions said that "stronger" was a word this paper did not use of itself; that sentence is withdrawn. A reader may prefer "a conservative and more expressive extension" for the same theorems; §10 says what that reading still has to account for. No table, verdict or earlier theorem changes.*

*Version 2.1.7 also removes the strong Kleene ("lazy") register from ZTL (curator, 2026-11-22: "only ZTL"). ¬Z = Z contradicts ZTL's own table; the role it played — "not yet computed" — is the solver's phase N, now a separate type that never enters a table. No Kleene table is postulated any longer; the rules of the forced outcome coincide with strong Kleene's cell for cell (n in place of u), and they are theorems about the readings, not assumptions (§2). Grounding in the passport (§9) reads **classics first**: a sentence is grounded when its definition is classically true (false) under every value of every open atom, one value per atom; otherwise it is not grounded and the verdict is ZTL's. The judge's EARNED / REFUTED are the forced T / F — every reading of every occurrence (§2, §19) — computed in one pass by rules proved from the readings (`ZRead`, `ZForced`); its output field `lazy` is now `forced`, with N for "not forced". Judge's dispositions: unchanged on 48,384 cells. Results that change, all corrections: the strong liar, revenge and the Henkin-style sentence are grounded by their form (no longer INTRINSIC); Curry with ⊥ := s∧¬s is a PARADOX (no longer a "conditional" DOWNSTREAM); on one-sentence nets grounding now coincides with the unique classical model (the 1068 "cautious" nets were an artefact). Theorems stated through the Kleene register were removed, not re-proved (§8, §27 list them).*

*Version 2.1.6 changes what the judge reports (§10, §19). EARNED and REFUTED are now exactly strong Kleene's T and F; where strong Kleene is silent, EARNED IF STABLE and REFUTED IF STABLE say that every cleaning of the dirty atoms (every completion by T or F) gives T, resp. F — true (false) once every dirty atom is verified, to either value; ON CREDIT and OPEN are the rest. The judge's grant is classical evaluation over all completions; the label says which grants also hold when each occurrence is read on its own. It is right wherever a classical substitution of the dirty atoms is right (`grant_right_where_substitution_right`); under the criterion that a grant is right iff the dirty reading earns it, every EARNED IF STABLE is a wrong grant (2,440 of the 14,530 dirty cells of the regression pool, against 950 wrong grants of the 2.1.5 verdict), and EARNED alone is never one. 2.1.6 also adds Lean proofs (§8): a characterization of the lifted tables (decisive, sound, maximal — the lift's definition restated), expressive completeness and Craig interpolation in the language with constants, the solo-completeness dichotomy of §3.8 with constants, and each disposition of the judge as a ZTL formula. Version 2.1.5 proved a dominance theorem (§10, `ZDirty.lean`) for the verdict "T under every refinement of the marks"; it stands. 2.1.4 withdrew the older claim that the matrix dominates classical logic; for the matrix alone that withdrawal stands (¬¬p). 2.1.5 also proved that the dirty reading, taken as a semantics, is strong Kleene logic (§2) — a historical note: that theorem (`rd_is_kleene`) was stated through a Kleene evaluator and was removed in 2.1.7 with it; what stands is that the connectives of the forced outcome coincide with strong Kleene's cell for cell, as theorems about the readings (§2). Version 2.1.4 corrected the tables of §2 (the four negated tables are compositions, not lifts) and the form-dependence of the sink. Details, and the notes of every earlier version, are in the Version history at the end.*

### All versions

Earlier versions on Zenodo: v2.1.6: [10.5281/zenodo.23776523](https://doi.org/10.5281/zenodo.23776523);
v2.1.5: [10.5281/zenodo.23740723](https://doi.org/10.5281/zenodo.23740723);
v2.1.4: [10.5281/zenodo.23737470](https://doi.org/10.5281/zenodo.23737470);
v2.1.3: [10.5281/zenodo.23648237](https://doi.org/10.5281/zenodo.23648237);
v2.1.2: [10.5281/zenodo.23019513](https://doi.org/10.5281/zenodo.23019513);
v2.1.1: [10.5281/zenodo.23008041](https://doi.org/10.5281/zenodo.23008041);
v2.1.0: [10.5281/zenodo.23007861](https://doi.org/10.5281/zenodo.23007861);
v2.0.0: [10.5281/zenodo.22842725](https://doi.org/10.5281/zenodo.22842725);
v1.4.1: [10.5281/zenodo.22644261](https://doi.org/10.5281/zenodo.22644261);
v1.4: [10.5281/zenodo.22643843](https://doi.org/10.5281/zenodo.22643843);
v1.3: [10.5281/zenodo.21472971](https://doi.org/10.5281/zenodo.21472971);
v1.2: [10.5281/zenodo.21440066](https://doi.org/10.5281/zenodo.21440066);
v1.1: [10.5281/zenodo.21323552](https://doi.org/10.5281/zenodo.21323552);
v1.0: [10.5281/zenodo.21318982](https://doi.org/10.5281/zenodo.21318982).

v2.1.8 (2026-12-31) renames two dispositions of the judge (EARNED IF STABLE, REFUTED IF STABLE); the
first of the notes above says why. The definitions, the counts of §10 and §19 and every earlier theorem are those
of v2.1.7. Checked on the judge: the 1,188 cells of the stored conformance table (`conformance/ztl_table.py`), old and new, are equal up to the name; the counts of §10 and §19 are recomputed by the regression (`run_all.py`). It also adds `ZSolver.lean` (§1, §10): a dominance of the judge's grant over every guess that does not look at the claim, measured by whether a check can overturn the yes and not by EARNED. Corpus: 6,305 theorems across 317 modules, all on the empty axiom list.

v2.1.7 (2026-12-01; draft begun 2026-11-13) states the relation to classical logic as a
theorem (`ZStrength.lean`, twelve theorems, empty axiom list). A law is a formula with its marking;
on the all-verified marking ZTL's laws are exactly the classical laws; a law under any marking
implies the classical law; laws with no atom verified exist, and that layer is not the classical
one over again. The paper now says that in this sense ZTL is stronger than classical logic and
withdraws the sentence of the earlier versions that "stronger" is a word it does not use of itself.
Nothing is claimed about verified data, where `evalF_agrees` stands; no table, verdict
or earlier theorem changes. Changed text: the abstract, §1, §7, §8, §10. The same draft then removes the strong
Kleene ("lazy") register from the instrument and the corpus (2026-11-22/23, the curator's "only ZTL"): grounding
by classics first, one place in the code (`zread.stable` / `ZGround.evalS`); EARNED / REFUTED as the forced
reading (`ZRead`, `ZForced`, the one-pass count proved, `foC_eq_fo`); the judge's field `lazy` renamed `forced`
(N for not forced); the dispositions unchanged on 48,384 cells; three Docket cases grounded by form, Curry 7-bis a
paradox, the 1068 cautious one-sentence nets gone; Kleene-stated theorems removed (`liar_kleene_home`,
`curry_kleene_home`, `yablo_lazy_home`, `rd_is_kleene`, `strict_*_iff_kleene`, `where_agrees_nnf`, the semiring
embedding of `ZProv`, among others). Changed text: §2, §8, §9, §10, §11, §15–19, §27. Corpus (re-measured 2026-11-30): 6,018 theorems
across 296 modules, all on the empty axiom list; Python and Lean asked the same 611 questions (2026-11-28), zero divergences.
The same release, 2026-11-30: the judge no longer refuses a formula by form for its repeated atoms — past the cap of its
exact pass, our conflict-driven searcher `zcdcl` looks for a completion each way and for a refutation (an LRAT
certificate, checked by the twin of `ZLrat.check`, proved sound); what the search does not settle is UNSEARCHED, its
verdict still given (§19). Checked before deposit, 2026-12-01: `run_all.py` ALL GREEN, 270 stands and Lean; the
per-theorem audit 6,018 theorems across 296 modules on the empty axiom list.
The same draft, 2026-11-28 (Claude Opus 5.5): a correction pass over a referee's findings — the strength theorem's
domain named wherever a passage seemed to contradict it (laws of the matrix against the judge's warranty, §§3.1, 7,
10); non-contradiction on a dirty atom said to be a law of the matrix and EARNED IF STABLE, not forced (§3.1); the
three uses of the letter N stated once (§2); "no Kleene table is defined" corrected to "none is postulated" (the
forced outcome's rules coincide with strong Kleene's, as theorems); the stable reading named a grade, not the
verdict (§9, §10); provenance counted as an obstruction, not an embedding (five embeddings, §§1, 20, 27); the Yablo
truncation theorem stated as uniqueness (§§9, 11); `no_gift`'s full hypothesis (`negFree`); the two avenger
sentences told apart (§§3.4, 9); counts, paths, references and the AI disclosure corrected.
v2.1.6 (2026-10-29) changes what the judge reports. In v2.1.5 its EARNED was "T under every
refinement of the marks", the verdict the dominance theorem of §10 is stated for; ¬(p ∧ ¬p) on
a dirty p was EARNED, though strong Kleene does not give it T (`judge_can_err`, removed in 2.1.7). Now the judge
reports two criteria side by side: EARNED and REFUTED are strong Kleene's T and F; EARNED IF
STABLE and REFUTED IF STABLE are T and F in every completion of the dirty atoms where strong
Kleene is silent; ON CREDIT and OPEN are the rest, by ZTL's verdict. The judge's grant is
classical evaluation over all completions, labelled by which grants also hold read by read. A
first definition of IF STABLE in this release, by the refinements of the marks, was replaced
before publication: it tied the label to ZTL's verdicts on dirty atoms (p → p was OPEN, ¬(p ∧
¬p) EARNED IF STABLE); two reviews of the draft by Claude (Anthropic) in fresh sessions found
it. The dominance theorem of v2.1.5 stands for the verdict it is stated for; for the judge's
grant, `grant_right_where_substitution_right`. Added in Lean, all on the empty axiom list: the
characterization of the tables, the compositional uniqueness and the De Morgan exclusion (both
under strong Kleene's verdict at each connective), strong Kleene's inability to say "p is
established" (these three removed in 2.1.7), Bochvar's external logic in the "not true" convention as the default "dirty :=
false" (`ZDirty.lean`); expressive completeness for any finite list of atoms and Craig
interpolation, with constants (`ZComplete.lean`); the solo-completeness dichotomy, with
constants (`ZClone.lean`); the dispositions, each a ZTL formula (`ZSpeaks.lean`). Measured on the
regression pool: EARNED and REFUTED coincide with strong Kleene's T and F cells (2,450 and 1,274
of 14,530); the dispositions agree with brute force on every cell. The first two readings are the compositional and
thorough semantics of three-valued model checking [48–51]. Added late in this release: the translation into Bochvar's
external logic, both ways (`ZBochvar.lean`). Corpus: 2,809 theorems across 149 modules, all on the empty axiom list.
v2.1.5 (2026-10-28) proves a dominance theorem. v2.1.4 withdrew "ZTL strictly dominates
classical logic as a decision procedure", a claim made of the matrix, which the matrix
does not satisfy (¬¬p); that withdrawal stands. At the curator's question whether a
dominance holds for the system as used, one does: under the criterion that a grant is
right iff the dirty reading earns it, the judge's EARNED verdict — T under every
refinement of the marks — is right wherever any classical substitution of the dirty
atoms is right, and right where each substitution is wrong; it can still be wrong
(¬(p ∧ ¬p)), and then every substitution is wrong too. New module `lean/ZDirty.lean`, empty axiom list:
`rd_is_kleene` (the dirty reading is strong Kleene logic; removed in 2.1.7), `*_is_up_kleene` (each
connective is Kleene followed by the assertion; removed in 2.1.7), `covers_rd`/`never_stricter` (refusals
witnessed; since 2.1.7 in `ZRead.lean`), the lifted negated connectives (`nand_lift` …), and the dominance theorem
(`earned_of_kleene`, `substitution_of_earned`, `strict_any`, `judge_can_err`; all but `substitution_of_earned`
removed in 2.1.7, the dominance re-proved on the readings as `ZSpeaks.earned_of_forced`, `grant_strict`); measured on
the pool against the two uniform substitutions, 0 reverse cases in 14,530. The version notes moved to this history; the abstract
now starts on page 1. Corpus: 2,627 theorems across 144 modules, all on the empty axiom
list.
v2.1.4 (2026-10-28) is a CORRECTION of v2.1.3, in four connected places; nothing else in
the text changes. (1) *The tables of §2.* v2.1.3 printed ten tables, said all ten are generated
by the principle, and said the last four — ¬(a∧b), ¬(a∨b), ¬(a⊕b), ¬(a→b) — "cannot be
read off the first five"; the companion file `ZTL-TABLES.txt` named two of them Sheffer's
stroke and Peirce's arrow. That was wrong, and the curator found it: those four are
COMPOSITIONS — ¬ applied to the verdict of a binary connective — not lifts. The principle
applied to classical NAND, NOR, XNOR and non-implication gives other tables, and those
ARE read off the primitives, on the argument side of De Morgan's laws: lifted NAND =
¬a∨¬b, lifted NOR = ¬a∧¬b, lifted XNOR = ↔, lifted non-implication = a∧¬b (each differs
from the composition in 3, 3, 5 and 3 cells). §2 now prints the lifts of all sixteen binary
and both unary classical functions, and the four compositions under their own name. What
stays true is narrower than v2.1.3 said: negating a VERDICT is not lifting a negated
connective. The results built on the six primitives — greediness, agreement on verified
data, the twenty-six laws (De Morgan fails as a law of formulas), the signature, the order
of birth, the seven Bochvar cells, the clone of §3.8 (whose NAND and NOR were the
true lifts all along) — do not change. The count "eleven cells across the ten tables"
against Bochvar (§10) counted compositions and is removed. (2) *"Dominates".* v2.0.0–v2.1.3
said that as a decision procedure ZTL strictly dominates classical logic: problems ZTL
answers correctly and no classical default does, "and none the other way round". The
second half is false by the criterion the first half uses: on ¬¬p with p dirty ZTL grants
T and the default "dirty := false" refuses, and cleaning p := F overturns ZTL's grant —
the over-grant v2.1.3 itself measured. The claim is withdrawn (§1, §4, §10). What holds:
on verified data ZTL is classical logic; every refusal ZTL makes is witnessed by a reading
of the dirty occurrences (measured exhaustively in §2, zero exceptions); grants are protected
against every cleaning where no dirty atom stands under a negation (`NoGift.no_gift`, a
sufficient condition); and no uniform classical
default reproduces ZTL in either direction. (3) *"No conservative default exists"*
(§1, §4, §10) was wrong: a conjunction is refused when either conjunct is, so a per-atom
worst-case choice refuses the sink rule; on it only uniform defaults fail. (4) *The sink is
form-dependent.* The matrix refuses ¬tainted ∨ sanitized, the form the tool writes, and
grants the classically equivalent ¬(tainted ∧ ¬sanitized) with both atoms dirty: a
negation over a compound turns a refusal into a grant. The judge's warranty grade
withholds the pass there (ON CREDIT, not EARNED); the matrix alone does not. Items (3)
and (4) were found by a reviewer fork reading the companion journal paper; (1) by the
curator.
v2.1.3 (2026-10-25) names what Z is. Earlier versions called Z the mark of an
*unverified* atom, and the word suggested the wrong reading: that the atom has one value
we merely do not know yet — the stable reading on which supervaluation rests and which
ZTL rejects (§10). Z is a **dirty** parameter: not ours — another system owns it, and
its owner may change it between two reads — so each occurrence is read on its own, and
verification is what cleans it, replacing the dirty parameter by a checked value. That
is the reason, absent until now, for the construction everything rests on: the lift
substitutes every occurrence of Z independently (§2). No table, theorem or earlier
number changes. One measurement is added (§2, `book/checks/dirty_census.py`): against
the dirty reading itself — a formula is earned iff it is true under every reading of
its occurrences — the greedy judge refuses nothing it would earn: zero such refusals in
248,121 marked cells (exhaustive, depth ≤ 2, three atoms) and in 14,555 random formulas
of depth ≤ 6 (740 longer ones skipped, not hidden); and every one of the 14,844 cells
in which it refuses what the global reading grants is a cell that only the stable
reading grants. What the dirty reading does not explain is named beside it: the
over-grants — 44,847 verdicts T in that pool that a cleaning can overturn, ¬¬Z = T the
shortest (the dirty reading would read it F) — stay the price of the greedy collapse. The
judge's API reports the field `dirty`, keeping `unverified` as a deprecated alias. The
version notes in this history keep the word "unverified": they record what earlier versions said.
v2.1.2 (same day) corrects how the relation to classical logic is worded, after a
hostile review: "equal to classical logic in strength" holds ON VERIFIED DATA and is now
always said with that domain; over its own valuations ZTL has fewer validities
(`ztl_taut_is_classical`, `not_conversely`) — the price of admitting unverified input,
named in §3.2, not the "different denominator" v2.1.0 called it; "conservative extension"
was the wrong term and is replaced (§10); ZTL is strictly more expressive than any
uniform classical default (binary clone 2 + 512 against 2 + 16, measured) — external
Bochvar is not such a default: its clone equals ZTL's, and "the default is Bochvar" holds
on the binary connectives only (§4); §10's "588 … the same set" is 584 as a set. No
theorem changed; two measurements were added (the binary clones of the uniform defaults
and of external Bochvar), and §3.8 now says what the lift makes of the degenerate kernels:
the projection becomes the truth detector J_T, ¬p becomes ZTL's own negation J_F.
v2.1.1 (same day) changed only the header: the v2.1.0 PDF went out with the working
draft's header ("draft", "not published", "Version DOI: minted on upload"); no line of
the text below changed.
v2.1.0 corrects how many values ZTL has, and proves where its values come from.
Earlier versions, 2.0.0 included, called ZTL "a two-valued logic with a mark, not a
three-valued logic". That name was wrong in one respect: it denied the atom its value. An
atom is an assertion, and an unverified atom has the value Z (`ztl.ev('p', {'p': 'Z'}) = Z`; `eqI m1 m2 = Z` in `ZIndisc.lean` is
the same fact one order up). ZTL is a *three-valued logic whose every connective is
two-valued*: three values on the atoms, two on everything built from them. Nothing
previously measured or proved changes — the greediness theorem is exactly the statement that the
third value never climbs above the atoms (§§2, 4, 10). And the one asymmetric cell,
¬Z = F, is shown to give the values an *order of birth*, proved over the whole language
(§3.9, `ZOrigin.lean`, empty axiom list): under pure doubt F is born first and T only
through an F — the Z, F, T part of the genetic order N, Z, F, T that §4 names (N, the
solver's phase, lies outside the tables); classical logic, whose negation is an involution,
has no such order.
v2.0.0 states the relation to classical logic and measures both of its
halves (§3.1, §4, §10). *On verified data ZTL is classical logic:* every
formula takes the same value under every mark-free valuation
(`evalF_agrees`, empty axiom list), and on the regression pool of 2926
entries (2906 distinct formulas) over two atoms the two logics validate the same 584 formulas,
element for element — not one classical law is given up. *On unverified
data ZTL decides:* of twenty-six classical laws, twelve hold on a marked
atom and fourteen are refuted with an exhibited witness, none left
undecided — where classical logic decides none, because it cannot take
the input; in Lean the fourteen are the theorems `*_needs_ground`
(renamed from `*_fails` in v2.0.0, twenty-six names in all). The
engineering default "unverified := false" is identified as Bochvar's
external logic of 1938 — zero divergences of forty-five binary cells —
from which ZTL parts in seven cells and from the default itself in eight,
each a verdict derived from no information. The mark is shown expressible
inside the language and its reach measured: 1840 of 2924 compounds of the
pool are mark-sensitive (`marksens.py`, with the definition beside the
number). And the taint-sink exhibit shows both classical defaults granting
a pass to an unverified sink, with no conservative default available —
whence, *as a decision procedure, ZTL strictly dominates classical logic,
while remaining exactly its equal as a system of proofs on classical
logic's own domain* (`ztl_taut_is_classical`). Every number of this frame
is regenerated by `paper/core_logic_checks.py`, now a stand of the
regression. v2.0.0 is also the structural release: the repository is the
logic alone — the seven-language taint analyzer moved to
`inventor1975/introspect`, the natural-language studio to
`inventor1975/ztlstudio`, each vendoring a copy of this core.
v1.4.1 (2026-09-07) corrected §2: all ten ZTL tables are shown — the
five primitives, ↔ and the four negated compounds — with the measured
failure of every classical route to the second five; the v1.4 PDF showed
six. v1.4 adds: *no numbered section rests on measurement alone* — every one of the
eighteen sections that carried the MEASURED tag now names kernel-checked
theorems behind its load-bearing claims, the corpus growing threefold to
sixty-six modules and 1112 theorems, all on the empty axiom list (§8);
*the six traditions of §1 as six embedding theorems* — IEEE 754 NaN, SQL
NULL, taint tracking, abstract interpretation, Dempster–Shafer and
provenance semirings, each formalised as its own tradition states it,
ZTL's verdict placed inside it and the unformalised remainder named
(`ZNaN.lean`, `ZNull.lean`, `ZFlow.lean`, `ZAbsInt.lean`, `ZDempster.lean`,
`ZProv.lean`; §§1, 15, 16, 20, 27); *three hardness results on the
warranties of §19* — the hereditary grade is a tautology check
(coNP-hard, `ZHeredTaut.lean`), the exact width of an inquiry is NP-hard
(`ZWidthHard.lean`), the exact receipt is NP-hard (`ZReceiptHard.lean`),
so the three grades the judge does not compute are the three it cannot
compute cheaply unless P = NP — every complexity claim held at hardness, membership
argued and not claimed — with the receipt's exactness on linear claims
proved under a definite reading (`LabelExactDefinite.lean`); *a syntactic
cut-elimination procedure with its bound as a function* (§5,
`ZCutElim.lean`); *the Lean port of the parameter tableaux of §6* — the
axiom tier of the four quantifier rules measured — three sound on the
empty axiom list, the fourth only classically and kept outside the
corpus — a fuel-bounded search built and proved sound, and the finite half
of completeness a theorem, the infinite half stated with its parts and
left argued (`ZParamEngine.lean`, `ZParamHintikka.lean`; §§6, 27); the
census of the numeric floor — which laws hold on marked intervals: for
numbers commutativity and the unit, for samples neither — (§15,
`ZNumPrice.lean`, `ZNumNames.lean`); the global
reading with theorems of its own (§10, `ContextClosure.lean`); the
identity and free-instantiation results of §25 for an arbitrary domain
(`ZEqGeneric.lean`, `ZFreeUIGeneric.lean`); and the precise position
against Tomova's natural-implication criterion (§4).

Carried over from the published v1.3 — version DOI
[10.5281/zenodo.21472971](https://doi.org/10.5281/zenodo.21472971).
Concept DOI:
[10.5281/zenodo.21318981](https://doi.org/10.5281/zenodo.21318981)
(v1.2: [10.5281/zenodo.21440066](https://doi.org/10.5281/zenodo.21440066);
v1.1: [10.5281/zenodo.21323552](https://doi.org/10.5281/zenodo.21323552);
v1.0: [10.5281/zenodo.21318982](https://doi.org/10.5281/zenodo.21318982)).
v1.3 adds: the Suszko positioning (§4) — Z as a mark rather than a third
truth value is Suszko's Thesis taken as architecture rather than
recovered by reduction, with the discriminator measured (that reading
withdrawn in 2.1.0: Z is the value of atoms, §4); the signature
result (§4) — the single rule ¬¬p ⊨ p separates ZTL from each of its four
involutive-negation neighbours (K3, LP, weak Kleene, Ł₃) and, by one
lemma, from any three-valued matrix with involutive negation, its cause
proved in `lean/Signature.lean` on the empty axiom list; *first-order
identity* (§24, `ZEq.lean`) — a `=` predicate whose reflexivity is an
earned verdict, falling to Z on an unverified reference, while Leibniz's
law licenses substitution only through an earned equality; and *free
logic with definite descriptions* (§25, `ZDesc.lean`) — a non-denoting
term takes the mark (existence = earned self-identity), and the greedy
collapse (excluded middle on it is F, not a gap and not super-true)
sets ZTL apart from the neutral free-logic school. v1.2 added: the central construction named — the zero-trust lift (§2);
§3.8, an explicit Lean-verified census of the sixteen lifted binary
connectives — re-deriving Finn's external-Bochvar completeness landscape
(Finn 1974): solo-completeness tracks non-commutative directionality (Sheffer's
stroke and Peirce's arrow are not complete alone; both implications and
both abjunctions are), and the basis ↛ reads as the credit detector; the
fence-depth theorem in §19 (exactly m−1; no constant-depth fence);
the at-scale stress-test of the warranty ladder; the recalculated
Bochvar ledger (§4); and the three-laws-of-thought reading — a denial is
free, an affirmation is on credit (§3.1); and the paradox engine (§11) — the
expeditions unified as one construction paradox(f)=ground(S=f(S)) with three
measured layers; and — the headline of this version — a TEMPORAL LAYER
(§§21–23) in which the only clock is the arrival of ground: the warranty
ladder read as temporal quantifiers (now / at every ending / always on
every path), the absorption and arrow theorems machine-checked
(`ZTime.lean`), an expiry event that opens epochs, and the EPOCH BOUNDARY
THEOREM (`EpochBoundary.lean`) — a verdict invariant across unrestricted
epoch crossing reads none of its grounds, so non-trivial guarantees
require the boundary between learning and world change; plus the
derivation theorem (§23) — the rules that hold on marked data transport
truth but cannot mint it.
