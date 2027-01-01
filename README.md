# ZTL — Zero-Trust Logic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21318981.svg)](https://doi.org/10.5281/zenodo.21318981)

**Start here: [ENTRY.md](ENTRY.md)** — ZTL, VR and QZ on one page: what each is, the headline results with the Lean theorem each rests on, what is not claimed, how to check it yourself (machine-readable copy: [entry.json](entry.json)).

**Try it without installing anything: [studio.ztljudge.com](https://studio.ztljudge.com)** — the judge, running, on your own sentence.

📐 **Blueprint (browsable, with dependency graph): https://inventor1975.github.io/ZTL/** — each statement of the core tied to its Lean theorem. The readable account: **[ztljudge.com](https://ztljudge.com)**.

A logic built on one principle: **truth is never granted on credit**.
A three-valued logic whose every connective is two-valued: the verdict of every compound is T or F,
and the third value Z (zero-trust, "truth not earned"), the mark of a dirty input (not ours: its owner may change it between two reads, so each occurrence is read on its own; verification cleans it), lives only on atoms: it never produces
T unless T is forced under every classical reading of the dirty atom.
Default deny, ported from security into truth tables; the three-symbol
tables are the working calculator of this policy (ontological passport —
preprint, §10).

Highlights: machine-checked core in Lean 4 with **zero axioms** (no
propext, no Quot.sound, no choice), including a certified tableau engine
(soundness + completeness) and a native-rules engine proven equivalent;
an algebraic passport — expressive completeness of the external layer,
a definable implication with a two-way deduction theorem, Craig
interpolation, machine-checked cut admissibility, and the Blok–Pigozzi
conditions verified on the matrix (**ZTL is algebraizable**, yet not
self-extensional); measured bridges to six
independent engineering traditions — IEEE NaN, SQL NULL, taint
tracking/IFC, abstract interpretation, imprecise probabilities,
provenance semirings; quarantine treatment of the liar, Curry, Yablo
and Russell (containment instead of explosion); verdicts carry a
stability warranty (local answer + supervaluational guarantee).

Honest pedigree: functionally ZTL is a fragment of the external layer of
Bochvar's B3 (1938); the {¬,∧,∨} core falls in the 8Kb* class. What is
ours: the implication floor (a 7-cell delta, outside the
Rosser–Turquette standardness conditions), the generating principle, and
the two-register quarantine theorem.

Run (Python 3, no dependencies):

```
python3 ztl.py         # tables + verification of the anchor axioms
python3 audit.py       # identity audit: which laws hold on the mark, which need ground; MP; greediness
python3 entailment.py  # entailment ⊨: rules vs laws, deduction theorem
python3 tableau.py     # calculus: signed tableaux + check against ⊨ (2462 pairs)
python3 quantifiers.py # quantifiers: strict witnesses, UI/EG asymmetry
python3 tableau_fo.py  # quantifier tableaux + check against enumeration (28 pairs)
python3 paradoxes.py   # liar, carousel, avenger
python3 fixedpoint.py  # quarantine as a fixed point, two registers
python3 zalgebra.py    # algebraic passport: J-operators, DDT for E, Blok–Pigozzi
python3 zinterp.py     # Craig interpolation via expressive completeness
python3 zsequent.py    # sequent reading: cut admissibility (semantic cut elimination)
python3 zfo.py         # first order over arbitrary domains: parameter tableaux
python3 zpassport.py   # quarantine passport: paradox / underdetermined / input
python3 bridge.py      # the stitch: 141 answers, Python against the Lean kernel
python3 zquasi.py      # quasivariety recon: SI generator, clone theorem, Plonka probe
python3 zipc.py        # the delta against intuitionism: G4ip vs the keel, incomparability
python3 zopsets.py     # operational sets (VR Part II): witnessed identity as ZTL atoms
python3 zchoice.py     # choice sequences (VR Part II): the stage court = lawless supervaluation
python3 zzhegalkin.py  # Zhegalkin: the {∧,⊕} basis holds entirely, the GF(2) ring needs ground
cd lean && lake build  # machine check of the core: zero axioms
```

Full regression: `python3 run_all.py` (33 stands + Lean build).

**ZTLStudio** (`tool/`): a local studio — a human states a paradox or
a claim in natural language, the AI only *translates* (negotiated
understanding → ZFL, the Zero-trust Formal Language, with a
deterministic Russian back-reading as the non-hallucinating auditor and
a validator-driven repair loop), and the measured ZTL core *judges*:
verdicts with warranties, quarantine passports, stipulation options.
A public instance runs at **https://studio.ztljudge.com** — nothing to
install. To run your own: the studio lives in its **own tree**
(`ztlstudio/ztlstudio.py`), not in this repository — `python3 ztlstudio.py`
from there →
http://localhost:8190 (no dependencies; without GROQ_API_KEY it runs in
pro mode — write ZFL by hand).

**For AI agents (MCP).** The same judge is an MCP server:
`https://api.ztljudge.com/mcp` (Streamable HTTP, no key, no sign-up;
30 requests a minute per address, 256 KB per request). Three tools:
`language` (the columns and rules of a ZFL table), `examples` (worked
documents) and `judge`. Your agent's own AI writes the table; ZTL judges
it. A compound claim (`signed & delivered`) is always judged T or F; a
claim that is a single name answers with that name's own value, which is Z
while it stays dirty or rests on something dirty. In Claude Code:

```
claude mcp add --transport http ztl https://api.ztljudge.com/mcp
```

Other MCP clients take the same URL as a remote server. Plain HTTP, for
clients without MCP, lives at the same address: `/language`, `/examples`,
`/judge` (POST), `/health`.

**Two directions from a claim to its inputs — do not mix them up.**

| | `zbackward.py` | `zdetective.py` |
|---|---|---|
| looks | ahead, to checks not yet made | back, to inputs already read |
| you give | a claim with dirty inputs | the claim **and its result, known from outside** |
| it answers | what to check | what each dirty input must have been |
| in a ZFL report | `what_to_check`, always | `inputs_from_result`, only if the document says `observed` |

`observed` is one field, and it must name the source of the result: `world:T` / `world:F` for a fact seen in the world
(every input was T or F), `judge:T` / `judge:F` for a verdict of ZTL over marks you do not see (its F says only "not
vouched", so an input behind it may have been F **or Z**).

```python
from zdetective import detective, read_as
r = detective("key | pick", {"key": "F", "pick": "Z"}, "T", "world")   # the door is open, the key was not used
r["outcome"], r["inputs"]["pick"]["could_be"]                      # 'RECOVERED', ['T']
read_as(detective("a & ~a", {}, "T", "world"))   # … a changed between two reads: read 1 of a was T; read 2 of a was F
```

**With a Lean proof.** `zjudge2lean.py` restates the judge's verdict as Lean theorems that Lean closes by itself; with
`--observed` it does the same for the pass back:

```
python3 zjudge2lean.py --name door --formula "key | pick" --mark key=F --observed world:T --out lean/gen/Door.lean
cd lean && lake env lean gen/Door.lean
```

The file says `a_pick_was_T : ∀ …, (the claim = T) → pick = T` and, for every value left standing, a filling where it occurs.
Up to 10 dirty inputs (or reads of them) for a fact, 6 for a verdict; past that it refuses. Lean proves the step from the result to the inputs,
not the result itself.

**What need not be checked.** With the result known, part of what was to be checked can be computed. `zdetective_plan.py` gives the
cheapest order of checks after which every dirty input is known, and names what it computed (in a ZFL report:
`inputs_from_result.still_to_check`, with the prices of `check_cost`). Exactly one of three took the key: two checks, not three; the
roof and the log agree: read the log, and nobody climbs. Proved in `lean/ZPlanKnown.lean`, zero axioms: no order is cheaper in the worst
case, and knowing a result never makes the checking dearer. A computed value is weaker than a checked one: it stands on the result.

Three rules for whoever uses it, a person or an AI. (1) The result must come from outside: a forced result ZTL computed from
these same dirty inputs says nothing about them. (2) What is recovered is **not a check**: it stands on the result and the
clean inputs being right, so no mark moves and it must not be written down as verified. (3) Where nothing can be said the
input stays Z, and past the size caps the answer is a refusal, not a guess. Stands: `test_zdetective.py` (every formula of
up to three leaves against plain enumeration), `test_zfl_observed.py`. Proved in `lean/ZDetective.lean`, zero axioms: a recovered
value is right if the result is; and **a result that comes out in more than half of the cases pins no input**. What
counts is how many combinations of the inputs give the result, not how often it happens in life: of an alarm with a thousand possible
causes the silence excludes every one, and the ringing names none.

Companion papers, both built on this core: **The Paradox Docket** — a
computable classification of the classical paradoxes (`zclassify.py`, E35;
DOI [10.5281/zenodo.21864081](https://doi.org/10.5281/zenodo.21864081), always the latest version),
and **The Gettier Case File** — knowledge as an earned verdict
(`zgettier.py`, E36; DOI
[10.5281/zenodo.21877469](https://doi.org/10.5281/zenodo.21877469)).

The specification and all design decisions are in `SPEC.md`; the
preprint is `publications/ztl/ZTL-draft_2.1.8.md` (every publication has its
folder under [`publications/`](publications/README.md)) —
**published on Zenodo, latest v2.1.8
([10.5281/zenodo.25849371](https://doi.org/10.5281/zenodo.25849371);
v2.1.7 [10.5281/zenodo.24729956](https://doi.org/10.5281/zenodo.24729956);
v2.1.6 [10.5281/zenodo.23776523](https://doi.org/10.5281/zenodo.23776523);
v2.1.5 [10.5281/zenodo.23740723](https://doi.org/10.5281/zenodo.23740723);
v2.1.4 [10.5281/zenodo.23737470](https://doi.org/10.5281/zenodo.23737470);
v2.1.3 [10.5281/zenodo.23648237](https://doi.org/10.5281/zenodo.23648237);
v2.1.2 [10.5281/zenodo.23019513](https://doi.org/10.5281/zenodo.23019513);
v2.1.1 [10.5281/zenodo.23008041](https://doi.org/10.5281/zenodo.23008041);
v2.1.0 [10.5281/zenodo.23007861](https://doi.org/10.5281/zenodo.23007861);
v2.0.0 [10.5281/zenodo.22842725](https://doi.org/10.5281/zenodo.22842725);
v1.4.1 [10.5281/zenodo.22644261](https://doi.org/10.5281/zenodo.22644261);
v1.4 [10.5281/zenodo.22643843](https://doi.org/10.5281/zenodo.22643843);
v1.3 [10.5281/zenodo.21472971](https://doi.org/10.5281/zenodo.21472971);
v1.2 [10.5281/zenodo.21440066](https://doi.org/10.5281/zenodo.21440066));
concept DOI
[10.5281/zenodo.21318981](https://doi.org/10.5281/zenodo.21318981)
always resolves to the latest version** (v1.0:
[10.5281/zenodo.21318982](https://doi.org/10.5281/zenodo.21318982);
text CC BY 4.0, code MIT — since 2026-08-22 the code is
dual-licensed Apache-2.0 OR MIT, at your option). **Formalization blueprint**
(theorem map with dependency graph):
https://inventor1975.github.io/ZTL/

The project originated on 2026-07-10 from an analysis of the liar
paradox; its shipyard predecessor is VSPL (a temporal paraconsistent
logic of streams).

**License.** The code is dual-licensed **Apache-2.0 OR MIT**, at your option
(`LICENSE`, `LICENSE-APACHE`, `LICENSE-MIT`). Apache 2.0 was added on
2026-08-22 for its explicit patent grant, which is what an organisation's
counsel looks for; MIT was kept rather than replaced, so that every earlier
statement that this code is MIT-licensed remains true. Nothing was withdrawn
from anyone. The preprints on Zenodo are documents and carry CC BY 4.0.

*AI participation: designed and written in a dialogue between the
curator (Vitaly Reznik) and Claude (Anthropic); all fork decisions are
the curator's.*

## Known limits

What the instrument cannot do (ceilings) and what is unfinished (gaps) is
kept in [KNOWN-LIMITS.md](KNOWN-LIMITS.md), apart from the commit log so it
cannot dissolve into it.
