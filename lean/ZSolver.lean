-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Formalised in Lean by Claude (Anthropic, an AI model) under the curation of Vitaly Reznik, 2026-12-31.
import ZSpeaks
/-!
# ZSolver — the judge against guessing the unknown. Zero axioms.

A program that does not know a value usually guesses it: "unknown, so false" or "unknown, so true". `ZSpeaks` has the
dominance of the judge over such guesses (`grant_right_where_substitution_right`), but there an answer is "right" when it
agrees with EARNED: the judge is measured by itself. Here the measure is one anybody accepts:

  **a yes is SAFE if no check can overturn it** (`Safe`): there is no way for the unknown values to turn out, each atom
  having one value, that makes the claim not true.

The judge's yes (`Yes`) is EARNED or UNEARNED, CLASSICALLY TRUE.
* `yes_iff_safe`      the judge says yes to exactly the safe claims: none missed, none that a check can overturn;
* `yes_kept`          and it keeps the yes after any check, a partial one too;
* `guess_yes_of_safe` a guess says yes to every safe claim as well;
* `guess_errs`        but every guess says yes to some claim that a check overturns, and there the judge does not;
* `judge_dominates`   the four in one statement.

THE SCOPE. A guess (`Guess`) may look at what is known and at what is not, and may treat the atoms differently; it may not
look at the claim. The same guess answers every question. A "guess" chosen anew for each claim can be safe: it can pick,
for that claim, the values that make it fail, if there are any. That is trying all the cases, and trying all the cases is
exactly the judge's yes (`ZSpeaks.grant_iff_enum`): the judge does not say more than a classical logician who tries them
all. What it adds there is the split of the yes into two, EARNED and the one that rests on "it is still the same thing".
Safety is the one-value-per-atom kind; an owner who changes a value between two reads can overturn CLASSICALLY TRUE, not
EARNED (`ZCeiling`). Elementary; not claimed as new. The count on a pool of claims: `solver.py` beside the article draft.
-/

namespace V
namespace Solver
open Speak

/-- a full check of the marking v: what was known stays, and every unknown atom gets a value -/
def Check (v w : Nat → V) : Prop := refines v w ∧ total w

/-- no check overturns the yes to φ -/
def Safe (v : Nat → V) (φ : Fm) : Prop := ¬ ∃ w, Check v w ∧ evalF w φ ≠ T

/-- the judge's yes: EARNED or UNEARNED, CLASSICALLY TRUE -/
def Yes (v : Nat → V) (φ : Fm) : Prop := earnedR v φ ∨ EarnedIfStable v φ

/-- a way of guessing: for each marking, values for the unknown atoms (the claim is not shown to it) -/
structure Guess where
  fill : (Nat → V) → (Nat → V)
  check : ∀ v, Check v (fill v)

/-- the guesser's yes: φ is true at the guessed values -/
def Guess.says (g : Guess) (v : Nat → V) (φ : Fm) : Prop := evalF (g.fill v) φ = T

theorem safe_iff_enum (v : Nat → V) (φ : Fm) : Safe v φ ↔ Enum v φ :=
  ⟨fun h w hr ht => match decEq (evalF w φ) T with
     | isTrue e => e
     | isFalse n => absurd ⟨w, ⟨hr, ht⟩, n⟩ h,
   fun h ⟨w, c, n⟩ => n (h w c.1 c.2)⟩

/-- **the judge says yes to exactly the claims whose yes no check can overturn** -/
theorem yes_iff_safe (v : Nat → V) (φ : Fm) : Yes v φ ↔ Safe v φ :=
  (grant_iff_enum v φ).trans (safe_iff_enum v φ).symm

/-- a yes once given stays given, whatever part of the unknown is checked next -/
theorem yes_kept (v w : Nat → V) (φ : Fm) (hr : refines v w) (h : Yes v φ) : Yes w φ :=
  (grant_iff_enum w φ).mpr fun u hu ht =>
    (grant_iff_enum v φ).mp h u
      (fun n hn => (hu n (fun e => hn ((hr n hn).symm.trans e))).trans (hr n hn)) ht

theorem guess_yes_of_safe (g : Guess) (v : Nat → V) (φ : Fm) (h : Safe v φ) : g.says v φ :=
  (safe_iff_enum v φ).mp h (g.fill v) (g.check v).1 (g.check v).2

/-- nothing is known -/
def dark : Nat → V := fun _ => Z

theorem check_const (c : V) (hc : c ≠ Z) : Check dark (fun _ => c) :=
  ⟨fun _ h => absurd rfl h, fun _ => hc⟩

/-- **every guess errs**: with nothing known it says yes to p or yes to not-p, a check overturns that yes, and the judge
does not say it -/
theorem guess_errs (g : Guess) : ∃ φ, g.says dark φ ∧ ¬ Safe dark φ ∧ ¬ Yes dark φ := by
  have key : ∀ φ, g.says dark φ → ¬ Safe dark φ → ∃ φ, g.says dark φ ∧ ¬ Safe dark φ ∧ ¬ Yes dark φ :=
    fun φ s n => ⟨φ, s, n, fun y => n ((yes_iff_safe dark φ).mp y)⟩
  cases e : g.fill dark 0 with
  | T => exact key (.atom 0) e (fun h => h ⟨fun _ => F, check_const F (fun k => nomatch k), fun k => nomatch k⟩)
  | F =>
    refine key (.neg (.atom 0)) ?_
      (fun h => h ⟨fun _ => T, check_const T (fun k => nomatch k), fun k => nomatch k⟩)
    show znot (g.fill dark 0) = T
    rw [e]; rfl
  | Z => exact absurd e ((g.check dark).2 0)

/-- **the judge dominates every guess**: it gives every safe yes that the guess gives and no other yes; and somewhere the
guess says a yes that a check overturns, where the judge does not -/
theorem judge_dominates (g : Guess) :
    (∀ v φ, g.says v φ → Safe v φ → Yes v φ) ∧
    (∀ v φ, Yes v φ → Safe v φ ∧ g.says v φ) ∧
    (∃ v φ, g.says v φ ∧ ¬ Safe v φ ∧ ¬ Yes v φ) :=
  ⟨fun v φ _ h => (yes_iff_safe v φ).mpr h,
   fun v φ h => ⟨(yes_iff_safe v φ).mp h, guess_yes_of_safe g v φ ((yes_iff_safe v φ).mp h)⟩,
   ⟨dark, guess_errs g⟩⟩

/-- the two usual guesses are guesses: unknown = false, unknown = true -/
def allFill (c : V) (hc : c ≠ Z) : Guess where
  fill v := subst v c
  check v := ⟨subst_refines v c, fun n => by
    show (if v n = Z then c else v n) ≠ Z
    cases h : v n with
    | T => exact fun k => nomatch k
    | F => exact fun k => nomatch k
    | Z => exact hc⟩

end Solver
end V

#print axioms V.Solver.safe_iff_enum
#print axioms V.Solver.yes_iff_safe
#print axioms V.Solver.yes_kept
#print axioms V.Solver.guess_yes_of_safe
#print axioms V.Solver.guess_errs
#print axioms V.Solver.judge_dominates
#print axioms V.Solver.allFill
