import ZGrade
/-!
# ZStableCeiling — what a judge cannot add, and what OPEN leaves unsaid. Zero axioms.

The curator's thesis (2026-12-22): ZTL is the logical maximum; a problem it leaves unsolved is to be refuted or is without a
subject. Two claims are inside, and they part here.

1. THE CEILING HOLDS FOR THE LAYING. Let a judge be ANY function of the marking and the formula. If it is never wrong IN
   CLASSICAL LOGIC, where an atom has one value at all its occurrences — its "yes" is true in every completion of the marks,
   its "no" false in every completion — then whatever it says, `best` says too (`ceiling`), and `best` is never wrong itself (`best_sound`). Where `best` is silent there is a completion
   where the claim is not true and one where it is not false (`open_has_two_worlds`). They are two different ones, unless the
   formula has the constant Z in it: then one completion can give Z and serve as both.
2. SILENCE IS NOT YET "WITHOUT A SUBJECT". `any_truth_laid_bare_is_open`: any statement laid as one dirty atom is OPEN,
   a proved one too; the ceiling is the laying's, not the problem's. `never_neither`: of a proposition it can never be shown
   that it is neither so nor not so. `no_lamp_is_an_answer`: once "a lamp is lit" is ruled out, that is the answer "none is".
3. THREE ACTS TO A BINARY ANSWER (the curator: do nothing, switch on, switch off): `excluded_middle_waits_for_an_act`.

RELATION TO `ZCeiling` (2026-12-13). That module gives the ceiling of verdicts that take no credit on identity either (two
occurrences of one dirty atom are not assumed to agree: its owner may change it between two reads): it is EARNED, and it is
ZTL's own. Here that credit is allowed, and the ceiling is CLASSICALLY TRUE: classical truth, not truth earned in ZTL. Together: both levels of the judge are the best possible of their kind.

Elementary; not claimed as new (the ceiling is the supervaluation argument). The prediction, frozen first:
`dilemmas/ceiling.PREDICTION.md`; the stand: `dilemmas/ceiling.py`.
-/

namespace ZStableCeiling
open V (T F Z)
open ZGrade

/-- `w` is a completion of `m`: verified atoms keep their value and every mark is read. -/
def Completion (m w : Nat → V) : Prop := refines m w ∧ ∀ n, w n ≠ Z

/-- A judge never wrong in classical logic: "yes" is true, "no" is false, in every completion, one value per atom. -/
def NeverWrong (J : (Nat → V) → Fm → Option Bool) : Prop :=
  ∀ m φ, (J m φ = some true → ∀ w, Completion m w → evalF w φ = T) ∧
         (J m φ = some false → ∀ w, Completion m w → evalF w φ = F)

def always (x : V) (m : Nat → V) (φ : Fm) : Bool := allCom (fun w => veq (evalF w φ) x) m (atomsL φ)

/-- The completion judge: the stable reading of `ztljudge.judge`. -/
def best (m : Nat → V) (φ : Fm) : Option Bool :=
  cond (always T m φ) (some true) (cond (always F m φ) (some false) none)

theorem always_sound {x : V} {m : Nat → V} {φ : Fm} (h : always x m φ = true) :
    ∀ w, Completion m w → evalF w φ = x := by
  intro w hw
  have e : evalF (restr m w (atomsL φ)) φ = evalF w φ := evalF_congr φ (fun n hn => restr_on m w _ n hn)
  have := allCom_sound _ (pext φ x) (atomsL φ) m h (restr m w (atomsL φ)) (restr_refines hw.1 _)
    (fun n hn => by rw [restr_on m w _ n hn]; exact hw.2 n) (restr_out m w _)
  rw [← e]; exact veq_eq this

/-- Every marking has a completion: read each mark as `T`. -/
theorem completed (m : Nat → V) : Completion m (total m) := by
  constructor
  · intro n hn; show cond (isZ (m n)) T (m n) = m n
    cases hz : isZ (m n) with
    | true => exact absurd (isZ_true hz) hn
    | false => rfl
  · intro n; show cond (isZ (m n)) T (m n) ≠ Z
    cases hz : isZ (m n) with
    | true => exact fun e => by cases e
    | false => exact isZ_false hz

theorem always_complete {x : V} {m : Nat → V} {φ : Fm} (h : always x m φ = false) :
    ∃ w, Completion m w ∧ evalF w φ ≠ x := by
  obtain ⟨w, hw, hL, hp⟩ := allCom_complete _ (atomsL φ) m h
  refine ⟨total w, ⟨refines_trans hw (completed w).1, (completed w).2⟩, ?_⟩
  have ee : evalF (total w) φ = evalF w φ := evalF_congr φ (fun n hn => (completed w).1 n (hL n hn))
  intro H; rw [ee] at H; rw [H, veq_refl] at hp; cases hp

theorem best_sound : NeverWrong best := by
  intro m φ
  constructor
  · intro h
    have h' : cond (always T m φ) (some true) (cond (always F m φ) (some false) none) = some true := h
    cases ht : always T m φ with
    | true => exact always_sound ht
    | false =>
        rw [ht] at h'
        cases hf : always F m φ with
        | true => rw [hf] at h'; cases h'
        | false => rw [hf] at h'; cases h'
  · intro h
    have h' : cond (always T m φ) (some true) (cond (always F m φ) (some false) none) = some false := h
    cases ht : always T m φ with
    | true => rw [ht] at h'; cases h'
    | false =>
        rw [ht] at h'
        cases hf : always F m φ with
        | true => exact always_sound hf
        | false => rw [hf] at h'; cases h'

/-- THE CEILING: whatever a judge that is never wrong says, the completion judge says. -/
theorem ceiling (J : (Nat → V) → Fm → Option Bool) (hJ : NeverWrong J) (m : Nat → V) (φ : Fm) :
    ∀ b, J m φ = some b → best m φ = some b
  | true, h => by
      show cond (always T m φ) (some true) _ = some true
      cases ht : always T m φ with
      | true => rfl
      | false =>
          obtain ⟨w, hw, hne⟩ := always_complete ht
          exact absurd ((hJ m φ).1 h w hw) hne
  | false, h => by
      show cond (always T m φ) (some true) (cond (always F m φ) (some false) none) = some false
      cases ht : always T m φ with
      | true =>
          have e1 := always_sound ht _ (completed m)
          rw [(hJ m φ).2 h _ (completed m)] at e1; cases e1
      | false =>
          cases hf : always F m φ with
          | true => rfl
          | false =>
              obtain ⟨w, hw, hne⟩ := always_complete hf
              exact absurd ((hJ m φ).2 h w hw) hne

/-- Silence has two witnesses (one and the same world, if the claim is Z in it: `cst Z`). -/
theorem open_has_two_worlds {m : Nat → V} {φ : Fm} (h : best m φ = none) :
    (∃ w, Completion m w ∧ evalF w φ ≠ T) ∧ (∃ w, Completion m w ∧ evalF w φ ≠ F) := by
  have h' : cond (always T m φ) (some true) (cond (always F m φ) (some false) none) = none := h
  cases ht : always T m φ with
  | true => rw [ht] at h'; cases h'
  | false =>
      rw [ht] at h'
      cases hf : always F m φ with
      | true => rw [hf] at h'; cases h'
      | false => exact ⟨always_complete ht, always_complete hf⟩

/-- Before any verification. -/
def untouched : Nat → V := fun _ => Z

/-- Any statement, a proved one too, laid as one dirty atom is OPEN: the silence is about the laying. `P` does not occur in
the conclusion, and that is the whole point: the judge sees an atom, and nothing of what it stands for. -/
theorem any_truth_laid_bare_is_open (P : Prop) (_proved : P) : best untouched (.atom 0) = none := rfl

/-- Of a proposition it can never be shown that it is neither so nor not so. -/
theorem never_neither (P : Prop) : ¬ (¬ P ∧ ¬ ¬ P) := fun h => h.2 h.1

/-- Once "a lamp is lit" is ruled out, "none is lit" is the answer, lamp by lamp. -/
theorem no_lamp_is_an_answer (lit : Nat → Bool) (h : ¬ ∃ n, lit n = true) : ∀ n, lit n = false := by
  intro n
  cases e : lit n with
  | true => exact absurd ⟨n, e⟩ h
  | false => rfl

/-- Three acts to a binary answer: before any act the excluded middle is not established; after either switch it is. -/
theorem excluded_middle_waits_for_an_act :
    evalF (fun _ => Z) (.disj (.atom 0) (.neg (.atom 0))) ≠ T ∧
    evalF (fun _ => T) (.disj (.atom 0) (.neg (.atom 0))) = T ∧
    evalF (fun _ => F) (.disj (.atom 0) (.neg (.atom 0))) = T :=
  ⟨(fun e => by cases e), rfl, rfl⟩

end ZStableCeiling

#print axioms ZStableCeiling.best_sound
#print axioms ZStableCeiling.ceiling
#print axioms ZStableCeiling.open_has_two_worlds
#print axioms ZStableCeiling.any_truth_laid_bare_is_open
#print axioms ZStableCeiling.never_neither
#print axioms ZStableCeiling.no_lamp_is_an_answer
#print axioms ZStableCeiling.excluded_middle_waits_for_an_act
