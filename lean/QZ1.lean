import ZTL
import ZRead
import QZ3
/-!
# QZ, theorem 1 — on MO2, the smallest quantum lattice: what the lattice knows beyond the kernel's strict verdict,
and where it refutes what the kernel leaves UNEARNED, CLASSICALLY TRUE. Zero axioms.

    lake build QZ1

REWRITTEN 2026-12-13 on ZTL's own reading. Version 1 (2026-11-27) computed the strict verdict with strong Kleene
(`ke`), a stand-in from before the pure branch; the curator's word of 2026-11-22 ("only ZTL") removed Kleene from the
kernel, and on 2026-12-13 he caught that the stand-in had been read as ZTL itself (ZTL's table is not Kleene's: there
¬Z = F, every compound is T or F, `V.evalF_classical`). Now every verdict below is the kernel's own: `earnedR` /
`refutedR` (the dirty reading `V.rd`, each occurrence of a dirty atom read on its own) and `stableT` (one value
per atom, every cleaning), all from `ZRead.lean`. QZ2 (the Kleene version for every lattice) is deleted: its statement
for the kernel's own reading is `QZ3.earned_sound` / `QZ3.refuted_sound`.

MO2 is `QZ3.mo2`: ⊥, ⊤ and two contexts {a, a'}, {b, b'} (questions that cannot be asked together). The run: a was
asked and answered yes (atom 0 marked T, its element a), b was not asked (atom 1 marked Z, its element b); the state
is a.

  * `strict_sound`  — on MO2, EARNED lies above the state and REFUTED has its negation above it (QZ3 on `QZ3.mo2`).
  * `converse_fails` — the lattice refutes `a ∧ b` (its value is ⊥), the kernel neither earns nor refutes it: the
    lattice knows that the two contexts exclude each other, the reading of the dirty b does not.
  * `stable_is_not_lattice` — `¬b ∨ (a ∧ b)` holds in every cleaning (CLASSICALLY TRUE) and is not EARNED; its lattice value
    is b', which the state a neither lies under nor excludes.
  * `stable_refuted_by_lattice` — `((a ∧ b) ∨ ¬b) ∧ a` holds in every cleaning and is not EARNED, yet its lattice
    value is ⊥: in the state a it is false. CLASSICALLY TRUE is said under the condition on which it would hold (one value of b
    for every occurrence); the lattice denies the condition.
-/

namespace QZ1
open V

/-- the run: a answered yes, b not asked -/
def mk : Nat → V
  | 0 => T
  | _ + 1 => Z
/-- the elements: atom 0 is a, every other atom is b -/
def val : Nat → QZ3.Q
  | 0 => .a
  | _ + 1 => .b

def A : Fm := .atom 0
def B : Fm := .atom 1

/-- the run agrees with the state a -/
theorem run_a_yes : QZ3.Agrees QZ3.mo2 .a mk val := by
  intro n
  cases n with
  | zero => exact ⟨fun _ => (by decide : QZ3.qle .a .a), fun h => V.noConfusion h⟩
  | succ m => exact ⟨fun h => V.noConfusion h, fun h => V.noConfusion h⟩

/-- on MO2, the kernel's strict verdicts are the lattice's (QZ3 on `QZ3.mo2`) -/
theorem strict_sound (s : QZ3.Q) (v : Nat → V) (w : Nat → QZ3.Q) (h : QZ3.Agrees QZ3.mo2 s v w) (φ : Fm) :
    (earnedR v φ → QZ3.mo2.le s (QZ3.qe QZ3.mo2 w φ)) ∧
    (refutedR v φ → QZ3.mo2.le s (QZ3.mo2.neg (QZ3.qe QZ3.mo2 w φ))) :=
  ⟨QZ3.earned_sound QZ3.mo2 s v w h φ, QZ3.refuted_sound QZ3.mo2 s v w h φ⟩

/-- in a cleaning of the run, a is true -/
theorem a_clean (c : Nat → Bool) (hc : cleans mk c) : c 0 = true := by
  have h := hc 0
  revert h
  show [true].contains (c 0) = true → c 0 = true
  generalize c 0 = x
  cases x <;> decide

/-- **The converse fails.** The lattice refutes `a ∧ b` in the state a; the kernel neither earns nor refutes it. -/
theorem converse_fails :
    QZ3.qle .a (QZ3.qneg (QZ3.qe QZ3.mo2 val (.conj A B))) ∧
    ¬ earnedR mk (.conj A B) ∧ ¬ refutedR mk (.conj A B) := by
  refine ⟨by decide, ?_, ?_⟩
  · show ¬ ((rd mk (.conj A B)).2 = false); decide
  · show ¬ ((rd mk (.conj A B)).1 = false); decide

/-- **Where "true in every cleaning" is not the lattice's truth.** -/
theorem stable_is_not_lattice :
    stableT mk (.disj (.neg B) (.conj A B)) ∧ ¬ earnedR mk (.disj (.neg B) (.conj A B)) ∧
    QZ3.qe QZ3.mo2 val (.disj (.neg B) (.conj A B)) = .b' ∧
    ¬ QZ3.qle .a .b' ∧ ¬ QZ3.qle .a (QZ3.qneg .b') := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro c hc
    have h0 := a_clean c hc
    show (!(c 1) || (c 0 && c 1)) = true
    rw [h0]
    generalize c 1 = y
    cases y <;> rfl
  · show ¬ ((rd mk (.disj (.neg B) (.conj A B))).2 = false); decide

/-- **The lattice can REFUTE what every cleaning makes true.** -/
theorem stable_refuted_by_lattice :
    stableT mk (.conj (.disj (.conj A B) (.neg B)) A) ∧ ¬ earnedR mk (.conj (.disj (.conj A B) (.neg B)) A) ∧
    QZ3.qe QZ3.mo2 val (.conj (.disj (.conj A B) (.neg B)) A) = .bot ∧
    QZ3.qle .a (QZ3.qneg (QZ3.qe QZ3.mo2 val (.conj (.disj (.conj A B) (.neg B)) A))) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro c hc
    have h0 := a_clean c hc
    show (((c 0 && c 1) || !(c 1)) && c 0) = true
    rw [h0]
    generalize c 1 = y
    cases y <;> rfl
  · show ¬ ((rd mk (.conj (.disj (.conj A B) (.neg B)) A)).2 = false); decide

end QZ1

#print axioms QZ1.run_a_yes
#print axioms QZ1.strict_sound
#print axioms QZ1.a_clean
#print axioms QZ1.converse_fails
#print axioms QZ1.stable_is_not_lattice
#print axioms QZ1.stable_refuted_by_lattice
