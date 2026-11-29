import ZNet
import ZRound
import QZ8
import QZ10
import QZ12
import QZ18
import QZ20
import QZ21

/-!
# QZ23 — a state as a WITNESS: the value of an operator in a given vector, computed on data. Zero axioms.

(2026-11-29. Written with AI.)

QZ20/QZ21 certify a functional that has ONE value on the knowledge. Where its value depends on the state the judge
says "above the classical maximum IN SOME STATES" - and that is certified by exhibiting one: a vector of data ψ with

  `held_g`     the knowledge's projection holds it,
  `qf_lit`     d·⟨ψ|O|ψ⟩ = h(A),  A = ψᵀ·N_O·ψ computed on the data,
  `ip_gvec`    ⟨ψ|ψ⟩ = h(B),      B = ψᵀ·ψ,

so that "the value in ψ exceeds c" is the STRICT comparison A > d·c·B of two data (a zero vector cannot pass it:
then A = B = 0). One witness is certified, not the greatest value. Over any `QZ21.DRing` (`qf_lit`, `ip_gvec`,
`held_g`: states with √2), and on the integer matrices of QZ18 (`qf_lit_z`, `ip_zvec`; the holding is `QZ18.lit_mv`).
-/

namespace QZ23
open ZNet ZRound QZ7 QZ8 QZ10 QZ12 QZ18 QZ21

variable {α : Type} (F : OF α) {ζ : Type} (R : DRing F ζ) (I : Inv F) (l : List Nat) (dz : ζ) (hd : R.h dz ≠ F.zero)

/-- ψᵀ·N·ψ on data -/
def gqf (l : List Nat) (N : GM ζ) (v : GV ζ) : ζ := gS F R l (fun i => gS F R l (fun j => R.mul (v i) (R.mul (N i j) (v j))))
/-- ψᵀ·ψ on data -/
def gip (l : List Nat) (v : GV ζ) : ζ := gS F R l (fun i => R.mul (v i) (v i))

theorem ip_gvec (v : GV ζ) : ip F l (gvec F R v) (gvec F R v) = R.h (gip F R l v) := by
  show S F l (fun i => F.mul (R.h (v i)) (R.h (v i))) = R.h (gS F R l (fun i => R.mul (v i) (v i)))
  rw [h_S]
  exact S_congr F l (fun i _ => (R.h_mul (v i) (v i)).symm)

include hd in
/-- THE VALUE IN A VECTOR, ON DATA: h(d)·⟨ψ|O|ψ⟩ = h(ψᵀ·N·ψ) for O = (1/d)·N -/
theorem qf_lit (N : GM ζ) (v : GV ζ) :
    F.mul (R.h dz) (qf F l (lit F R I dz N) (gvec F R v)) = R.h (gqf F R l N v) := by
  have inner : ∀ i, S F l (fun j => F.mul (R.h (v i)) (F.mul (F.mul (sc F R I dz) (R.h (N i j))) (R.h (v j)))) =
      F.mul (sc F R I dz) (R.h (gS F R l (fun j => R.mul (v i) (R.mul (N i j) (v j))))) := fun i => by
    rw [h_S, ← S_mul F (sc F R I dz) (fun j => R.h (R.mul (v i) (R.mul (N i j) (v j)))) l]
    exact S_congr F l (fun j _ => by
      show F.mul (R.h (v i)) (F.mul (F.mul (sc F R I dz) (R.h (N i j))) (R.h (v j))) =
        F.mul (sc F R I dz) (R.h (R.mul (v i) (R.mul (N i j) (v j))))
      rw [R.h_mul, R.h_mul, F.mul_assoc, QZ20.mul_left_comm])
  have e : qf F l (lit F R I dz N) (gvec F R v) = F.mul (sc F R I dz) (R.h (gqf F R l N v)) := by
    show S F l (fun i => S F l (fun j => F.mul (R.h (v i)) (F.mul (F.mul (sc F R I dz) (R.h (N i j))) (R.h (v j))))) =
      F.mul (sc F R I dz) (R.h (gS F R l (fun i => gS F R l (fun j => R.mul (v i) (R.mul (N i j) (v j))))))
    rw [h_S, ← S_mul F (sc F R I dz) (fun i => R.h (gS F R l (fun j => R.mul (v i) (R.mul (N i j) (v j))))) l]
    exact S_congr F l (fun i _ => inner i)
  rw [e, ← F.mul_assoc, F.mul_comm (R.h dz), sc_mul F R I dz hd, ZRound.one_mul]

include hd in
/-- the knowledge's projection holds the vector: N_K·ψ = d·ψ on data -/
theorem held_g {NK : GM ζ} {v : GV ζ} (h : gvchk F R l (gmv F R l NK v) (fun i => R.mul dz (v i)) = true) :
    veq l (mv F l (lit F R I dz NK) (gvec F R v)) (gvec F R v) := lit_mv F R I l dz hd h

/-! ### a comparison may be made on smaller numbers -/

/-- the inverse of a natural number is not negative -/
theorem inv_nat_nonneg (k : Nat) (hk : nat F k ≠ F.zero) : F.le F.zero (I.inv (nat F k)) := by
  have u : F.mul (I.inv (nat F k)) (nat F k) = F.one := by rw [F.mul_comm]; exact I.mul_inv hk
  have e : I.inv (nat F k) = F.mul (F.mul (I.inv (nat F k)) (I.inv (nat F k))) (nat F k) := by
    rw [F.mul_assoc, u, F.mul_one]
  rw [e]
  exact F.mul_nonneg (F.sq_nonneg _) (nat_nonneg F k)

include I in
/-- STRICTLY ABOVE, KEPT UNDER A COMMON FACTOR: if x is not ≤ y, then k·x is not ≤ k·y for a natural k that is not zero -
so a comparison of large data may be decided on the data divided by their common factor -/
theorem not_le_scale (k : Nat) (hk : nat F k ≠ F.zero) {x y X Y : α} (hX : X = F.mul (nat F k) x) (hY : Y = F.mul (nat F k) y)
    (h : ¬ F.le x y) : ¬ F.le X Y := fun hle => by
  rw [hX, hY] at hle
  have m := F.mul_le_mul_left (inv_nat_nonneg F I k hk) hle
  have u : F.mul (I.inv (nat F k)) (nat F k) = F.one := by rw [F.mul_comm]; exact I.mul_inv hk
  rw [← F.mul_assoc, ← F.mul_assoc, u, ZRound.one_mul, ZRound.one_mul] at m
  exact h m

/-! ### the same on the integer matrices of QZ18 (their checks name no field, so they stay computations) -/

/-- ψᵀ·N·ψ on integers -/
def zqf (l : List Nat) (N : ZM) (v : ZV) : Z2 := zS l (fun i => zS l (fun j => zmul (v i) (zmul (N i j) (v j))))
/-- ψᵀ·ψ on integers -/
def zip (l : List Nat) (v : ZV) : Z2 := zS l (fun i => zmul (v i) (v i))

theorem ip_zvec (v : ZV) : ip F l (zvec F v) (zvec F v) = zi F (zip l v) := by
  show S F l (fun i => F.mul (zi F (v i)) (zi F (v i))) = zi F (zS l (fun i => zmul (v i) (v i)))
  rw [zi_S]
  exact S_congr F l (fun i _ => (zi_mul F (v i) (v i)).symm)

/-- THE VALUE IN A VECTOR, ON INTEGERS: d·⟨ψ|O|ψ⟩ = ψᵀ·N·ψ for O = (1/d)·N -/
theorem qf_lit_z (d : Nat) (hdn : nat F d ≠ F.zero) (N : ZM) (v : ZV) :
    F.mul (nat F d) (qf F l (QZ18.lit F I d N) (zvec F v)) = zi F (zqf l N v) := by
  have inner : ∀ i, S F l (fun j => F.mul (zi F (v i)) (F.mul (F.mul (QZ18.sc F I d) (zi F (N i j))) (zi F (v j)))) =
      F.mul (QZ18.sc F I d) (zi F (zS l (fun j => zmul (v i) (zmul (N i j) (v j))))) := fun i => by
    rw [zi_S, ← S_mul F (QZ18.sc F I d) (fun j => zi F (zmul (v i) (zmul (N i j) (v j)))) l]
    exact S_congr F l (fun j _ => by
      show F.mul (zi F (v i)) (F.mul (F.mul (QZ18.sc F I d) (zi F (N i j))) (zi F (v j))) =
        F.mul (QZ18.sc F I d) (zi F (zmul (v i) (zmul (N i j) (v j))))
      rw [zi_mul, zi_mul, F.mul_assoc, QZ20.mul_left_comm])
  have e : qf F l (QZ18.lit F I d N) (zvec F v) = F.mul (QZ18.sc F I d) (zi F (zqf l N v)) := by
    show S F l (fun i => S F l (fun j => F.mul (zi F (v i)) (F.mul (F.mul (QZ18.sc F I d) (zi F (N i j))) (zi F (v j))))) =
      F.mul (QZ18.sc F I d) (zi F (zS l (fun i => zS l (fun j => zmul (v i) (zmul (N i j) (v j))))))
    rw [zi_S, ← S_mul F (QZ18.sc F I d) (fun i => zi F (zS l (fun j => zmul (v i) (zmul (N i j) (v j))))) l]
    exact S_congr F l (fun i _ => inner i)
  rw [e, ← F.mul_assoc, F.mul_comm (nat F d), QZ18.sc_mul F I d hdn, ZRound.one_mul]

end QZ23

#print axioms QZ23.ip_gvec
#print axioms QZ23.qf_lit
#print axioms QZ23.held_g
#print axioms QZ23.ip_zvec
#print axioms QZ23.qf_lit_z
#print axioms QZ23.not_le_scale
