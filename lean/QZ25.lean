import ZNet
import ZRound
import QZ15
import QZ16
import QZ18
import QZ20
import QZ21
import QZ21R2
import QOF
import VR.Meta.CSRNorm

/-!
# QZ25 — the order of Q(√2), decided ON INTEGERS. Zero axioms.

(2026-11-29. Written with AI: Logic1's draft, landed by Logic2.)

A certificate over Q(√2) compares two numbers of data, pairs of integers (p, q) = p + q·√2. `QZ21R2.r2le` decides that
order in the kernel's rationals, which normalise by search: MEASURED 2026-11-29, a whole CHSH certificate comparing
2·√2 with 2 took 6.5 s, and with 6·√2 against 6 it was stopped at 240 s (through `QZ21R2.r2le`); through this file
the same certificates take 6.4 s and 6.3 s, and ×1000 4.1 s. Here the order is decided on the integers themselves.

  `zi_le`, `zi_le_rev`   the order of the integers of QZ18 is the order of their images in any ordered field (the
                         second where 1 ≠ 0);
  `posZB`                p + q·√2 ≥ 0 as a computation: (p ≥ 0 and p² ≥ 2q²) or (q ≥ 0 and p² ≤ 2q²) - the two ways
                         of `QZ15.Pos`, on integers;
  `pos_z`, `npos_z`      it says what `QZ15.Pos` says of ⟨p, q⟩ read into F[√2];
  `h_pair`               the data pair (p, q) of `QZ21.ext` over F[√2] IS the element ⟨p, q⟩;
  `le_z`, `not_le_z`     for Q(√2) (`QZ21R2.zr2`): x ≤ y, and not x ≤ y, decided by `posZB` on y − x.
-/

namespace QZ25
open ZNet QZ15 QZ18 QZ20 QZ21

section Ring
variable {α : Type} (R : VR.CSR.CR α)
theorem ra (a b c : α) : R.r (R.add a (R.neg b)) (R.add (R.add (R.add a c) (R.neg c)) (R.neg b)) := by cr_ring R
theorem rb (x1 y2 k x2 : α) : R.r (R.add (R.add (R.add (R.add x1 y2) k) (R.neg x2)) (R.neg y2)) (R.add (R.add x1 (R.neg x2)) k) := by cr_ring R
end Ring

variable {α : Type} (F : OF α)

theorem ia (a b c : α) : F.add a (F.neg b) = F.add (F.add (F.add a c) (F.neg c)) (F.neg b) := ra (ofCR F) a b c
theorem ib (x1 y2 k x2 : α) : F.add (F.add (F.add (F.add x1 y2) k) (F.neg x2)) (F.neg y2) = F.add (F.add x1 (F.neg x2)) k :=
  rb (ofCR F) x1 y2 k x2

/-- THE ORDER OF THE INTEGERS IS CARRIED INTO THE FIELD -/
theorem zi_le {x y : Z2} (h : zle x y) : F.le (zi F x) (zi F y) := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  have e : F.add (nat F y.1) (nat F x.2) = F.add (F.add (nat F x.1) (nat F y.2)) (nat F k) := by
    rw [← nat_add, ← nat_add, ← nat_add, hk]
  have ey : zi F y = F.add (zi F x) (nat F k) := by
    show F.add (nat F y.1) (F.neg (nat F y.2)) = F.add (F.add (nat F x.1) (F.neg (nat F x.2))) (nat F k)
    rw [ia F (nat F y.1) (nat F y.2) (nat F x.2), e]
    exact ib F _ _ _ _
  rw [ey]
  have := F.add_le_add (F.le_refl (zi F x)) (nat_nonneg F k)
  rw [F.add_zero] at this
  exact this

/-- ... and back, where 1 ≠ 0 -/
theorem zi_le_rev (h1 : F.one ≠ F.zero) {x y : Z2} (h : F.le (zi F x) (zi F y)) : zle x y := by
  cases Nat.le_total (x.1 + y.2) (y.1 + x.2) with
  | inl a => exact a
  | inr a =>
      have e : zeq x y := zi_inj F h1 (F.le_antisymm h (zi_le F (x := y) (y := x) a))
      exact Nat.le_of_eq e

/-- p² − 2q² -/
def zN (p q : Z2) : Z2 := zsub (zmul p p) (zmul (2, 0) (zmul q q))

/-- p + q·√2 ≥ 0, as a computation on integers -/
def posZB (p q : Z2) : Bool :=
  (zleB (0, 0) p && zleB (0, 0) (zN p q)) || (zleB (0, 0) q && zleB (zN p q) (0, 0))

theorem two_is : zi F (2, 0) = F.add F.one F.one := by
  rw [zi_d0]
  show F.add (F.add F.zero F.one) F.one = F.add F.one F.one
  rw [ZNet.zero_add]

/-- the norm of ⟨p, q⟩ is the integer p² − 2q² -/
theorem nrm_z (p q : Z2) : nrm (ofCR F) ⟨zi F p, zi F q⟩ = zi F (zN p q) := by
  show F.add (F.mul (zi F p) (zi F p)) (F.neg (F.mul (F.add F.one F.one) (F.mul (zi F q) (zi F q)))) = zi F (zN p q)
  unfold zN
  rw [zi_sub, zi_mul, zi_mul, zi_mul, two_is]

theorem bor_t : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by decide
theorem band_t : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by decide
theorem bor_f : ∀ a b : Bool, (a || b) = false → a = false ∧ b = false := by decide
theorem band_i : ∀ a b : Bool, a = true → b = true → (a && b) = true := by decide

theorem zleB_complete {x y : Z2} (h : zle x y) : zleB x y = true := Nat.ble_eq_true_of_le h

/-- `posZB` says no more than `QZ15.Pos` -/
theorem pos_z {p q : Z2} (h : posZB p q = true) : Pos F ⟨zi F p, zi F q⟩ := by
  cases bor_t _ _ h with
  | inl a =>
      have ⟨a1, a2⟩ := band_t _ _ a
      refine Or.inl ⟨?_, ?_⟩
      · have := zi_le F (zleB_sound a1)
        rw [zi_zero] at this
        exact this
      · show F.le F.zero (nrm (ofCR F) ⟨zi F p, zi F q⟩)
        rw [nrm_z]
        have := zi_le F (zleB_sound a2)
        rw [zi_zero] at this
        exact this
  | inr b =>
      have ⟨b1, b2⟩ := band_t _ _ b
      refine Or.inr ⟨?_, ?_⟩
      · have := zi_le F (zleB_sound b1)
        rw [zi_zero] at this
        exact this
      · show F.le (nrm (ofCR F) ⟨zi F p, zi F q⟩) F.zero
        rw [nrm_z]
        have := zi_le F (zleB_sound b2)
        rw [zi_zero] at this
        exact this

/-- ... and no less, where 1 ≠ 0 -/
theorem npos_z (h1 : F.one ≠ F.zero) {p q : Z2} (h : posZB p q = false) : ¬ Pos F ⟨zi F p, zi F q⟩ := fun hp => by
  have ⟨fa, fb⟩ := bor_f _ _ h
  cases hp with
  | inl a =>
      have a1 : F.le (zi F (0, 0)) (zi F p) := by rw [zi_zero]; exact a.1
      have a2 : F.le (zi F (0, 0)) (zi F (zN p q)) := by rw [zi_zero, ← nrm_z]; exact a.2
      rw [band_i _ _ (zleB_complete (zi_le_rev F h1 a1)) (zleB_complete (zi_le_rev F h1 a2))] at fa
      cases fa
  | inr b =>
      have b1 : F.le (zi F (0, 0)) (zi F q) := by rw [zi_zero]; exact b.1
      have b2 : F.le (zi F (zN p q)) (zi F (0, 0)) := by rw [zi_zero, ← nrm_z]; exact b.2
      rw [band_i _ _ (zleB_complete (zi_le_rev F h1 b1)) (zleB_complete (zi_le_rev F h1 b2))] at fb
      cases fb

/-! ### the data pair (p, q) is the element ⟨p, q⟩ of F[√2] -/

variable (dle : ∀ x y : α, Decidable (F.le x y)) (nr : NoRoot2 F)

theorem nat_a : ∀ k : Nat, (nat (ext2OF F dle nr) k).a = nat F k
  | 0 => rfl
  | k + 1 => by
      show F.add (nat (ext2OF F dle nr) k).a F.one = F.add (nat F k) F.one
      rw [nat_a k]

theorem nat_b : ∀ k : Nat, (nat (ext2OF F dle nr) k).b = F.zero
  | 0 => rfl
  | k + 1 => by
      show F.add (nat (ext2OF F dle nr) k).b F.zero = F.zero
      rw [nat_b k, F.add_zero]

theorem zi_ext (p : Z2) : zi (ext2OF F dle nr) p = ⟨zi F p, F.zero⟩ :=
  ext2 (by
      show F.add (nat (ext2OF F dle nr) p.1).a (F.neg (nat (ext2OF F dle nr) p.2).a) = zi F p
      rw [nat_a, nat_a]
      rfl) (by
      show F.add (nat (ext2OF F dle nr) p.1).b (F.neg (nat (ext2OF F dle nr) p.2).b) = F.zero
      rw [nat_b, nat_b, ZNet.neg_zero, F.add_zero])

/-- THE DATA PAIR IS THE ELEMENT: p + √2·q, computed in F[√2], is ⟨p, q⟩ -/
theorem h_pair (p q : Z2) :
    (ext2OF F dle nr).add (zi (ext2OF F dle nr) p) ((ext2OF F dle nr).mul ⟨F.zero, F.one⟩ (zi (ext2OF F dle nr) q)) =
      ⟨zi F p, zi F q⟩ := by
  rw [zi_ext, zi_ext]
  exact ext2 (by
      show F.add (zi F p) (F.add (F.mul F.zero (zi F q)) (F.mul (F.add F.one F.one) (F.mul F.one F.zero))) = zi F p
      rw [ZNet.zero_mul, F.mul_zero, F.mul_zero, F.add_zero, F.add_zero]) (by
      show F.add F.zero (F.add (F.mul F.zero F.zero) (F.mul F.one (zi F q))) = zi F q
      rw [F.mul_zero, ZRound.one_mul, ZNet.zero_add, ZNet.zero_add])

end QZ25

/-! ### Q(√2) -/

namespace QZ25.R2
open ZNet QZ15 QZ18 QZ20 QZ21 QZ21R2

theorem q_one_ne : QOF.qOF.one ≠ QOF.qOF.zero := by decide +kernel

/-- the data of Z[√2], read into Q(√2), is the pair itself -/
theorem zr2_h (x : Z2 × Z2) : zr2.h x = ⟨zi QOF.qOF x.1, zi QOF.qOF x.2⟩ :=
  QZ25.h_pair QOF.qOF QZ16.dleQ QZ16.nrQ x.1 x.2

theorem sub_h (x y : Z2 × Z2) :
    eadd (ofCR QOF.qOF) (zr2.h y) (eneg (ofCR QOF.qOF) (zr2.h x)) = zr2.h (zsub y.1 x.1, zsub y.2 x.2) :=
  (zr2.h_sub y x).symm

/-- x ≤ y in Q(√2), decided on the integers of y − x -/
theorem le_z (x y : Z2 × Z2) (h : QZ25.posZB (zsub y.1 x.1) (zsub y.2 x.2) = true) : QZ16.r2.le (zr2.h x) (zr2.h y) := by
  show Pos QOF.qOF (eadd (ofCR QOF.qOF) (zr2.h y) (eneg (ofCR QOF.qOF) (zr2.h x)))
  rw [sub_h, zr2_h]
  exact QZ25.pos_z QOF.qOF h

/-- NOT x ≤ y in Q(√2), decided on the integers of y − x -/
theorem not_le_z (x y : Z2 × Z2) (h : QZ25.posZB (zsub y.1 x.1) (zsub y.2 x.2) = false) : ¬ QZ16.r2.le (zr2.h x) (zr2.h y) := fun hl => by
  have hl' : Pos QOF.qOF (eadd (ofCR QOF.qOF) (zr2.h y) (eneg (ofCR QOF.qOF) (zr2.h x))) := hl
  rw [sub_h, zr2_h] at hl'
  exact QZ25.npos_z QOF.qOF q_one_ne h hl'

/-- the two numbers of the measurement that showed the need: 6·√2 against 6, and 7·√2 against 9 and 10 -/
example : ¬ QZ16.r2.le (zr2.h ((0, 0), (6, 0))) (zr2.h ((6, 0), (0, 0))) := not_le_z _ _ (by decide)
example : ¬ QZ16.r2.le (zr2.h ((0, 0), (7, 0))) (zr2.h ((9, 0), (0, 0))) := not_le_z _ _ (by decide)
example : QZ16.r2.le (zr2.h ((0, 0), (7, 0))) (zr2.h ((10, 0), (0, 0))) := le_z _ _ (by decide)
example : ¬ QZ16.r2.le (zr2.h ((0, 0), (707106781, 0))) (zr2.h ((999999999, 0), (0, 0))) := not_le_z _ _ (by decide)

end QZ25.R2

#print axioms QZ25.zi_le
#print axioms QZ25.zi_le_rev
#print axioms QZ25.pos_z
#print axioms QZ25.npos_z
#print axioms QZ25.h_pair
#print axioms QZ25.R2.zr2_h
#print axioms QZ25.R2.le_z
#print axioms QZ25.R2.not_le_z
