import Sqrt3

/-!
# Sqrt5 — √5 is not a fraction: over the canonical rationals `QOF.QC`, x·x = 5·(y·y) forces y = 0. Zero axioms.
Written with AI (Logik2), 2026-11-29: the premise of Q(√5) (QZ19 with d = 5) — KCBS's √5 and Hardy's optimum
(5√5 − 11)/2 need it.

Part 1, the descent on `Nat` (`desc5`: m·m = 5·(n·n) → n = 0): the residue mod 5 by recursion (`r5`, five values;
`Nat.mod` carries `propext`, as do `omega`, `Nat.mul_assoc` and `Nat.right_distrib` in 4.29.1 — MEASURED 2026-11-28,
so `Sqrt3.massoc` is reused); squares mod 5 are 0, 1, 4, so a square is 0 mod 5 only if its root is. Part 2, the bridge:
as in `Sqrt2.no_sqrt2` / `Sqrt3.no_sqrt3`, with 1 + 1 + 1 + 1 + 1.
-/

namespace Sqrt5
open Sqrt2

/-- a residue mod 5 -/
inductive R5 | r0 | r1 | r2 | r3 | r4

def nx : R5 → R5
  | .r0 => .r1 | .r1 => .r2 | .r2 => .r3 | .r3 => .r4 | .r4 => .r0
def add5 : R5 → R5 → R5
  | .r0, y => y | .r1, y => nx y | .r2, y => nx (nx y) | .r3, y => nx (nx (nx y)) | .r4, y => nx (nx (nx (nx y)))
def mul5 : R5 → R5 → R5
  | .r0, _ => .r0 | .r1, y => y | .r2, y => add5 y y | .r3, y => add5 y (add5 y y) | .r4, y => add5 y (add5 y (add5 y y))

/-- the residue mod 5, by recursion -/
def r5 : Nat → R5
  | 0 => .r0
  | n + 1 => nx (r5 n)

theorem add5_nx : ∀ x y : R5, add5 x (nx y) = nx (add5 x y) := by
  intro x y; cases x <;> cases y <;> rfl
theorem mul5_nx : ∀ x y : R5, add5 (mul5 x y) x = mul5 x (nx y) := by
  intro x y; cases x <;> cases y <;> rfl
theorem add5_z : ∀ x : R5, add5 x .r0 = x := by
  intro x; cases x <;> rfl
theorem mul5_z : ∀ x : R5, mul5 x .r0 = .r0 := by
  intro x; cases x <;> rfl
/-- squares mod 5 are 0, 1, 4: a square is 0 only if its root is -/
theorem sq5 : ∀ x : R5, mul5 x x = .r0 → x = .r0 := by
  intro x h; cases x with
  | r0 => rfl
  | r1 => exact R5.noConfusion h
  | r2 => exact R5.noConfusion h
  | r3 => exact R5.noConfusion h
  | r4 => exact R5.noConfusion h

theorem r5_add (a : Nat) : ∀ b, r5 (a + b) = add5 (r5 a) (r5 b)
  | 0 => (add5_z _).symm
  | b + 1 => by
    show nx (r5 (a + b)) = add5 (r5 a) (nx (r5 b))
    rw [r5_add a b, add5_nx]

theorem r5_mul (a : Nat) : ∀ b, r5 (a * b) = mul5 (r5 a) (r5 b)
  | 0 => (mul5_z _).symm
  | b + 1 => by
    show r5 (a * b + a) = mul5 (r5 a) (nx (r5 b))
    rw [r5_add, r5_mul a b, mul5_nx]

theorem r5_five (k : Nat) : r5 (5 * k) = .r0 := by
  rw [r5_mul]; rfl

/-- a number that is 0 mod 5 is 5·c (the other classes are not needed) -/
theorem fifths : ∀ m : Nat, (r5 m = .r0 → ∃ c, m = 5 * c) ∧ (r5 m = .r1 → ∃ c, m = 5 * c + 1) ∧
    (r5 m = .r2 → ∃ c, m = 5 * c + 2) ∧ (r5 m = .r3 → ∃ c, m = 5 * c + 3) ∧ (r5 m = .r4 → ∃ c, m = 5 * c + 4)
  | 0 => ⟨fun _ => ⟨0, rfl⟩, fun h => R5.noConfusion h, fun h => R5.noConfusion h, fun h => R5.noConfusion h,
      fun h => R5.noConfusion h⟩
  | m + 1 => by
    have ih := fifths m
    have hs : r5 (m + 1) = nx (r5 m) := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hm : r5 m = .r4 := by
        rw [hs] at h; revert h; cases r5 m <;> intro h <;> first | rfl | exact R5.noConfusion h
      obtain ⟨c, hc⟩ := ih.2.2.2.2 hm
      exact ⟨c + 1, by rw [hc]; rfl⟩
    · have hm : r5 m = .r0 := by
        rw [hs] at h; revert h; cases r5 m <;> intro h <;> first | rfl | exact R5.noConfusion h
      obtain ⟨c, hc⟩ := ih.1 hm
      exact ⟨c, by rw [hc]⟩
    · have hm : r5 m = .r1 := by
        rw [hs] at h; revert h; cases r5 m <;> intro h <;> first | rfl | exact R5.noConfusion h
      obtain ⟨c, hc⟩ := ih.2.1 hm
      exact ⟨c, by rw [hc]⟩
    · have hm : r5 m = .r2 := by
        rw [hs] at h; revert h; cases r5 m <;> intro h <;> first | rfl | exact R5.noConfusion h
      obtain ⟨c, hc⟩ := ih.2.2.1 hm
      exact ⟨c, by rw [hc]⟩
    · have hm : r5 m = .r3 := by
        rw [hs] at h; revert h; cases r5 m <;> intro h <;> first | rfl | exact R5.noConfusion h
      obtain ⟨c, hc⟩ := ih.2.2.2.1 hm
      exact ⟨c, by rw [hc]⟩

/-- if m·m is a multiple of 5, so is m -/
theorem root5 {m k : Nat} (h : m * m = 5 * k) : ∃ c, m = 5 * c := by
  have e := congrArg r5 h
  rw [r5_mul, r5_five] at e
  exact (fifths m).1 (sq5 _ e)

theorem sq_five (c : Nat) : (5 * c) * (5 * c) = 5 * (5 * (c * c)) :=
  (Sqrt3.massoc 5 c (5 * c)).trans (congrArg (5 * ·)
    (((Sqrt3.massoc c 5 c).symm.trans (congrArg (· * c) (Nat.mul_comm c 5))).trans (Sqrt3.massoc 5 c c)))

theorem five_cancel {x y : Nat} (h : 5 * x = 5 * y) : x = y := Nat.eq_of_mul_eq_mul_left (by decide) h

theorem lt_five (d : Nat) : d + 1 < 5 * (d + 1) :=
  Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le
    (Nat.le_mul_of_pos_left d (by decide : 0 < 5))))))

/-- THE DESCENT: m·m = 5·(n·n) forces n = 0 (no axioms). -/
theorem desc5 (n : Nat) : ∀ m : Nat, m * m = 5 * (n * n) → n = 0 :=
  Nat.strongRecOn (motive := fun n => ∀ m : Nat, m * m = 5 * (n * n) → n = 0) n (fun n ih m h => by
    obtain ⟨c, hc⟩ := root5 h
    subst hc
    rw [sq_five] at h
    have h2 : 5 * (c * c) = n * n := five_cancel h
    obtain ⟨d, hd⟩ := root5 h2.symm
    subst hd
    cases d with
    | zero => rfl
    | succ d =>
      rw [sq_five] at h2
      have h3 : c * c = 5 * ((d + 1) * (d + 1)) := five_cancel h2
      have := ih (d + 1) (lt_five d) c h3
      exact Nat.noConfusion this)

/-! ## Part 2: from the canonical rationals to the descent -/

open VR VR.Numbers ZExp QOF

theorem qN_five : qEq (qN 5) (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) :=
  qEq_trans (qN_add 4 1) (qadd_respects (qEq_trans (qN_add 3 1) (qadd_respects (qEq_trans (qN_add 2 1)
    (qadd_respects (qEq_trans (qN_add 1 1) (qadd_respects qN_one qN_one)) qN_one)) qN_one)) qN_one)

/-- THE THEOREM: no canonical rational squares to five times a nonzero square — √5 is not in `QC`. -/
theorem no_sqrt5 : ∀ x y : QOF.QC,
    qOF.mul x x = qOF.mul (qOF.add (qOF.add (qOF.add (qOF.add qOF.one qOF.one) qOF.one) qOF.one) qOF.one) (qOF.mul y y) →
    y = qOF.zero := by
  intro x y h
  obtain ⟨⟨dx, kx, sx⟩, hx⟩ := rep x
  obtain ⟨⟨dy, ky, sy⟩, hy⟩ := rep y
  -- the equation on pre-rationals
  have two : qEq (mk' (qadd (mk' qone).1 (mk' qone).1)).1 (qadd qone qone) :=
    qEq_trans (valC _) (qadd_respects (valC qone) (valC qone))
  have three : qEq (mk' (qadd (mk' (qadd (mk' qone).1 (mk' qone).1)).1 (mk' qone).1)).1 (qadd (qadd qone qone) qone) :=
    qEq_trans (valC _) (qadd_respects two (valC qone))
  have four : qEq (mk' (qadd (mk' (qadd (mk' (qadd (mk' qone).1 (mk' qone).1)).1 (mk' qone).1)).1 (mk' qone).1)).1
      (qadd (qadd (qadd qone qone) qone) qone) :=
    qEq_trans (valC _) (qadd_respects three (valC qone))
  have five : qEq (mk' (qadd (mk' (qadd (mk' (qadd (mk' (qadd (mk' qone).1 (mk' qone).1)).1 (mk' qone).1)).1 (mk' qone).1)).1
      (mk' qone).1)).1 (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) :=
    qEq_trans (valC _) (qadd_respects four (valC qone))
  have H : qEq (qmul x.1 x.1) (qmul (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) (qmul y.1 y.1)) :=
    qEq_trans (qEq_symm (valC _)) (qEq_trans (valE h) (qEq_trans (valC _) (qmul_respects five (valC _))))
  rw [hx, hy] at H
  have cx := toQ_cross (dx, kx, sx)
  have cy := toQ_cross (dy, ky, sy)
  generalize toQ (dx, kx, sx) = X at H cx
  generalize toQ (dy, ky, sy) = Y at H cy
  have sx2 := sgq_sq sx (qN kx)
  have sy2 := sgq_sq sy (qN ky)
  generalize sgq sx (qN kx) = SX at cx sx2
  generalize sgq sy (qN ky) = SY at cy sy2
  -- (X·B)² (D²) = 3 (Y·D)² (B²)  ⇒  A²D² = 3·C²B², with A = kx, B = dx+1, C = ky, D = dy+1 (as n/1)
  have k1 : qEq (qmul (qmul (qmul X (qN (dx + 1))) (qmul X (qN (dx + 1)))) (qmul (qN (dy + 1)) (qN (dy + 1))))
      (qmul (qmul X X) (qmul (qmul (qN (dx + 1)) (qN (dx + 1))) (qmul (qN (dy + 1)) (qN (dy + 1))))) := by q_ring
  have k2 : qEq (qmul (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) (qmul (qmul (qmul Y (qN (dy + 1))) (qmul Y (qN (dy + 1)))) (qmul (qN (dx + 1)) (qN (dx + 1)))))
      (qmul (qmul (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) (qmul Y Y)) (qmul (qmul (qN (dx + 1)) (qN (dx + 1))) (qmul (qN (dy + 1)) (qN (dy + 1))))) := by q_ring
  have L : qEq (qmul (qmul (qN kx) (qN kx)) (qmul (qN (dy + 1)) (qN (dy + 1))))
      (qmul (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) (qmul (qmul (qN ky) (qN ky)) (qmul (qN (dx + 1)) (qN (dx + 1))))) := by
    refine qEq_trans (qmul_respects (qEq_symm sx2) (qEq_refl _)) ?_
    refine qEq_trans (qmul_respects (qmul_respects (qEq_symm cx) (qEq_symm cx)) (qEq_refl _)) ?_
    refine qEq_trans k1 ?_
    refine qEq_trans (qmul_respects H (qEq_refl _)) ?_
    refine qEq_trans (qEq_symm k2) ?_
    refine qEq_trans (qmul_respects (qEq_refl _) (qmul_respects (qmul_respects cy cy) (qEq_refl _))) ?_
    exact qmul_respects (qEq_refl _) (qmul_respects sy2 (qEq_refl _))
  -- read back into Nat: m = kx·(dy+1), n = ky·(dx+1), m·m = 3·(n·n)
  have em : qEq (qN ((kx * (dy + 1)) * (kx * (dy + 1)))) (qmul (qmul (qN kx) (qN kx)) (qmul (qN (dy + 1)) (qN (dy + 1)))) := by
    refine qEq_trans (qN_mul _ _) ?_
    refine qEq_trans (qmul_respects (qN_mul _ _) (qN_mul _ _)) ?_
    q_ring
  have en : qEq (qN (5 * ((ky * (dx + 1)) * (ky * (dx + 1)))))
      (qmul (qadd (qadd (qadd (qadd qone qone) qone) qone) qone) (qmul (qmul (qN ky) (qN ky)) (qmul (qN (dx + 1)) (qN (dx + 1))))) := by
    refine qEq_trans (qN_mul _ _) ?_
    refine qEq_trans (qmul_respects qN_five (qEq_trans (qN_mul _ _) (qmul_respects (qN_mul _ _) (qN_mul _ _)))) ?_
    q_ring
  have nat_eq := qN_inj (qEq_trans em (qEq_trans L (qEq_symm en)))
  have n0 := desc5 (ky * (dx + 1)) (kx * (dy + 1)) nat_eq
  have ky0 : ky = 0 := mul_succ_zero n0
  subst ky0
  have hy0 : qEq y.1 qzero := by
    rw [hy]
    exact (qEq_zero_iff _).mpr (by cases sy <;> exact intEq_refl _)
  exact eqC (qEq_trans hy0 (qEq_symm (valC qzero)))

end Sqrt5

#print axioms Sqrt5.desc5
#print axioms Sqrt5.no_sqrt5
