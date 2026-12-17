import ZExp

/-!
# ZExpDeriv — exp′ = exp on [0,1], as reals. Zero axioms.

The curator's «закрываем дыры» (2026-12-16 23:21), the queue after VR's sum, product and chain rules. ZExp already has
`exp` on VR's continuum and its exact per-index slope `E_slope`; it did not have exp's derivative in VR's sense.
VR's `HasDeriv` is for rational-valued acts and exp of a rational is a real, so the statement is the real one, in the
form of VR's FTC (`RealsFTC`): `rle` between reals, for rationals `x ≤ y` in [0,1].

* `exp_deriv_lo` — `(exp x − ε_k)(y − x) ≤ exp y − exp x` for EVERY `x ≤ y` in [0,1] (no step condition): from
  `E_slope` once `t_n(1) ≤ ε_k` (`tm_small`).
* `exp_deriv` — `∃ B, ∀ k, y − x ≤ ε_{k+B}`: also `exp y − exp x ≤ (exp x + ε_k)(y − x)`; `2^B` above the partial
  sums of e (`S_bounded`), so `exp y − exp x ≤ (y − x)·2^B ≤ ε_k`.

Prediction frozen before this file: ZTL `dilemmas/girard_ztl.PREDICTION.md`, addendum 23 (commit 1968ac7).
Not claimed: negative arguments or [−R, R] (the same proof with R, not done here); exp as a UCFun; exp′ = exp for
`rexpR` of a real argument.
Sabotage, measured: (a) the modulus `δ k = k` (no B) is refused (no certificate for `exp y ≤ exp x + ε_k`) — a refusal,
not a disproof; the disproof is the prediction's arithmetic: near x = 1 the term e·(y−x)²/2 exceeds ε_k·(y−x) at
y − x = ε_k. (b) the derivative 1 in place of exp x is refused (no certificate).
-/

namespace ZExpDeriv

open VR VR.Numbers ZExp

/-- `x ∈ [0,1]` — the same definition as VR's `RealsIVT.inUnit` (not imported: ZTL builds VR from its own copy). -/
def inUnit (x : QExpr) : Prop := qle qzero x ∧ qle x qone

theorem unit_close {x : QExpr} (hx : inUnit x) : qclose x qzero qone := by
  obtain ⟨h1, h2⟩ := hx
  have := qle_of_qlt qone_pos
  unfold qclose qsub; exact ⟨by rat_linarith, by rat_linarith⟩

/-- The lower bound, at every step size. -/
theorem exp_deriv_lo (k : Nat) {x y : QExpr} (hx : inUnit x) (hy : inUnit y) (hxy : qle x y) :
    rle (rmul (radd (rexp x) (rofQ (qneg (qeps k)))) (rofQ (qsub y x))) (radd (rexp y) (rneg (rexp x))) := by
  have o0 : qle qzero qone := qle_of_qlt qone_pos
  obtain ⟨K, hg⟩ := good_exists qone
  obtain ⟨N, _, hN⟩ := tm_small o0 hg k
  intro j
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero N)
  | succ m =>
    have hm : N ≤ m := Nat.le_of_succ_le_succ hn
    change qle (qsub (qmul (qadd (eseq x (m + 1)) (qneg (qeps k))) (qsub y x))
      (qadd (eseq y (m + 1)) (qneg (eseq x (m + 1))))) (qeps j)
    obtain ⟨s1, _⟩ := E_slope hxy (unit_close hx) (unit_close hy) m
    have ht := hN m hm
    have t0 := tm_nonneg o0 m
    have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
    have m1 := scale (show qle (qadd (eseq x (m + 1)) (qneg (qeps k))) (qsub (eseq x (m + 1)) (tm qone m)) by
      unfold qsub; rat_linarith) d0
    have i1 : qEq (qmul (qsub (eseq x (m + 1)) (tm qone m)) (qsub y x))
        (qmul (qsub y x) (qsub (eseq x (m + 1)) (tm qone m))) := by rat_ring
    have ej := qeps_nonneg j
    unfold qsub at *
    rat_linarith

/-- **exp′ = exp on [0,1]**, as reals, with the modulus `δ k = k + B`. -/
theorem exp_deriv : ∃ B : Nat, ∀ k x y, inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (k + B)) →
    rle (rmul (radd (rexp x) (rofQ (qneg (qeps k)))) (rofQ (qsub y x))) (radd (rexp y) (rneg (rexp x))) ∧
    rle (radd (rexp y) (rneg (rexp x))) (rmul (radd (rexp x) (rofQ (qeps k))) (rofQ (qsub y x))) := by
  have o0 : qle qzero qone := qle_of_qlt qone_pos
  obtain ⟨H, hH⟩ := S_bounded o0
  obtain ⟨B, hB, _⟩ := qexpr_bound H
  refine ⟨B, fun k x y hx hy hxy hd => ⟨exp_deriv_lo k hx hy hxy, fun j => ⟨1, fun n hn => ?_⟩⟩⟩
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ m =>
    change qle (qsub (qadd (eseq y (m + 1)) (qneg (eseq x (m + 1))))
      (qmul (qadd (eseq x (m + 1)) (qeps k)) (qsub y x))) (qeps j)
    obtain ⟨_, s2⟩ := E_slope hxy (unit_close hx) (unit_close hy) m
    have d0 : qle qzero (qsub y x) := by unfold qsub; rat_linarith
    have ey := E_le_SR (unit_close hy) m
    have hy0 := E_nonneg y m
    have hP : qle (eseq y (m + 1)) (qofInt (pow2 B)) := by
      have := hH (m + 1); unfold qsub at hB; rat_linarith
    have p0 : qle qzero (qofInt (pow2 B)) := qle_trans hy0 hP
    -- exp y − exp x ≤ (y − x)·2^B ≤ ε_{k+B}·2^B = ε_k
    have m1 := scale_l hP d0
    have m2 := scale hd p0
    have i1 : qEq (qmul (qeps (k + B)) (qofInt (pow2 B))) (qmul (qofInt (pow2 B)) (qeps (k + B))) := by rat_ring
    have e := qpow2_mul_eps B k
    have hEy : qle (eseq y (m + 1)) (qadd (eseq x (m + 1)) (qeps k)) := by unfold qsub at *; rat_linarith
    have m3 := scale_l hEy d0
    have i2 : qEq (qmul (qadd (eseq x (m + 1)) (qeps k)) (qsub y x))
        (qmul (qsub y x) (qadd (eseq x (m + 1)) (qeps k))) := by rat_ring
    have ej := qeps_nonneg j
    unfold qsub at *
    rat_linarith

end ZExpDeriv

#print axioms ZExpDeriv.unit_close
#print axioms ZExpDeriv.exp_deriv_lo
#print axioms ZExpDeriv.exp_deriv
