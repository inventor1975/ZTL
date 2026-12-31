import ZNet
import ZRound
import QZ15

/-!
# ZFine — Fine's theorem in correlator form, read in ZTL: CHSH is exactly the boundary of "classically true". Zero axioms.

(2026-11-30, the curator: «Давай Файна, словами сначала» → «Да, делай». Written with AI, Logik2. Word form:
QZ/THEOREMS-WORDFIRST.md T5; the measurement of 28.11: QZ/calib/fine_check.py; the formula: QZ/calib/fine_formula.py.)

Two players, two ±1 questions each; a box is the four correlators E(x,y). A STABLE READING (ZTL's one value per atom,
the hidden-variable assignment) answers every question in advance: its box is c(x,y) = A_x·B_y. A MIXTURE of stable
readings is a list of (weight, reading) with non-negative weights.

THE PICTURE. The 16 readings give only 8 boxes: ±h_k for the four rows of the Hadamard matrix (h1 ++++, h2 ++−−,
h3 +−+−, h4 +−−+), mutually orthogonal. With d_k = <E, h_k> (the coordinates d1..d4 below):

  `local_iff_mixture`   E is 1/8 of a mixture of total weight 8  ⟺  Local E: |d1| + |d2| + |d3| + |d4| ≤ 4
     (⇐) `mixture_of_local`: the weights are a FORMULA — |d_k| + d_k on h_k, |d_k| − d_k on −h_k, and the rest
         4 − Σ|d_k| on h1 and on −h1 — no search;
     (⇒) `local_of_mixture`: every stable reading has Σ|d_k| = 4 (it lies on one axis), |·| is subadditive.
  `local_iff_chsh`      Local E  ⟺  |E(x,y)| ≤ 1 for all four  ∧  the eight CHSH inequalities (each ≤ 2)
     through the 16 sign combinations Σ s_k d_k ≤ 4, which are exactly 4·(±E(x,y)) ≤ 4 and 2·(±CHSH) ≤ 4.

For EVERY ordered field of the kernel (`ZNet.OF`). The mixture is stated with total weight 8 (8·E), so that no division
is needed. NOT CLAIMED HERE: Fine's full theorem with marginals (here the correlator form, the form of the QZ judge's
layer for averages; the full theorem is ZFineFull.lean); novelty — the mathematics is Fine's (1982) and the cross-polytope picture is known; what is ours is the
reading (the mixture of STABLE readings = ZTL's "classically true") and the proof on the empty axiom list.
-/

namespace ZFine
open ZNet

variable {α : Type}

/-- a box: the four correlators E(0,0) E(0,1) E(1,0) E(1,1) -/
structure Box (α : Type) where
  e00 : α
  e01 : α
  e10 : α
  e11 : α

/-- a stable reading: one answer per question, true = +1 -/
structure Reading where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool

section Ring
variable (R : VR.CSR.CR α)
theorem dv_TTTT_1 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one R.one)) (R.add (R.mul R.one R.one) (R.mul R.one R.one))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_TTTT_2 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one R.one)) (R.add (R.neg (R.mul R.one R.one)) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_TTTT_3 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one))) (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_TTTT_4 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one))) (R.add (R.neg (R.mul R.one R.one)) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_TTTF_1 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one))) (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_TTTF_2 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one))) (R.add (R.neg (R.mul R.one R.one)) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TTTF_3 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one))))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_TTTF_4 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.neg (R.mul R.one R.one)) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_TTFT_1 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one)) (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_TTFT_2 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one)) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_TTFT_3 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one))) (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one)))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_TTFT_4 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_TTFF_1 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one))) (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one)))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_TTFF_2 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TTFF_3 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TTFF_4 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_TFTT_1 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one R.one)) (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_TFTT_2 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one R.one)) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.neg (R.mul (R.neg R.one) R.one)))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_TFTT_3 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one))) (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_TFTT_4 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_TFTF_1 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_TFTF_2 : R.r (R.add (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TFTF_3 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TFTF_4 : R.r (R.add (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_TFFT_1 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one)) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_TFFT_2 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one)) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_TFFT_3 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_TFFT_4 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.mul (R.neg R.one) R.one))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_TFFF_1 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_TFFF_2 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_TFFF_3 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_TFFF_4 : R.r (R.add (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one)))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FTTT_1 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one)) (R.add (R.mul R.one R.one) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_FTTT_2 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one)) (R.add (R.neg (R.mul R.one R.one)) (R.neg (R.mul R.one R.one)))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_FTTT_3 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.mul R.one R.one) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_FTTT_4 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.neg (R.mul R.one R.one)) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_FTTF_1 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul R.one R.one) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FTTF_2 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.neg (R.mul R.one R.one)) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FTTF_3 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.mul R.one R.one) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FTTF_4 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.neg (R.mul R.one R.one)) (R.mul R.one (R.neg R.one)))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_FTFT_1 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one)) (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one R.one))) R.zero := by cr_ring R
theorem dv_FTFT_2 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one)) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_FTFT_3 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one R.one)))) R.zero := by cr_ring R
theorem dv_FTFT_4 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.mul R.one R.one))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_FTFF_1 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul R.one (R.neg R.one)) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FTFF_2 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.neg (R.mul R.one (R.neg R.one))))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_FTFF_3 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.one (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FTFF_4 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.neg (R.mul R.one (R.neg R.one))) (R.mul R.one (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FFTT_1 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_FFTT_2 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) R.one)) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_FFTT_3 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_FFTT_4 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_FFTF_1 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FFTF_2 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FFTF_3 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) (R.neg (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem dv_FFTF_4 : R.r (R.add (R.add (R.mul (R.neg R.one) R.one) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.neg (R.mul (R.neg R.one) R.one)) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dv_FFFT_1 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_FFFT_2 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) R.one)) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.neg (R.mul (R.neg R.one) R.one)))) R.zero := by cr_ring R
theorem dv_FFFT_3 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one)))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_FFFT_4 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) R.one))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.mul (R.neg R.one) R.one))) R.zero := by cr_ring R
theorem dv_FFFF_1 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dv_FFFF_2 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FFFF_3 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one))))) R.zero := by cr_ring R
theorem dv_FFFF_4 : R.r (R.add (R.add (R.mul (R.neg R.one) (R.neg R.one)) (R.neg (R.mul (R.neg R.one) (R.neg R.one)))) (R.add (R.neg (R.mul (R.neg R.one) (R.neg R.one))) (R.mul (R.neg R.one) (R.neg R.one)))) R.zero := by cr_ring R
theorem dlin_1 (w c00 c01 c10 c11 x00 x01 x10 x11 : α) : R.r (R.add (R.add (R.add (R.mul w c00) x00) (R.add (R.mul w c01) x01)) (R.add (R.add (R.mul w c10) x10) (R.add (R.mul w c11) x11))) (R.add (R.mul w (R.add (R.add c00 c01) (R.add c10 c11))) (R.add (R.add x00 x01) (R.add x10 x11))) := by cr_ring R
theorem dlin_2 (w c00 c01 c10 c11 x00 x01 x10 x11 : α) : R.r (R.add (R.add (R.add (R.mul w c00) x00) (R.add (R.mul w c01) x01)) (R.add (R.neg (R.add (R.mul w c10) x10)) (R.neg (R.add (R.mul w c11) x11)))) (R.add (R.mul w (R.add (R.add c00 c01) (R.add (R.neg c10) (R.neg c11)))) (R.add (R.add x00 x01) (R.add (R.neg x10) (R.neg x11)))) := by cr_ring R
theorem dlin_3 (w c00 c01 c10 c11 x00 x01 x10 x11 : α) : R.r (R.add (R.add (R.add (R.mul w c00) x00) (R.neg (R.add (R.mul w c01) x01))) (R.add (R.add (R.mul w c10) x10) (R.neg (R.add (R.mul w c11) x11)))) (R.add (R.mul w (R.add (R.add c00 (R.neg c01)) (R.add c10 (R.neg c11)))) (R.add (R.add x00 (R.neg x01)) (R.add x10 (R.neg x11)))) := by cr_ring R
theorem dlin_4 (w c00 c01 c10 c11 x00 x01 x10 x11 : α) : R.r (R.add (R.add (R.add (R.mul w c00) x00) (R.neg (R.add (R.mul w c01) x01))) (R.add (R.neg (R.add (R.mul w c10) x10)) (R.add (R.mul w c11) x11))) (R.add (R.mul w (R.add (R.add c00 (R.neg c01)) (R.add (R.neg c10) c11))) (R.add (R.add x00 (R.neg x01)) (R.add (R.neg x10) x11))) := by cr_ring R
theorem wtot (e00 e01 e10 e11 p1 p2 p3 p4 : α) : R.r (R.add (R.add p1 (R.add (R.add e00 e01) (R.add e10 e11))) (R.add (R.add p1 (R.neg (R.add (R.add e00 e01) (R.add e10 e11)))) (R.add (R.add p2 (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) (R.add (R.add p2 (R.neg (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.add p3 (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.add (R.add p3 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11))))) (R.add (R.add p4 (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) (R.add (R.add p4 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11)))) (R.add (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.add (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) R.zero)))))))))) (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) := by cr_ring R
theorem wmix00 (e00 e01 e10 e11 p1 p2 p3 p4 : α) : R.r (R.add (R.mul (R.add p1 (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one R.one)) (R.add (R.mul (R.add p1 (R.neg (R.add (R.add e00 e01) (R.add e10 e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) (R.mul R.one R.one)) (R.add (R.mul (R.add p2 (R.neg (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p3 (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one R.one)) (R.add (R.mul (R.add p3 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11))))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p4 (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) (R.mul R.one R.one)) (R.add (R.mul (R.add p4 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul R.one R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul (R.neg R.one) R.one)) R.zero)))))))))) (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) e00) := by cr_ring R
theorem wmix01 (e00 e01 e10 e11 p1 p2 p3 p4 : α) : R.r (R.add (R.mul (R.add p1 (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one R.one)) (R.add (R.mul (R.add p1 (R.neg (R.add (R.add e00 e01) (R.add e10 e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) (R.mul R.one R.one)) (R.add (R.mul (R.add p2 (R.neg (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p3 (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.add p3 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11))))) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.add p4 (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.add p4 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11)))) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul R.one R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul (R.neg R.one) R.one)) R.zero)))))))))) (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) e01) := by cr_ring R
theorem wmix10 (e00 e01 e10 e11 p1 p2 p3 p4 : α) : R.r (R.add (R.mul (R.add p1 (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one R.one)) (R.add (R.mul (R.add p1 (R.neg (R.add (R.add e00 e01) (R.add e10 e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.neg (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.mul R.one R.one)) (R.add (R.mul (R.add p3 (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one R.one)) (R.add (R.mul (R.add p3 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11))))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p4 (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p4 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11)))) (R.mul R.one R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul R.one R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul (R.neg R.one) R.one)) R.zero)))))))))) (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) e10) := by cr_ring R
theorem wmix11 (e00 e01 e10 e11 p1 p2 p3 p4 : α) : R.r (R.add (R.mul (R.add p1 (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one R.one)) (R.add (R.mul (R.add p1 (R.neg (R.add (R.add e00 e01) (R.add e10 e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) (R.mul (R.neg R.one) R.one)) (R.add (R.mul (R.add p2 (R.neg (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.mul R.one R.one)) (R.add (R.mul (R.add p3 (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.add p3 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11))))) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.add p4 (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) (R.mul (R.neg R.one) (R.neg R.one))) (R.add (R.mul (R.add p4 (R.neg (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11)))) (R.mul R.one (R.neg R.one))) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul R.one R.one)) (R.add (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg (R.add (R.add p1 p2) (R.add p3 p4)))) (R.mul (R.neg R.one) R.one)) R.zero)))))))))) (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) e11) := by cr_ring R
theorem s16_TTTT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) e00) := by cr_ring R
theorem s16_TTTF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add e00 e01) (R.add e10 (R.neg e11)))) := by cr_ring R
theorem s16_TTFT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) e11))) := by cr_ring R
theorem s16_TTFF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) e01) := by cr_ring R
theorem s16_TFTT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 e11))) := by cr_ring R
theorem s16_TFTF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) e10) := by cr_ring R
theorem s16_TFFT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) e11) := by cr_ring R
theorem s16_TFFF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul R.one (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add (R.neg e00) e01) (R.add e10 e11))) := by cr_ring R
theorem s16_FTTT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) (R.neg e11)))) := by cr_ring R
theorem s16_FTTF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg e11)) := by cr_ring R
theorem s16_FTFT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg e10)) := by cr_ring R
theorem s16_FTFF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul R.one (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add (R.neg e00) e01) (R.add (R.neg e10) (R.neg e11)))) := by cr_ring R
theorem s16_FFTT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg e01)) := by cr_ring R
theorem s16_FFTF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add (R.neg e00) (R.neg e01)) (R.add e10 (R.neg e11)))) := by cr_ring R
theorem s16_FFFT (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul R.one (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add R.one R.one) (R.add (R.add (R.neg e00) (R.neg e01)) (R.add (R.neg e10) e11))) := by cr_ring R
theorem s16_FFFF (e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add e10 e11))) (R.mul (R.neg R.one) (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11))))) (R.add (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) (R.mul (R.neg R.one) (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))))) (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.neg e00)) := by cr_ring R
theorem dzero_1 : R.r (R.add (R.add R.zero R.zero) (R.add R.zero R.zero)) R.zero := by cr_ring R
theorem dzero_2 : R.r (R.add (R.add R.zero R.zero) (R.add (R.neg R.zero) (R.neg R.zero))) R.zero := by cr_ring R
theorem dzero_3 : R.r (R.add (R.add R.zero (R.neg R.zero)) (R.add R.zero (R.neg R.zero))) R.zero := by cr_ring R
theorem dzero_4 : R.r (R.add (R.add R.zero (R.neg R.zero)) (R.add (R.neg R.zero) R.zero)) R.zero := by cr_ring R
theorem sum_1 (x : α) : R.r (R.add (R.add x R.zero) (R.add R.zero R.zero)) x := by cr_ring R
theorem sum_2 (x : α) : R.r (R.add (R.add R.zero x) (R.add R.zero R.zero)) x := by cr_ring R
theorem sum_3 (x : α) : R.r (R.add (R.add R.zero R.zero) (R.add x R.zero)) x := by cr_ring R
theorem sum_4 (x : α) : R.r (R.add (R.add R.zero R.zero) (R.add R.zero x)) x := by cr_ring R
theorem regroup (w a1 a2 a3 a4 b1 b2 b3 b4 : α) : R.r (R.add (R.add (R.add (R.mul w a1) b1) (R.add (R.mul w a2) b2)) (R.add (R.add (R.mul w a3) b3) (R.add (R.mul w a4) b4))) (R.add (R.mul w (R.add (R.add a1 a2) (R.add a3 a4))) (R.add (R.add b1 b2) (R.add b3 b4))) := by cr_ring R
theorem fourmix (w f t : α) : R.r (R.add (R.mul w f) (R.mul f t)) (R.mul f (R.add w t)) := by cr_ring R
theorem four_x (x : α) : R.r (R.mul (R.add (R.add R.one R.one) (R.add R.one R.one)) x) (R.add (R.add x x) (R.add x x)) := by cr_ring R
theorem two_x (x : α) : R.r (R.mul (R.add R.one R.one) x) (R.add x x) := by cr_ring R
theorem four_two : R.r (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one)) := by cr_ring R
theorem dscale_1 (c e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul c e00) (R.mul c e01)) (R.add (R.mul c e10) (R.mul c e11))) (R.mul c (R.add (R.add e00 e01) (R.add e10 e11))) := by cr_ring R
theorem dscale_2 (c e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul c e00) (R.mul c e01)) (R.add (R.neg (R.mul c e10)) (R.neg (R.mul c e11)))) (R.mul c (R.add (R.add e00 e01) (R.add (R.neg e10) (R.neg e11)))) := by cr_ring R
theorem dscale_3 (c e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul c e00) (R.neg (R.mul c e01))) (R.add (R.mul c e10) (R.neg (R.mul c e11)))) (R.mul c (R.add (R.add e00 (R.neg e01)) (R.add e10 (R.neg e11)))) := by cr_ring R
theorem dscale_4 (c e00 e01 e10 e11 : α) : R.r (R.add (R.add (R.mul c e00) (R.neg (R.mul c e01))) (R.add (R.neg (R.mul c e10)) (R.mul c e11))) (R.mul c (R.add (R.add e00 (R.neg e01)) (R.add (R.neg e10) e11))) := by cr_ring R
theorem sum4c (c a1 a2 a3 a4 : α) : R.r (R.add (R.add (R.mul c a1) (R.mul c a2)) (R.add (R.mul c a3) (R.mul c a4))) (R.mul c (R.add (R.add a1 a2) (R.add a3 a4))) := by cr_ring R
theorem eight_x (x : α) : R.r (R.mul (R.add (R.add (R.add R.one R.one) (R.add R.one R.one)) (R.add (R.add R.one R.one) (R.add R.one R.one))) x) (R.add (R.add (R.add x x) (R.add x x)) (R.add (R.add x x) (R.add x x))) := by cr_ring R
end Ring

variable (F : OF α)

/-- an answer as a number: true = +1, false = −1 -/
def sg : Bool → α
  | true => F.one
  | false => F.neg F.one

/-- the box of a stable reading: c(x,y) = A_x·B_y -/
def c00 (r : Reading) : α := F.mul (sg F r.a0) (sg F r.b0)
def c01 (r : Reading) : α := F.mul (sg F r.a0) (sg F r.b1)
def c10 (r : Reading) : α := F.mul (sg F r.a1) (sg F r.b0)
def c11 (r : Reading) : α := F.mul (sg F r.a1) (sg F r.b1)

def two : α := F.add F.one F.one
def four : α := F.add (F.add F.one F.one) (F.add F.one F.one)
def eight : α := F.add (four F) (four F)

/-- the coordinates along the Hadamard rows h1 ++++, h2 ++−−, h3 +−+−, h4 +−−+ -/
def d1 (e00 e01 e10 e11 : α) : α := F.add (F.add e00 e01) (F.add e10 e11)
def d2 (e00 e01 e10 e11 : α) : α := F.add (F.add e00 e01) (F.add (F.neg e10) (F.neg e11))
def d3 (e00 e01 e10 e11 : α) : α := F.add (F.add e00 (F.neg e01)) (F.add e10 (F.neg e11))
def d4 (e00 e01 e10 e11 : α) : α := F.add (F.add e00 (F.neg e01)) (F.add (F.neg e10) e11)

/-- |d1| + |d2| + |d3| + |d4| -/
def absSum (E : Box α) : α :=
  F.add (F.add (F.abs (d1 F E.e00 E.e01 E.e10 E.e11)) (F.abs (d2 F E.e00 E.e01 E.e10 E.e11)))
        (F.add (F.abs (d3 F E.e00 E.e01 E.e10 E.e11)) (F.abs (d4 F E.e00 E.e01 E.e10 E.e11)))

/-- LOCAL: inside the cross-polytope of the eight stable boxes -/
def Local (E : Box α) : Prop := F.le (absSum F E) (four F)

/-- a coordinate of a mixture: Σ weight · c(reading) -/
def mixc (c : Reading → α) : List (α × Reading) → α
  | [] => F.zero
  | (w, r) :: m => F.add (F.mul w (c r)) (mixc c m)

def tot : List (α × Reading) → α
  | [] => F.zero
  | (w, _) :: m => F.add w (tot m)

def NonNeg : List (α × Reading) → Prop
  | [] => True
  | (w, _) :: m => F.le F.zero w ∧ NonNeg m

/-- the box of a mixture -/
def mix (m : List (α × Reading)) : Box α := ⟨mixc F (c00 F) m, mixc F (c01 F) m, mixc F (c10 F) m, mixc F (c11 F) m⟩

/-- the box of one stable reading -/
def corrBox (r : Reading) : Box α := ⟨c00 F r, c01 F r, c10 F r, c11 F r⟩

/-! ### small facts of the order -/

theorem zero_le_one : F.le F.zero F.one := by
  have h := F.sq_nonneg F.one
  rw [F.mul_one] at h
  exact h

theorem zero_le_two : F.le F.zero (two F) := by
  have h := F.add_le_add (zero_le_one F) (zero_le_one F)
  rw [F.add_zero] at h
  exact h

theorem zero_le_four : F.le F.zero (four F) := by
  have h := F.add_le_add (zero_le_two F) (zero_le_two F)
  rw [F.add_zero] at h
  exact h

theorem abs_four : F.abs (four F) = four F := F.abs_of_nonneg (zero_le_four F)

theorem abs_nfour : F.abs (F.neg (four F)) = four F := by
  rw [F.abs_neg]
  exact abs_four F

theorem neg_le_abs (x : α) : F.le (F.neg x) (F.abs x) := by
  have h := ZRound.le_abs F (F.neg x)
  rw [F.abs_neg] at h
  exact h

theorem add_abs_nonneg (x : α) : F.le F.zero (F.add (F.abs x) x) := by
  have h := F.add_le_add (neg_le_abs F x) (F.le_refl x)
  rw [F.add_comm (F.neg x) x, F.add_neg] at h
  exact h

theorem sub_abs_nonneg (x : α) : F.le F.zero (F.add (F.abs x) (F.neg x)) := by
  have h := F.add_le_add (ZRound.le_abs F x) (F.le_refl (F.neg x))
  rw [F.add_neg] at h
  exact h

theorem one_mul' (x : α) : F.mul F.one x = x := by rw [F.mul_comm, F.mul_one]

theorem negone_mul (x : α) : F.mul (F.neg F.one) x = F.neg x := by rw [F.neg_mul, one_mul' F]

theorem sg_le_abs (s : Bool) (x : α) : F.le (F.mul (sg F s) x) (F.abs x) := by
  cases s
  · show F.le (F.mul (F.neg F.one) x) (F.abs x)
    rw [negone_mul F]
    exact neg_le_abs F x
  · show F.le (F.mul F.one x) (F.abs x)
    rw [one_mul' F]
    exact ZRound.le_abs F x

theorem neg_nonneg_of_nonpos {x : α} (h : F.le x F.zero) : F.le F.zero (F.neg x) := by
  have h2 := F.add_le_add h (F.le_refl (F.neg x))
  rw [F.add_neg, ZNet.zero_add F] at h2
  exact h2

/-- every |x| is ±x, the sign chosen by the order -/
theorem abs_eq_sg (x : α) : ∃ s : Bool, F.abs x = F.mul (sg F s) x := by
  cases F.le_total F.zero x with
  | inl h => exact ⟨true, by rw [F.abs_of_nonneg h]; exact (one_mul' F x).symm⟩
  | inr h =>
    refine ⟨false, ?_⟩
    show F.abs x = F.mul (F.neg F.one) x
    rw [negone_mul F, ← F.abs_neg x, F.abs_of_nonneg (neg_nonneg_of_nonpos F h)]

/-! ### every stable reading lies on one axis: Σ|d_k| = 4 -/

theorem absc : ∀ r : Reading, absSum F (corrBox F r) = four F
  | ⟨true, true, true, true⟩ => by
    have h1 : d1 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩) = four F := dv_TTTT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩) = F.zero := dv_TTTT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩) = F.zero := dv_TTTT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩) = F.zero := dv_TTTT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩))) (F.abs (d2 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩))) (F.abs (d4 F (c00 F ⟨true, true, true, true⟩) (c01 F ⟨true, true, true, true⟩) (c10 F ⟨true, true, true, true⟩) (c11 F ⟨true, true, true, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_1 (QZ15.ofCR F) (four F)
  | ⟨true, true, true, false⟩ => by
    have h1 : d1 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩) = F.zero := dv_TTTF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩) = F.zero := dv_TTTF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩) = four F := dv_TTTF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩) = F.zero := dv_TTTF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩))) (F.abs (d2 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩))) (F.abs (d4 F (c00 F ⟨true, true, true, false⟩) (c01 F ⟨true, true, true, false⟩) (c10 F ⟨true, true, true, false⟩) (c11 F ⟨true, true, true, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_3 (QZ15.ofCR F) (four F)
  | ⟨true, true, false, true⟩ => by
    have h1 : d1 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩) = F.zero := dv_TTFT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩) = F.zero := dv_TTFT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩) = F.neg (four F) := dv_TTFT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩) = F.zero := dv_TTFT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩))) (F.abs (d2 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩))) (F.abs (d4 F (c00 F ⟨true, true, false, true⟩) (c01 F ⟨true, true, false, true⟩) (c10 F ⟨true, true, false, true⟩) (c11 F ⟨true, true, false, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_3 (QZ15.ofCR F) (four F)
  | ⟨true, true, false, false⟩ => by
    have h1 : d1 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩) = F.neg (four F) := dv_TTFF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩) = F.zero := dv_TTFF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩) = F.zero := dv_TTFF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩) = F.zero := dv_TTFF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩))) (F.abs (d2 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩))) (F.abs (d4 F (c00 F ⟨true, true, false, false⟩) (c01 F ⟨true, true, false, false⟩) (c10 F ⟨true, true, false, false⟩) (c11 F ⟨true, true, false, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_1 (QZ15.ofCR F) (four F)
  | ⟨true, false, true, true⟩ => by
    have h1 : d1 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩) = F.zero := dv_TFTT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩) = four F := dv_TFTT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩) = F.zero := dv_TFTT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩) = F.zero := dv_TFTT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩))) (F.abs (d2 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩))) (F.abs (d4 F (c00 F ⟨true, false, true, true⟩) (c01 F ⟨true, false, true, true⟩) (c10 F ⟨true, false, true, true⟩) (c11 F ⟨true, false, true, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_2 (QZ15.ofCR F) (four F)
  | ⟨true, false, true, false⟩ => by
    have h1 : d1 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩) = F.zero := dv_TFTF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩) = F.zero := dv_TFTF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩) = F.zero := dv_TFTF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩) = four F := dv_TFTF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩))) (F.abs (d2 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩))) (F.abs (d4 F (c00 F ⟨true, false, true, false⟩) (c01 F ⟨true, false, true, false⟩) (c10 F ⟨true, false, true, false⟩) (c11 F ⟨true, false, true, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_4 (QZ15.ofCR F) (four F)
  | ⟨true, false, false, true⟩ => by
    have h1 : d1 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩) = F.zero := dv_TFFT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩) = F.zero := dv_TFFT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩) = F.zero := dv_TFFT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩) = F.neg (four F) := dv_TFFT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩))) (F.abs (d2 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩))) (F.abs (d4 F (c00 F ⟨true, false, false, true⟩) (c01 F ⟨true, false, false, true⟩) (c10 F ⟨true, false, false, true⟩) (c11 F ⟨true, false, false, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_4 (QZ15.ofCR F) (four F)
  | ⟨true, false, false, false⟩ => by
    have h1 : d1 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩) = F.zero := dv_TFFF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩) = F.neg (four F) := dv_TFFF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩) = F.zero := dv_TFFF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩) = F.zero := dv_TFFF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩))) (F.abs (d2 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩))) (F.abs (d4 F (c00 F ⟨true, false, false, false⟩) (c01 F ⟨true, false, false, false⟩) (c10 F ⟨true, false, false, false⟩) (c11 F ⟨true, false, false, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_2 (QZ15.ofCR F) (four F)
  | ⟨false, true, true, true⟩ => by
    have h1 : d1 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩) = F.zero := dv_FTTT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩) = F.neg (four F) := dv_FTTT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩) = F.zero := dv_FTTT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩) = F.zero := dv_FTTT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩))) (F.abs (d2 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩))) (F.abs (d4 F (c00 F ⟨false, true, true, true⟩) (c01 F ⟨false, true, true, true⟩) (c10 F ⟨false, true, true, true⟩) (c11 F ⟨false, true, true, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_2 (QZ15.ofCR F) (four F)
  | ⟨false, true, true, false⟩ => by
    have h1 : d1 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩) = F.zero := dv_FTTF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩) = F.zero := dv_FTTF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩) = F.zero := dv_FTTF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩) = F.neg (four F) := dv_FTTF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩))) (F.abs (d2 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩))) (F.abs (d4 F (c00 F ⟨false, true, true, false⟩) (c01 F ⟨false, true, true, false⟩) (c10 F ⟨false, true, true, false⟩) (c11 F ⟨false, true, true, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_4 (QZ15.ofCR F) (four F)
  | ⟨false, true, false, true⟩ => by
    have h1 : d1 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩) = F.zero := dv_FTFT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩) = F.zero := dv_FTFT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩) = F.zero := dv_FTFT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩) = four F := dv_FTFT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩))) (F.abs (d2 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩))) (F.abs (d4 F (c00 F ⟨false, true, false, true⟩) (c01 F ⟨false, true, false, true⟩) (c10 F ⟨false, true, false, true⟩) (c11 F ⟨false, true, false, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_4 (QZ15.ofCR F) (four F)
  | ⟨false, true, false, false⟩ => by
    have h1 : d1 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩) = F.zero := dv_FTFF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩) = four F := dv_FTFF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩) = F.zero := dv_FTFF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩) = F.zero := dv_FTFF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩))) (F.abs (d2 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩))) (F.abs (d4 F (c00 F ⟨false, true, false, false⟩) (c01 F ⟨false, true, false, false⟩) (c10 F ⟨false, true, false, false⟩) (c11 F ⟨false, true, false, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_2 (QZ15.ofCR F) (four F)
  | ⟨false, false, true, true⟩ => by
    have h1 : d1 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩) = F.neg (four F) := dv_FFTT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩) = F.zero := dv_FFTT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩) = F.zero := dv_FFTT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩) = F.zero := dv_FFTT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩))) (F.abs (d2 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩))) (F.abs (d4 F (c00 F ⟨false, false, true, true⟩) (c01 F ⟨false, false, true, true⟩) (c10 F ⟨false, false, true, true⟩) (c11 F ⟨false, false, true, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_1 (QZ15.ofCR F) (four F)
  | ⟨false, false, true, false⟩ => by
    have h1 : d1 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩) = F.zero := dv_FFTF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩) = F.zero := dv_FFTF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩) = F.neg (four F) := dv_FFTF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩) = F.zero := dv_FFTF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩))) (F.abs (d2 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩))) (F.abs (d4 F (c00 F ⟨false, false, true, false⟩) (c01 F ⟨false, false, true, false⟩) (c10 F ⟨false, false, true, false⟩) (c11 F ⟨false, false, true, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_nfour F, F.abs_zero]
    exact sum_3 (QZ15.ofCR F) (four F)
  | ⟨false, false, false, true⟩ => by
    have h1 : d1 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩) = F.zero := dv_FFFT_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩) = F.zero := dv_FFFT_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩) = four F := dv_FFFT_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩) = F.zero := dv_FFFT_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩))) (F.abs (d2 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩))) (F.abs (d4 F (c00 F ⟨false, false, false, true⟩) (c01 F ⟨false, false, false, true⟩) (c10 F ⟨false, false, false, true⟩) (c11 F ⟨false, false, false, true⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_3 (QZ15.ofCR F) (four F)
  | ⟨false, false, false, false⟩ => by
    have h1 : d1 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩) = four F := dv_FFFF_1 (QZ15.ofCR F)
    have h2 : d2 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩) = F.zero := dv_FFFF_2 (QZ15.ofCR F)
    have h3 : d3 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩) = F.zero := dv_FFFF_3 (QZ15.ofCR F)
    have h4 : d4 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩) = F.zero := dv_FFFF_4 (QZ15.ofCR F)
    show F.add (F.add (F.abs (d1 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩))) (F.abs (d2 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩)))) (F.add (F.abs (d3 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩))) (F.abs (d4 F (c00 F ⟨false, false, false, false⟩) (c01 F ⟨false, false, false, false⟩) (c10 F ⟨false, false, false, false⟩) (c11 F ⟨false, false, false, false⟩)))) = four F
    rw [h1, h2, h3, h4, abs_four F, F.abs_zero]
    exact sum_1 (QZ15.ofCR F) (four F)

/-! ### (⇐) the mixture, by a formula -/

/-- the rest: 4 − Σ|d_k| -/
def rest (E : Box α) : α := F.add (four F) (F.neg (absSum F E))

def P (k : Nat) (E : Box α) : α :=
  match k with
  | 1 => F.abs (d1 F E.e00 E.e01 E.e10 E.e11)
  | 2 => F.abs (d2 F E.e00 E.e01 E.e10 E.e11)
  | 3 => F.abs (d3 F E.e00 E.e01 E.e10 E.e11)
  | _ => F.abs (d4 F E.e00 E.e01 E.e10 E.e11)

/-- |d_k| + d_k on h_k, |d_k| − d_k on −h_k, the rest on h1 and on −h1 -/
def wts (E : Box α) : List (α × Reading) :=
  [(F.add (P F 1 E) (d1 F E.e00 E.e01 E.e10 E.e11), ⟨true, true, true, true⟩),
   (F.add (P F 1 E) (F.neg (d1 F E.e00 E.e01 E.e10 E.e11)), ⟨false, false, true, true⟩),
   (F.add (P F 2 E) (d2 F E.e00 E.e01 E.e10 E.e11), ⟨true, false, true, true⟩),
   (F.add (P F 2 E) (F.neg (d2 F E.e00 E.e01 E.e10 E.e11)), ⟨false, true, true, true⟩),
   (F.add (P F 3 E) (d3 F E.e00 E.e01 E.e10 E.e11), ⟨true, true, true, false⟩),
   (F.add (P F 3 E) (F.neg (d3 F E.e00 E.e01 E.e10 E.e11)), ⟨false, false, true, false⟩),
   (F.add (P F 4 E) (d4 F E.e00 E.e01 E.e10 E.e11), ⟨true, false, true, false⟩),
   (F.add (P F 4 E) (F.neg (d4 F E.e00 E.e01 E.e10 E.e11)), ⟨false, true, true, false⟩),
   (rest F E, ⟨true, true, true, true⟩),
   (rest F E, ⟨false, false, true, true⟩)]

theorem wts_nonneg (E : Box α) (h : Local F E) : NonNeg F (wts F E) :=
  ⟨add_abs_nonneg F _, sub_abs_nonneg F _, add_abs_nonneg F _, sub_abs_nonneg F _,
   add_abs_nonneg F _, sub_abs_nonneg F _, add_abs_nonneg F _, sub_abs_nonneg F _,
   ZNet.sub_nonneg_of_le F h, ZNet.sub_nonneg_of_le F h, trivial⟩

theorem wts_tot (E : Box α) : tot F (wts F E) = eight F :=
  wtot (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11 (P F 1 E) (P F 2 E) (P F 3 E) (P F 4 E)

theorem wts_mix00 (E : Box α) : mixc F (c00 F) (wts F E) = F.mul (eight F) E.e00 :=
  wmix00 (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11 (P F 1 E) (P F 2 E) (P F 3 E) (P F 4 E)
theorem wts_mix01 (E : Box α) : mixc F (c01 F) (wts F E) = F.mul (eight F) E.e01 :=
  wmix01 (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11 (P F 1 E) (P F 2 E) (P F 3 E) (P F 4 E)
theorem wts_mix10 (E : Box α) : mixc F (c10 F) (wts F E) = F.mul (eight F) E.e10 :=
  wmix10 (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11 (P F 1 E) (P F 2 E) (P F 3 E) (P F 4 E)
theorem wts_mix11 (E : Box α) : mixc F (c11 F) (wts F E) = F.mul (eight F) E.e11 :=
  wmix11 (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11 (P F 1 E) (P F 2 E) (P F 3 E) (P F 4 E)

/-- **(⇐)** a local box is 1/8 of a mixture of stable readings of total weight 8 — the weights given by a formula -/
theorem mixture_of_local (E : Box α) (h : Local F E) :
    ∃ m : List (α × Reading), NonNeg F m ∧ tot F m = eight F ∧
      mixc F (c00 F) m = F.mul (eight F) E.e00 ∧ mixc F (c01 F) m = F.mul (eight F) E.e01 ∧
      mixc F (c10 F) m = F.mul (eight F) E.e10 ∧ mixc F (c11 F) m = F.mul (eight F) E.e11 :=
  ⟨wts F E, wts_nonneg F E h, wts_tot F E, wts_mix00 F E, wts_mix01 F E, wts_mix10 F E, wts_mix11 F E⟩

/-! ### (⇒) every mixture of stable readings is local -/

theorem abs_step {w x y : α} (hw : F.le F.zero w) : F.le (F.abs (F.add (F.mul w x) y)) (F.add (F.mul w (F.abs x)) (F.abs y)) := by
  have h := F.abs_add (F.mul w x) y
  rw [F.abs_mul, F.abs_of_nonneg hw] at h
  exact h

/-- **(⇒)** Σ|d_k| of a mixture is at most 4 · its total weight -/
theorem local_of_mixture : ∀ m : List (α × Reading), NonNeg F m → F.le (absSum F (mix F m)) (F.mul (four F) (tot F m))
  | [], _ => by
    have h1 : d1 F F.zero F.zero F.zero F.zero = F.zero := dzero_1 (QZ15.ofCR F)
    have h2 : d2 F F.zero F.zero F.zero F.zero = F.zero := dzero_2 (QZ15.ofCR F)
    have h3 : d3 F F.zero F.zero F.zero F.zero = F.zero := dzero_3 (QZ15.ofCR F)
    have h4 : d4 F F.zero F.zero F.zero F.zero = F.zero := dzero_4 (QZ15.ofCR F)
    show F.le (F.add (F.add (F.abs (d1 F F.zero F.zero F.zero F.zero)) (F.abs (d2 F F.zero F.zero F.zero F.zero)))
                     (F.add (F.abs (d3 F F.zero F.zero F.zero F.zero)) (F.abs (d4 F F.zero F.zero F.zero F.zero))))
              (F.mul (four F) F.zero)
    rw [h1, h2, h3, h4, F.abs_zero, F.add_zero, F.add_zero, F.mul_zero]
    exact F.le_refl _
  | (w, r) :: m, hm => by
    have hw : F.le F.zero w := hm.1
    have ih := local_of_mixture m hm.2
    have e1 : d1 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))
        = F.add (F.mul w (d1 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) :=
      dlin_1 (QZ15.ofCR F) w _ _ _ _ _ _ _ _
    have e2 : d2 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))
        = F.add (F.mul w (d2 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) :=
      dlin_2 (QZ15.ofCR F) w _ _ _ _ _ _ _ _
    have e3 : d3 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))
        = F.add (F.mul w (d3 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) :=
      dlin_3 (QZ15.ofCR F) w _ _ _ _ _ _ _ _
    have e4 : d4 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))
        = F.add (F.mul w (d4 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) :=
      dlin_4 (QZ15.ofCR F) w _ _ _ _ _ _ _ _
    show F.le (F.add (F.add (F.abs (d1 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))))
                             (F.abs (d2 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m)))))
                     (F.add (F.abs (d3 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))))
                             (F.abs (d4 F (mixc F (c00 F) ((w, r) :: m)) (mixc F (c01 F) ((w, r) :: m)) (mixc F (c10 F) ((w, r) :: m)) (mixc F (c11 F) ((w, r) :: m))))))
              (F.mul (four F) (F.add w (tot F m)))
    rw [e1, e2, e3, e4]
    have hsum := F.add_le_add (F.add_le_add (abs_step F (x := d1 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)) (y := d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) hw) (abs_step F (x := d2 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)) (y := d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) hw)) (F.add_le_add (abs_step F (x := d3 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)) (y := d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) hw) (abs_step F (x := d4 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)) (y := d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)) hw))
    have hreg := regroup (QZ15.ofCR F) w (F.abs (d1 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (F.abs (d2 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))
      (F.abs (d3 F (c00 F r) (c01 F r) (c10 F r) (c11 F r))) (F.abs (d4 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))
      (F.abs (d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))
      (F.abs (d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))
      (F.abs (d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))
      (F.abs (d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))
    have hreg' : F.add (F.add (F.add (F.mul w (F.abs (d1 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))) (F.abs (d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))))
                                (F.add (F.mul w (F.abs (d2 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))) (F.abs (d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))))
                        (F.add (F.add (F.mul w (F.abs (d3 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))) (F.abs (d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))))
                                (F.add (F.mul w (F.abs (d4 F (c00 F r) (c01 F r) (c10 F r) (c11 F r)))) (F.abs (d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))))
        = F.add (F.mul w (absSum F (corrBox F r))) (absSum F (mix F m)) := hreg
    rw [hreg', absc F r] at hsum
    have hstep := F.add_le_add (F.le_refl (F.mul w (four F))) ih
    have hfm : F.add (F.mul w (four F)) (F.mul (four F) (tot F m)) = F.mul (four F) (F.add w (tot F m)) :=
      fourmix (QZ15.ofCR F) w (four F) (tot F m)
    rw [hfm] at hstep
    exact F.le_trans hsum hstep

theorem zero_le_eight : F.le F.zero (eight F) := by
  have h := F.add_le_add (zero_le_four F) (zero_le_four F)
  rw [F.add_zero] at h
  exact h

/-- Σ|d_k| of 8·E is 8 · Σ|d_k| of E -/
theorem scale8 (E : Box α) :
    F.add (F.add (F.abs (d1 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11)))
                 (F.abs (d2 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11))))
          (F.add (F.abs (d3 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11)))
                 (F.abs (d4 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11))))
      = F.mul (eight F) (absSum F E) := by
  have h1 : d1 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11) = F.mul (eight F) (d1 F E.e00 E.e01 E.e10 E.e11) := dscale_1 (QZ15.ofCR F) _ _ _ _ _
  have h2 : d2 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11) = F.mul (eight F) (d2 F E.e00 E.e01 E.e10 E.e11) := dscale_2 (QZ15.ofCR F) _ _ _ _ _
  have h3 : d3 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11) = F.mul (eight F) (d3 F E.e00 E.e01 E.e10 E.e11) := dscale_3 (QZ15.ofCR F) _ _ _ _ _
  have h4 : d4 F (F.mul (eight F) E.e00) (F.mul (eight F) E.e01) (F.mul (eight F) E.e10) (F.mul (eight F) E.e11) = F.mul (eight F) (d4 F E.e00 E.e01 E.e10 E.e11) := dscale_4 (QZ15.ofCR F) _ _ _ _ _
  rw [h1, h2, h3, h4, F.abs_mul, F.abs_mul, F.abs_mul, F.abs_mul, F.abs_of_nonneg (zero_le_eight F)]
  exact sum4c (QZ15.ofCR F) _ _ _ _ _

/-- the cancellation of a factor 8: 8·x ≤ 8·y → x ≤ y -/
theorem le_of_eight {x y : α} (h : F.le (F.mul (eight F) x) (F.mul (eight F) y)) : F.le x y := by
  have hx : F.mul (eight F) x = F.add (F.add (F.add x x) (F.add x x)) (F.add (F.add x x) (F.add x x)) := eight_x (QZ15.ofCR F) x
  have hy : F.mul (eight F) y = F.add (F.add (F.add y y) (F.add y y)) (F.add (F.add y y) (F.add y y)) := eight_x (QZ15.ofCR F) y
  rw [hx, hy] at h
  exact F.le_of_double (F.le_of_double (F.le_of_double h))

/-- **Fine's theorem, correlator form, read in ZTL**: a box is a mixture of stable readings (1/8 of one of total
weight 8) if and only if it is local -/
theorem local_iff_mixture (E : Box α) :
    Local F E ↔ ∃ m : List (α × Reading), NonNeg F m ∧ tot F m = eight F ∧
      mixc F (c00 F) m = F.mul (eight F) E.e00 ∧ mixc F (c01 F) m = F.mul (eight F) E.e01 ∧
      mixc F (c10 F) m = F.mul (eight F) E.e10 ∧ mixc F (c11 F) m = F.mul (eight F) E.e11 := by
  refine ⟨mixture_of_local F E, ?_⟩
  intro ⟨m, hm, ht, h00, h01, h10, h11⟩
  have h := local_of_mixture F m hm
  rw [ht] at h
  have hs : absSum F (mix F m) = F.mul (eight F) (absSum F E) := by
    show F.add (F.add (F.abs (d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))) (F.abs (d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))) (F.add (F.abs (d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))) (F.abs (d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))) = F.mul (eight F) (absSum F E)
    rw [h00, h01, h10, h11]
    exact scale8 F E
  rw [hs] at h
  have h48 : F.mul (four F) (eight F) = F.mul (eight F) (four F) := F.mul_comm _ _
  rw [h48] at h
  exact le_of_eight F h

/-! ### Local ⟺ |E| ≤ 1 and the eight CHSH inequalities -/

/-- the sixteen sign combinations: Σ s_k d_k ≤ 4 -/
def Ineq16 (E : Box α) : Prop := ∀ s1 s2 s3 s4 : Bool,
  F.le (F.add (F.add (F.mul (sg F s1) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F s2) (d2 F E.e00 E.e01 E.e10 E.e11)))
              (F.add (F.mul (sg F s3) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F s4) (d4 F E.e00 E.e01 E.e10 E.e11)))) (four F)

theorem ineq16_of_local (E : Box α) (h : Local F E) : Ineq16 F E := fun s1 s2 s3 s4 =>
  F.le_trans (F.add_le_add (F.add_le_add (sg_le_abs F s1 _) (sg_le_abs F s2 _)) (F.add_le_add (sg_le_abs F s3 _) (sg_le_abs F s4 _))) h

theorem local_of_ineq16 (E : Box α) (h : Ineq16 F E) : Local F E := by
  obtain ⟨s1, h1⟩ := abs_eq_sg F (d1 F E.e00 E.e01 E.e10 E.e11)
  obtain ⟨s2, h2⟩ := abs_eq_sg F (d2 F E.e00 E.e01 E.e10 E.e11)
  obtain ⟨s3, h3⟩ := abs_eq_sg F (d3 F E.e00 E.e01 E.e10 E.e11)
  obtain ⟨s4, h4⟩ := abs_eq_sg F (d4 F E.e00 E.e01 E.e10 E.e11)
  show F.le (F.add (F.add (F.abs (d1 F E.e00 E.e01 E.e10 E.e11)) (F.abs (d2 F E.e00 E.e01 E.e10 E.e11)))
                   (F.add (F.abs (d3 F E.e00 E.e01 E.e10 E.e11)) (F.abs (d4 F E.e00 E.e01 E.e10 E.e11)))) (four F)
  rw [h1, h2, h3, h4]
  exact h s1 s2 s3 s4

/-- |E(x,y)| ≤ 1 for the four correlators -/
def Cube (E : Box α) : Prop :=
  F.le E.e00 F.one ∧
  F.le (F.neg E.e00) F.one ∧
  F.le E.e01 F.one ∧
  F.le (F.neg E.e01) F.one ∧
  F.le E.e10 F.one ∧
  F.le (F.neg E.e10) F.one ∧
  F.le E.e11 F.one ∧
  F.le (F.neg E.e11) F.one

/-- the eight CHSH inequalities: the sum with one sign flipped (and its negative) is at most 2 -/
def CHSH (E : Box α) : Prop :=
  F.le (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) (two F) ∧
  F.le (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) (two F) ∧
  F.le (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) (two F) ∧
  F.le (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) (two F) ∧
  F.le (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) (two F) ∧
  F.le (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) (two F) ∧
  F.le (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) (two F) ∧
  F.le (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) (two F)

theorem cube_chsh_of_ineq16 (E : Box α) (h : Ineq16 F E) : Cube F E ∧ CHSH F E := by
  have h_cube_0 : F.le E.e00 F.one := by
    have hs := h true true true true
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e00 := s16_TTTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e00 = F.add (F.add E.e00 E.e00) (F.add E.e00 E.e00) := four_x (QZ15.ofCR F) E.e00
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_1 : F.le (F.neg E.e00) F.one := by
    have hs := h false false false false
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e00) := s16_FFFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e00) = F.add (F.add (F.neg E.e00) (F.neg E.e00)) (F.add (F.neg E.e00) (F.neg E.e00)) := four_x (QZ15.ofCR F) (F.neg E.e00)
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_2 : F.le E.e01 F.one := by
    have hs := h true true false false
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e01 := s16_TTFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e01 = F.add (F.add E.e01 E.e01) (F.add E.e01 E.e01) := four_x (QZ15.ofCR F) E.e01
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_3 : F.le (F.neg E.e01) F.one := by
    have hs := h false false true true
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e01) := s16_FFTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e01) = F.add (F.add (F.neg E.e01) (F.neg E.e01)) (F.add (F.neg E.e01) (F.neg E.e01)) := four_x (QZ15.ofCR F) (F.neg E.e01)
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_4 : F.le E.e10 F.one := by
    have hs := h true false true false
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e10 := s16_TFTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e10 = F.add (F.add E.e10 E.e10) (F.add E.e10 E.e10) := four_x (QZ15.ofCR F) E.e10
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_5 : F.le (F.neg E.e10) F.one := by
    have hs := h false true false true
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e10) := s16_FTFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e10) = F.add (F.add (F.neg E.e10) (F.neg E.e10)) (F.add (F.neg E.e10) (F.neg E.e10)) := four_x (QZ15.ofCR F) (F.neg E.e10)
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_6 : F.le E.e11 F.one := by
    have hs := h true false false true
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e11 := s16_TFFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e11 = F.add (F.add E.e11 E.e11) (F.add E.e11 E.e11) := four_x (QZ15.ofCR F) E.e11
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_cube_7 : F.le (F.neg E.e11) F.one := by
    have hs := h false true true false
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e11) := s16_FTTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e11) = F.add (F.add (F.neg E.e11) (F.neg E.e11)) (F.add (F.neg E.e11) (F.neg E.e11)) := four_x (QZ15.ofCR F) (F.neg E.e11)
    rw [e, e2] at hs
    exact F.le_of_double (F.le_of_double hs)
  have h_chsh_0 : F.le (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) (two F) := by
    have hs := h true true true false
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) := s16_TTTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) = F.add (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11)))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_1 : F.le (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) (two F) := by
    have hs := h true true false true
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) := s16_TTFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) = F.add (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_2 : F.le (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) (two F) := by
    have hs := h true false true true
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) := s16_TFTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) = F.add (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_3 : F.le (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) (two F) := by
    have hs := h true false false false
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) := s16_TFFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) = F.add (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_4 : F.le (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) (two F) := by
    have hs := h false false false true
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) := s16_FFFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) = F.add (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_5 : F.le (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) (two F) := by
    have hs := h false false true false
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) := s16_FFTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) = F.add (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11)))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_6 : F.le (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) (two F) := by
    have hs := h false true false false
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) := s16_FTFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) = F.add (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11)))
    rw [e, e2] at hs
    exact F.le_of_double hs
  have h_chsh_7 : F.le (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) (two F) := by
    have hs := h false true true true
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) := s16_FTTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) = F.add (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11)))
    rw [e, e2] at hs
    exact F.le_of_double hs
  exact ⟨⟨h_cube_0, h_cube_1, h_cube_2, h_cube_3, h_cube_4, h_cube_5, h_cube_6, h_cube_7⟩, ⟨h_chsh_0, h_chsh_1, h_chsh_2, h_chsh_3, h_chsh_4, h_chsh_5, h_chsh_6, h_chsh_7⟩⟩

theorem ineq16_of_cube_chsh (E : Box α) (hcc : Cube F E ∧ CHSH F E) : Ineq16 F E := by
  have hc := hcc.1
  have hh := hcc.2
  intro s1 s2 s3 s4
  match s1, s2, s3, s4 with
  | true, true, true, true =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e00 := s16_TTTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e00 = F.add (F.add E.e00 E.e00) (F.add E.e00 E.e00) := four_x (QZ15.ofCR F) E.e00
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.1 hc.1) (F.add_le_add hc.1 hc.1)
  | true, true, true, false =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) := s16_TTTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) = F.add (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 E.e01) (F.add E.e10 (F.neg E.e11)))
    rw [e, e2]
    exact F.add_le_add hh.1 hh.1
  | true, true, false, true =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) := s16_TTFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) = F.add (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 E.e01) (F.add (F.neg E.e10) E.e11))
    rw [e, e2]
    exact F.add_le_add hh.2.1 hh.2.1
  | true, true, false, false =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e01 := s16_TTFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e01 = F.add (F.add E.e01 E.e01) (F.add E.e01 E.e01) := four_x (QZ15.ofCR F) E.e01
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.1 hc.2.2.1) (F.add_le_add hc.2.2.1 hc.2.2.1)
  | true, false, true, true =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) := s16_TFTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) = F.add (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add E.e10 E.e11))
    rw [e, e2]
    exact F.add_le_add hh.2.2.1 hh.2.2.1
  | true, false, true, false =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e10 := s16_TFTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e10 = F.add (F.add E.e10 E.e10) (F.add E.e10 E.e10) := four_x (QZ15.ofCR F) E.e10
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.2.2.1 hc.2.2.2.2.1) (F.add_le_add hc.2.2.2.2.1 hc.2.2.2.2.1)
  | true, false, false, true =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) E.e11 := s16_TFFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) E.e11 = F.add (F.add E.e11 E.e11) (F.add E.e11 E.e11) := four_x (QZ15.ofCR F) E.e11
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1) (F.add_le_add hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1)
  | true, false, false, false =>
    have e : F.add (F.add (F.mul (sg F true) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) := s16_TFFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) = F.add (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) E.e01) (F.add E.e10 E.e11))
    rw [e, e2]
    exact F.add_le_add hh.2.2.2.1 hh.2.2.2.1
  | false, true, true, true =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) := s16_FTTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) = F.add (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add E.e00 (F.neg E.e01)) (F.add (F.neg E.e10) (F.neg E.e11)))
    rw [e, e2]
    exact F.add_le_add hh.2.2.2.2.2.2.2 hh.2.2.2.2.2.2.2
  | false, true, true, false =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e11) := s16_FTTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e11) = F.add (F.add (F.neg E.e11) (F.neg E.e11)) (F.add (F.neg E.e11) (F.neg E.e11)) := four_x (QZ15.ofCR F) (F.neg E.e11)
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2) (F.add_le_add hc.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.2)
  | false, true, false, true =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e10) := s16_FTFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e10) = F.add (F.add (F.neg E.e10) (F.neg E.e10)) (F.add (F.neg E.e10) (F.neg E.e10)) := four_x (QZ15.ofCR F) (F.neg E.e10)
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.2.2.2.1 hc.2.2.2.2.2.1) (F.add_le_add hc.2.2.2.2.2.1 hc.2.2.2.2.2.1)
  | false, true, false, false =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) := s16_FTFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) = F.add (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) E.e01) (F.add (F.neg E.e10) (F.neg E.e11)))
    rw [e, e2]
    exact F.add_le_add hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.1
  | false, false, true, true =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e01) := s16_FFTT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e01) = F.add (F.add (F.neg E.e01) (F.neg E.e01)) (F.add (F.neg E.e01) (F.neg E.e01)) := four_x (QZ15.ofCR F) (F.neg E.e01)
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.2.2.1 hc.2.2.2.1) (F.add_le_add hc.2.2.2.1 hc.2.2.2.1)
  | false, false, true, false =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F true) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) := s16_FFTF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) = F.add (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11))) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add E.e10 (F.neg E.e11)))
    rw [e, e2]
    exact F.add_le_add hh.2.2.2.2.2.1 hh.2.2.2.2.2.1
  | false, false, false, true =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F true) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) := s16_FFFT (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (two F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) = F.add (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11)) := two_x (QZ15.ofCR F) (F.add (F.add (F.neg E.e00) (F.neg E.e01)) (F.add (F.neg E.e10) E.e11))
    rw [e, e2]
    exact F.add_le_add hh.2.2.2.2.1 hh.2.2.2.2.1
  | false, false, false, false =>
    have e : F.add (F.add (F.mul (sg F false) (d1 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d2 F E.e00 E.e01 E.e10 E.e11))) (F.add (F.mul (sg F false) (d3 F E.e00 E.e01 E.e10 E.e11)) (F.mul (sg F false) (d4 F E.e00 E.e01 E.e10 E.e11))) = F.mul (four F) (F.neg E.e00) := s16_FFFF (QZ15.ofCR F) E.e00 E.e01 E.e10 E.e11
    have e2 : F.mul (four F) (F.neg E.e00) = F.add (F.add (F.neg E.e00) (F.neg E.e00)) (F.add (F.neg E.e00) (F.neg E.e00)) := four_x (QZ15.ofCR F) (F.neg E.e00)
    rw [e, e2]
    exact F.add_le_add (F.add_le_add hc.2.1 hc.2.1) (F.add_le_add hc.2.1 hc.2.1)

/-- Local ⟺ |E(x,y)| ≤ 1 for all four ∧ the eight CHSH inequalities -/
theorem local_iff_chsh (E : Box α) : Local F E ↔ Cube F E ∧ CHSH F E :=
  ⟨fun h => cube_chsh_of_ineq16 F E (ineq16_of_local F E h), fun h => local_of_ineq16 F E (ineq16_of_cube_chsh F E h)⟩

/-- **FINE'S THEOREM (correlator form) in ZTL's words**: a box is a mixture of STABLE readings — one value per
question, ZTL's "classically true" — if and only if every correlator is in [−1, 1] and the eight CHSH inequalities hold -/
theorem fine (E : Box α) :
    (∃ m : List (α × Reading), NonNeg F m ∧ tot F m = eight F ∧
      mixc F (c00 F) m = F.mul (eight F) E.e00 ∧ mixc F (c01 F) m = F.mul (eight F) E.e01 ∧
      mixc F (c10 F) m = F.mul (eight F) E.e10 ∧ mixc F (c11 F) m = F.mul (eight F) E.e11) ↔ Cube F E ∧ CHSH F E :=
  (local_iff_mixture F E).symm.trans (local_iff_chsh F E)

end ZFine

#print axioms ZFine.fine
#print axioms ZFine.local_iff_chsh
#print axioms ZFine.local_iff_mixture
#print axioms ZFine.mixture_of_local
#print axioms ZFine.local_of_mixture
#print axioms ZFine.cube_chsh_of_ineq16
#print axioms ZFine.ineq16_of_cube_chsh
#print axioms ZFine.absc
