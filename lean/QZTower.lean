import QZ19
import QZ19Q5

/-!
# QZTower — a number of negative norm has no square root in F[√d], so the tower of QZ19 can be climbed: the first
two-storey field Q(√5)(√g), g = (√5 − 1)/2. Zero axioms. (2026-11-29, written with AI, Logik2.)

Why a second storey. The VALUES of KCBS (√5) and of Hardy's optimum ((5√5 − 11)/2 = g⁵) lie in Q(√5), but the
projections and states that reach them do not: Hardy's optimal amplitudes need sin α·cos α = g·√g with cos²α = g,
and √g ∉ Q(√5) (from (a + b√5)² = g one would get a² + 5b² = −1/2). KCBS needs more than one further root
(sin(4π/5) = √((5 − √5)/8) appears as well): not built here.

1. `noRoot_of_neg_norm`: in F[√d] (QZ19), if the norm N(e) = a² − d·b² of e = a + b√d is NEGATIVE, then e has no
   square root: x·x = e·(y·y) forces y = 0. (Norms multiply: N(x)² = N(e)·N(y)²; the left side is ≥ 0, the right
   ≤ 0, so N(y) = 0 and y = 0.) So F[√d][√e] is again an ordered field of the kernel, by `QZ19.extOF` once more.
   `noRoot_of_norm_noRoot`, the general form: if N(e) has no square root in F, e has none in F[√d] (a negative
   norm is the special case; KCBS's sin²(4π/5) = (5 − √5)/8 has the positive norm 5/16, rootless in Q by Sqrt5).
2. g = (√5 − 1)/2 in Q(√5) has N(g) = 1/4 − 5/4 = −1 < 0 and g > 0: the field `r5g` = Q(√5)(√g), with
   √g·√g = g computed by the kernel (`sqg`).
-/

namespace QZTower
open ZNet QZ19

variable {α : Type} {dd : α} (F : OF α) [NonNeg F dd] (dle : ∀ x y : α, Decidable (F.le x y))

/-- A NUMBER OF NEGATIVE NORM HAS NO SQUARE ROOT in F[√d] -/
theorem noRoot_of_neg_norm (nr : NoRoot F dd) (e : Ed dd) (hle : F.le (nrm (QZ15.ofCR F) e) F.zero)
    (hne : nrm (QZ15.ofCR F) e ≠ F.zero) : NoRoot (extOF F dle nr) e := by
  intro x y h
  have hx : nrm (QZ15.ofCR F) (emul (QZ15.ofCR F) x x) =
      F.mul (nrm (QZ15.ofCR F) x) (nrm (QZ15.ofCR F) x) := nrm_mul (QZ15.ofCR F) x x
  have hy : nrm (QZ15.ofCR F) (emul (QZ15.ofCR F) e (emul (QZ15.ofCR F) y y)) =
      F.mul (nrm (QZ15.ofCR F) e) (F.mul (nrm (QZ15.ofCR F) y) (nrm (QZ15.ofCR F) y)) := by
    rw [nrm_mul (QZ15.ofCR F) e _, nrm_mul (QZ15.ofCR F) y y]
    rfl
  have h' : emul (QZ15.ofCR F) x x = emul (QZ15.ofCR F) e (emul (QZ15.ofCR F) y y) := h
  have eq : F.mul (nrm (QZ15.ofCR F) x) (nrm (QZ15.ofCR F) x) =
      F.mul (nrm (QZ15.ofCR F) e) (F.mul (nrm (QZ15.ofCR F) y) (nrm (QZ15.ofCR F) y)) := by
    rw [← hx, ← hy, h']
  -- the left side is ≥ 0, the right ≤ 0: both are 0
  have r0 : F.mul (nrm (QZ15.ofCR F) e) (F.mul (nrm (QZ15.ofCR F) y) (nrm (QZ15.ofCR F) y)) = F.zero :=
    F.le_antisymm (F.nonpos_mul hle (F.sq_nonneg _)) (eq ▸ F.sq_nonneg _)
  cases F.mul_eq_zero r0 with
  | inl he => exact absurd he hne
  | inr hy2 =>
    cases F.mul_eq_zero hy2 with
    | inl hy0 => exact zero_of_nrm_zero F nr hy0
    | inr hy0 => exact zero_of_nrm_zero F nr hy0

/-- THE GENERAL FORM: if the NORM of e has no square root in F, e has none in F[√d]. (x·x = e·(y·y) gives
N(x)·N(x) = N(e)·(N(y)·N(y)), so N(y) = 0 by the hypothesis, and y = 0.) A negative norm is the special case
`noRoot_of_neg_norm`; KCBS's sin²(4π/5) = (5 − √5)/8 has the POSITIVE norm 5/16, which has no root in Q (Sqrt5). -/
theorem noRoot_of_norm_noRoot (nr : NoRoot F dd) (e : Ed dd) (hN : NoRoot F (nrm (QZ15.ofCR F) e)) :
    NoRoot (extOF F dle nr) e := by
  intro x y h
  have hx : nrm (QZ15.ofCR F) (emul (QZ15.ofCR F) x x) =
      F.mul (nrm (QZ15.ofCR F) x) (nrm (QZ15.ofCR F) x) := nrm_mul (QZ15.ofCR F) x x
  have hy : nrm (QZ15.ofCR F) (emul (QZ15.ofCR F) e (emul (QZ15.ofCR F) y y)) =
      F.mul (nrm (QZ15.ofCR F) e) (F.mul (nrm (QZ15.ofCR F) y) (nrm (QZ15.ofCR F) y)) := by
    rw [nrm_mul (QZ15.ofCR F) e _, nrm_mul (QZ15.ofCR F) y y]
    rfl
  have h' : emul (QZ15.ofCR F) x x = emul (QZ15.ofCR F) e (emul (QZ15.ofCR F) y y) := h
  have eq : F.mul (nrm (QZ15.ofCR F) x) (nrm (QZ15.ofCR F) x) =
      F.mul (nrm (QZ15.ofCR F) e) (F.mul (nrm (QZ15.ofCR F) y) (nrm (QZ15.ofCR F) y)) := by
    rw [← hx, ← hy, h']
  exact zero_of_nrm_zero F nr (hN _ _ eq)

end QZTower

/-! ### the first two-storey field: Q(√5)(√g), g = (√5 − 1)/2 -/

namespace QZTower.G5
open ZNet QOF QZ19 QZ19Q5

/-- the order of Q(√5) is decidable (QZ19's posDec on the difference) -/
def dle5 : ∀ x y : Ed five, Decidable (r5.le x y) := fun _ _ => posDec qOF QZ16.dleQ _

/-- g = (√5 − 1)/2 = −1/2 + (1/2)·√5 -/
def g : Ed five := ⟨qOF.neg (frac 1 false 1), frac 1 false 1⟩

/-- N(g) = (1/2)² − 5·(1/2)² = −1: negative -/
theorem g_norm : nrm (QZ15.ofCR qOF) g = qOF.neg qOF.one := by decide +kernel

theorem g_norm_le : qOF.le (nrm (QZ15.ofCR qOF) g) qOF.zero := by
  rw [g_norm]; exact neg_np qOF (zero_le_one qOF)

theorem g_norm_ne : nrm (QZ15.ofCR qOF) g ≠ qOF.zero := fun h => by
  rw [g_norm] at h
  have h2 := congrArg qOF.neg h
  rw [qOF.neg_neg, ZNet.neg_zero] at h2
  exact qOF_nontrivial h2.symm

/-- 1/2 + 1/2 = 1 (an equality: the kernel computes it) -/
theorem half_half : qOF.add (frac 1 false 1) (frac 1 false 1) = qOF.one := by decide +kernel

/-- 0 ≤ 1/2, from the laws (the order of QC does not reduce in the kernel; equalities do — MEASURED) -/
theorem half_nonneg : qOF.le qOF.zero (frac 1 false 1) :=
  qOF.le_of_double (by rw [qOF.add_zero, half_half]; exact zero_le_one qOF)

/-- g > 0 in Q(√5): b = 1/2 ≥ 0 and N(g) ≤ 0 (the second way of QZ19's order) -/
instance nng : NonNeg r5 g := ⟨by
  have e : eadd (QZ15.ofCR qOF) g (eneg (QZ15.ofCR qOF) (ezero (dd := five) (QZ15.ofCR qOF))) = g :=
    ext2 (i_sub0 (QZ15.ofCR qOF) g).1 (i_sub0 (QZ15.ofCR qOF) g).2
  show Pos qOF (eadd (QZ15.ofCR qOF) g (eneg (QZ15.ofCR qOF) (ezero (dd := five) (QZ15.ofCR qOF))))
  rw [e]
  exact Or.inr ⟨half_nonneg, g_norm_le⟩⟩

/-- g has no square root in Q(√5): its norm is negative -/
theorem nrg : NoRoot r5 g := QZTower.noRoot_of_neg_norm qOF QZ16.dleQ nr5 g g_norm_le g_norm_ne

/-- Q(√5)(√g): a two-storey ordered field of the kernel -/
def r5g : OF (Ed g) := extOF r5 dle5 nrg

/-- √g -/
def rootg : Ed g := ⟨r5.zero, r5.one⟩
/-- g, in the two-storey field -/
def gg : Ed g := ⟨g, r5.zero⟩

/-- √g · √g = g, computed by the kernel -/
theorem sqg : r5g.mul rootg rootg = gg := by
  show Ed.mk _ _ = Ed.mk _ _
  exact ext2 (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))

end QZTower.G5

#print axioms QZTower.noRoot_of_neg_norm
#print axioms QZTower.noRoot_of_norm_noRoot
#print axioms QZTower.G5.g_norm
#print axioms QZTower.G5.nng
#print axioms QZTower.G5.nrg
#print axioms QZTower.G5.r5g
#print axioms QZTower.G5.sqg
