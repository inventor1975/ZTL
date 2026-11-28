import QZ19
import QZ16
import Sqrt5

/-!
# QZ19Q5 — the instance Q(√5) of QZ19: the rationals with a square root of five are an ordered field of the kernel,
with an inverse, a test for zero, min and max. Zero axioms. (2026-11-29, written with AI, Logik2.)

For KCBS's √5 and Hardy's optimum (5√5 − 11)/2. The two premises of `QZ19.extOF` for d = 5 over the canonical
rationals `QOF.QC`: 0 ≤ 5 (`nn5`, from the field's laws) and no rational squares to five times a nonzero square
(`Sqrt5.no_sqrt5`). One computed line: √5·√5 = 5.
-/

namespace QZ19Q5
open ZNet QOF QZ19

/-- five among the canonical rationals, as 1 + 1 + 1 + 1 + 1 -/
def five : QC := qOF.add (qOF.add (qOF.add (qOF.add qOF.one qOF.one) qOF.one) qOF.one) qOF.one

/-- five is not negative: a sum of ones (the laws of an ordered field, QZ19) -/
instance nn5 : NonNeg qOF five :=
  ⟨nn_add qOF (nn_add qOF (nn_add qOF (two_nonneg qOF) (zero_le_one qOF)) (zero_le_one qOF)) (zero_le_one qOF)⟩

/-- five has no root among the rationals (Sqrt5) -/
theorem nr5 : NoRoot qOF five := Sqrt5.no_sqrt5

/-- Q(√5) -/
def r5 : OF (Ed five) := extOF qOF QZ16.dleQ nr5
def r5Inv : QZ12.Inv r5 := extInv qOF QZ16.dleQ QZ13.qInv nr5
def r5mm : QZ8.MinMax r5 := extMinMax qOF QZ16.dleQ nr5

/-- √5 -/
def root5 : Ed five := ⟨qOF.zero, qOF.one⟩
/-- 5, as a number of Q(√5) -/
def five5 : Ed five := ⟨five, qOF.zero⟩

/-- √5 · √5 = 5, computed by the kernel -/
theorem sq5 : r5.mul root5 root5 = five5 := by
  show Ed.mk _ _ = Ed.mk _ _
  exact ext2 (by decide +kernel) (by decide +kernel)

end QZ19Q5

#print axioms QZ19Q5.nn5
#print axioms QZ19Q5.nr5
#print axioms QZ19Q5.r5
#print axioms QZ19Q5.r5Inv
#print axioms QZ19Q5.r5mm
#print axioms QZ19Q5.sq5
