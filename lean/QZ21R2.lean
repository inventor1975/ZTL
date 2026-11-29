import QZ16
import QZ21

/-!
# QZ21R2 — the data ring of Q(√2): pairs of integers (a, b) read a + b·√2 over the kernel's field `QZ16.r2`. Zero axioms.

(2026-11-29. Written with AI.) The instance of QZ21's step for certificates with √2 (CHSH's 2·√2): `zr2`, the datum
of a natural number is not zero (`zr2_nat_ne`), and the order of Q(√2) as a computation (`r2le`), for the last line of
a certificate - the quantum value against the classical bound.
-/

namespace QZ21R2
open ZNet QZ18 QZ21

/-- √2·√2 is the integer 2, read into Q(√2) -/
theorem root2_sq : QZ16.r2.mul QZ16.root2 QZ16.root2 = (z2Ring QZ16.r2).h (2, 0) := by decide +kernel

/-- Z[√2] as data for Q(√2) -/
def zr2 : DRing QZ16.r2 (Z2 × Z2) := ext QZ16.r2 (z2Ring QZ16.r2) (2, 0) QZ16.root2 root2_sq

theorem r2_one_ne : QZ16.r2.one ≠ QZ16.r2.zero := fun e => QZ16.r2_nontrivial e.symm

/-- a natural number that is not 0 is not zero in Q(√2) -/
theorem zr2_nat_ne (k : Nat) (hk : k ≠ 0) : zr2.h ((k, 0), (0, 0)) ≠ QZ16.r2.zero := by
  have e : zr2.h ((k, 0), (0, 0)) = nat QZ16.r2 k := ext_h_nat QZ16.r2 (2, 0) QZ16.root2 root2_sq k
  rw [e]
  exact nat_ne_zero QZ16.r2 r2_one_ne k hk

/-- the order of Q(√2), as a computation -/
def r2le (x y : QZ15.E2 QOF.QC) : Decidable (QZ16.r2.le x y) :=
  QZ15.posDec QOF.qOF QZ16.dleQ (QZ15.eadd (QZ15.ofCR QOF.qOF) y (QZ15.eneg (QZ15.ofCR QOF.qOF) x))

end QZ21R2

#print axioms QZ21R2.root2_sq
#print axioms QZ21R2.zr2
#print axioms QZ21R2.zr2_nat_ne
#print axioms QZ21R2.r2le
