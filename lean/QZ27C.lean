import QZ27S

/-!
# QZ27C — CONTROL of QZ27 on a document of the calibration E4: the five-qubit code. Zero axioms.

(2026-11-29. Written with AI: Logic1. By hand, before the certificate writer exists.)

Five qubits: the kernel's lattice of dimension 2·2^5 = 64, where no matrix was ever written out. Two generators of
the code [[5,1,3]] are known to show +1:  g1 = XZZXI,  g2 = IXZZX.  Their product is  g1·g2 = +XYIYX.

  `verdict_plus`    the claim "XYIYX shows +1" is TRUE IN THE LATTICE:   knowledge ≤ value
  `verdict_minus`   the claim "−XYIYX shows +1" is FALSE IN THE LATTICE: knowledge ≤ ¬value
  `check_sees`      the SAME row check, asked the wrong way round, answers "no": "true" for the minus sign and
                    "false" for the plus sign do not pass. (A wrong product of bit-rows does not pass either: the
                    term of `below` would not typecheck against `product_is`.)

WHAT THIS CONTROL DOES NOT SHOW. The two verdicts are ONE fact read twice (the member of −XYIYX is the negation of
the member of +XYIYX), and "knowledge ≤ value" also holds when the knowledge is the zero subspace. That the
knowledge here is NOT zero - so that the opposite verdict is false, not merely unproved - is not a theorem of these
files: it needs a faithful trace (part C of the QZ27 shape, not built). The judge reports an inconsistent document
separately; this certificate does not replace that.

The same statements in `QZ/calib/e4_codes.py` (section G) are the judge's verdicts by the stabilizer path, compared
there with numpy. Here they are theorems of the kernel, for every ordered field.
-/

namespace QZ27C
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S

/-- letters: X^x·Z^z -/
def cI : Bool × Bool := (false, false)
def cX : Bool × Bool := (true, false)
def cZ : Bool × Bool := (false, true)
def cW : Bool × Bool := (true, true)

def g1 : List (Bool × Bool) := [cX, cZ, cZ, cX, cI]
def g2 : List (Bool × Bool) := [cI, cX, cZ, cZ, cX]
/-- XYIYX: the letters X, X·Z, I, X·Z, X; Y = i·X·Z twice gives the phase i² (the sign bit below is `true`) -/
def m : List (Bool × Bool) := [cX, cW, cI, cW, cX]
def Zs : List ((Bool × Bool) × (Bool × Bool)) := [(cX, cI), (cZ, cX), (cZ, cZ), (cX, cZ), (cI, cX)]

def l : List Nat := idx g1
theorem nd : NoDup l := idx_nodup g1

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero)

def G1 := mem F I l nd h1 false g1 rfl
def G2 := mem F I l nd h1 false g2 rfl
def Mp := mem F I l nd h1 true m rfl
def Mm := mem F I l nd h1 false m rfl
/-- the knowledge: the lattice's meet of what is settled -/
def K := (QZ12.projLat F I l nd).meet (G1 F I h1) (G2 F I h1)

/-- the one question of the claim -/
def ps : List (Mat α) := [(Mp F I h1).1]
theorem qs : Qs (matAlg F l nd) (ps F I h1) := ⟨(Mp F I h1).2.pr, trivial, trivial⟩

/-- the bit-rows: g1·g2 is the string m with the sign bit `true` -/
theorem product_is : (xor (xor (xor false false) (yS g1 && yS g2)) (sgnS Zs), xor (yS g1) (yS g2), mulS Zs) = (true, yS m, m) := by
  decide

/-- the knowledge is fixed by the matrix of +XYIYX, so it lies below its member -/
theorem below : (QZ12.projLat F I l nd).le (K F I h1) (Mp F I h1) :=
  le_of_has F I l nd (has_mem F I l nd h1 true m rfl)
    (fix_congr F l nd
      (fix_mul F l nd
        (fix_of_le F I l nd (has_mem F I l nd h1 false g1 rfl) ((QZ12.projLat F I l nd).meet_le_l _ _))
        (fix_of_le F I l nd (has_mem F I l nd h1 false g2 rfl) ((QZ12.projLat F I l nd).meet_le_r _ _)))
      (mul_str F l false (yS g1) false (yS g2) Zs rfl))

theorem reads_p : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Mp F I h1) (fun bs => nth bs 0) :=
  (matAlg F l nd).symm (W_at (matAlg F l nd) (ps F I h1) 0)

/-- TRUE IN THE LATTICE: the claim "XYIYX shows +1" (atom 0), knowing g1 and g2 -/
theorem verdict_plus :
    (QZ12.projLat F I l nd).le (K F I h1) (qe (QZ12.projLat F I l nd) (fun _ => Mp F I h1) (.atom 0)) :=
  verdict_true F I l nd (qs F I h1) (fun _ => Mp F I h1) (fun _ => (0, false)) (.atom 0) (reads_p F I h1)
    (below F I h1) (reads_p F I h1) rfl

/-- −XYIYX reads as "not" the question -/
theorem reads_m : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Mm F I h1) (fun bs => !nth bs 0) :=
  reads_flip F I l nd (qs F I h1) (has_mem F I l nd h1 true m rfl) (reads_p F I h1)
    (has_congr F l nd (has_mem F I l nd h1 false m rfl)
      (fun i j hi hj => ((neg_str F l true (yS m) m rfl) i j hi hj).symm))

/-- FALSE IN THE LATTICE: the claim "−XYIYX shows +1" (atom 0), knowing g1 and g2 -/
theorem verdict_minus :
    (QZ12.projLat F I l nd).le (K F I h1)
      ((QZ12.projLat F I l nd).neg (qe (QZ12.projLat F I l nd) (fun _ => Mm F I h1) (.atom 0))) :=
  verdict_false F I l nd (qs F I h1) (fun _ => Mm F I h1) (fun _ => (0, true)) (.atom 0) (reads_m F I h1)
    (below F I h1) (reads_p F I h1) rfl

/-- THE CHECK SEES A WRONG VERDICT: "true" for the claim with the minus sign does not pass, nor "false" for the plus -/
theorem check_sees :
    impOn (ps F I h1) (fun bs => nth bs 0) (tv (fun _ => (0, true)) (.atom 0)) = false ∧
    impOn (ps F I h1) (fun bs => nth bs 0) (fun bs => !tv (fun _ => (0, false)) (.atom 0) bs) = false := by
  constructor <;> rfl

end QZ27C

#print axioms QZ27C.product_is
#print axioms QZ27C.below
#print axioms QZ27C.verdict_plus
#print axioms QZ27C.verdict_minus
#print axioms QZ27C.check_sees
