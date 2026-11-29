import QZ27S

/-!
# QZ27C2 — second CONTROL of QZ27: a claim over TWO questions of the five-qubit code. Zero axioms.

(2026-11-29. Written with AI: Logic1. By hand; the shape the certificate writer will emit.)

Known: XYIYX shows +1 (it is g1·g2). The questions g1 = XZZXI and g2 = IXZZX are each undetermined, but

  `verdict_agree`    "g1 and g2 give the same answer"  (g1 xnor g2)   is TRUE IN THE LATTICE
  `verdict_differ`   "g1 and g2 give different answers" (g1 xor g2)   is FALSE IN THE LATTICE
  `check_sees`       the row check refuses "g1" alone, "not g1" alone, and the two verdicts swapped

The common element of the claim's group and the knowledge's is g1·g2: its member is built by the lattice's own
∧ ∨ ¬ from the members of g1 and g2 (`QZ27A.same`), and the knowledge is fixed by its matrix.
The limits of `QZ27C` hold here too: nothing says the knowledge is not the zero subspace.
-/

namespace QZ27C2
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S

def cI : Bool × Bool := (false, false)
def cX : Bool × Bool := (true, false)
def cZ : Bool × Bool := (false, true)
def cW : Bool × Bool := (true, true)
def g1 : List (Bool × Bool) := [cX, cZ, cZ, cX, cI]
def g2 : List (Bool × Bool) := [cI, cX, cZ, cZ, cX]
def m : List (Bool × Bool) := [cX, cW, cI, cW, cX]
def Zs : List ((Bool × Bool) × (Bool × Bool)) := [(cX, cI), (cZ, cX), (cZ, cZ), (cX, cZ), (cI, cX)]
def l : List Nat := idx g1
theorem nd : NoDup l := idx_nodup g1

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero)

def G1 := mem F I l nd h1 false g1 rfl
def G2 := mem F I l nd h1 false g2 rfl
/-- the knowledge: the one settled member -/
def K := mem F I l nd h1 true m rfl

def ps : List (Mat α) := [(G1 F I h1).1, (G2 F I h1).1]

/-- g1 and g2 commute (bit-rows), so their projections do -/
theorem qs : Qs (matAlg F l nd) (ps F I h1) :=
  ⟨(G1 F I h1).2.pr, ⟨P_comm F I l nd (comm_str F l false (yS g1) false (yS g2) Zs rfl rfl), trivial⟩,
   (G2 F I h1).2.pr, trivial, trivial⟩

theorem r1 : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (G1 F I h1) (fun bs => nth bs 0) :=
  (matAlg F l nd).symm (W_at (matAlg F l nd) (ps F I h1) 0)
theorem r2 : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (G2 F I h1) (fun bs => nth bs 1) :=
  (matAlg F l nd).symm (W_at (matAlg F l nd) (ps F I h1) 1)

/-- the member "g1 and g2 agree" -/
def Z := same (QZ12.projLat F I l nd) (G1 F I h1) (G2 F I h1)

/-- the knowledge lies below it: it is fixed by the matrix of g1·g2 = XYIYX -/
theorem below : (QZ12.projLat F I l nd).le (K F I h1) (Z F I h1) :=
  le_of_has F I l nd
    (same_has F I l nd (qs F I h1) (has_mem F I l nd h1 false g1 rfl) (r1 F I h1)
      (has_mem F I l nd h1 false g2 rfl) (r2 F I h1))
    (fix_congr F l nd
      (fix_of_le F I l nd (has_mem F I l nd h1 true m rfl) ⟨(K F I h1).2.pr, (K F I h1).2.pr⟩)
      (fun i j hi hj => ((mul_str F l false (yS g1) false (yS g2) Zs rfl) i j hi hj).symm))

theorem rz : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Z F I h1)
    (fun bs => (nth bs 0 && nth bs 1) || (!nth bs 0 && !nth bs 1)) :=
  same_reads F I l nd (qs F I h1) (r1 F I h1) (r2 F I h1)

def val : Nat → QZ12.Proj F l nd
  | 0 => G1 F I h1
  | _ => G2 F I h1
def ix : Nat → Nat × Bool
  | 0 => (0, false)
  | _ => (1, false)

/-- TRUE IN THE LATTICE: "g1 and g2 give the same answer", knowing XYIYX -/
theorem verdict_agree : (QZ12.projLat F I l nd).le (K F I h1)
    (qe (QZ12.projLat F I l nd) (val F I h1) (.xnor (.atom 0) (.atom 1))) :=
  verdict_true F I l nd (qs F I h1) (val F I h1) ix (.xnor (.atom 0) (.atom 1)) ⟨r1 F I h1, r2 F I h1⟩
    (below F I h1) (rz F I h1) rfl

/-- FALSE IN THE LATTICE: "g1 and g2 give different answers" -/
theorem verdict_differ : (QZ12.projLat F I l nd).le (K F I h1)
    ((QZ12.projLat F I l nd).neg (qe (QZ12.projLat F I l nd) (val F I h1) (.xor (.atom 0) (.atom 1)))) :=
  verdict_false F I l nd (qs F I h1) (val F I h1) ix (.xor (.atom 0) (.atom 1)) ⟨r1 F I h1, r2 F I h1⟩
    (below F I h1) (rz F I h1) rfl

/-- THE CHECK SEES WRONG VERDICTS -/
theorem check_sees :
    impOn (ps F I h1) (fun bs => (nth bs 0 && nth bs 1) || (!nth bs 0 && !nth bs 1)) (tv ix (.atom 0)) = false ∧
    impOn (ps F I h1) (fun bs => (nth bs 0 && nth bs 1) || (!nth bs 0 && !nth bs 1)) (fun bs => !tv ix (.atom 0) bs) = false ∧
    impOn (ps F I h1) (fun bs => (nth bs 0 && nth bs 1) || (!nth bs 0 && !nth bs 1)) (tv ix (.xor (.atom 0) (.atom 1))) = false ∧
    impOn (ps F I h1) (fun bs => (nth bs 0 && nth bs 1) || (!nth bs 0 && !nth bs 1))
      (fun bs => !tv ix (.xnor (.atom 0) (.atom 1)) bs) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end QZ27C2

#print axioms QZ27C2.qs
#print axioms QZ27C2.below
#print axioms QZ27C2.verdict_agree
#print axioms QZ27C2.verdict_differ
#print axioms QZ27C2.check_sees
