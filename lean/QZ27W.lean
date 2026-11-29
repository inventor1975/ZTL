import QZ27S

/-!
# QZ27W — the short steps a stabilizer certificate is written in. Zero axioms.

(2026-11-29. Written with AI: Logic1. Nothing new is proved here: these are the lemmas of `QZ27A` / `QZ27S` with the
kernel's lattice, its algebra and their standing proofs filled in, so that the text a certificate writer emits
(`QZ/research/qz/qz_scert.py`) stays short and one step is one line.)
-/

namespace QZ27W
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l) (h1 : F.one ≠ F.zero)

local notation "LL" => (QZ12.projLat F I l hn)
local notation "EE" => (QZ12.projRep F I l hn)
local notation "RR" => (matAlg F l hn)

theorem ms {A B : Mat α} (e : meq l A B) : meq l B A := fun i j hi hj => (e i j hi hj).symm
theorem mt {A B C : Mat α} (e : meq l A B) (e' : meq l B C) : meq l A C :=
  fun i j hi hj => (e i j hi hj).trans (e' i j hi hj)
include hn in
theorem mm {A A' B B' : Mat α} (e : meq l A A') (e' : meq l B B') : meq l (matMul F l A B) (matMul F l A' B') :=
  (matAlg F l hn).mul_congr e e'
theorem negM_congr {G G' : Mat α} (e : meq l G G') : meq l (negM F G) (negM F G') :=
  fun i j hi hj => congrArg F.neg (e i j hi hj)

/-- a member is below itself -/
theorem le_self (z : QZ12.Proj F l hn) : (QZ12.projLat F I l hn).le z z := ⟨z.2.pr, z.2.pr⟩

/-- question k of the list reads as "sign k is yes" -/
theorem rq (ps : List (Mat α)) (k : Nat) (z : QZ12.Proj F l hn) (e : z.1 = qat RR ps k) :
    Reads RR EE ps z (fun bs => nth bs k) := by
  show (matAlg F l hn).eqv z.1 (W RR ps (fun bs => nth bs k))
  rw [e]
  exact (matAlg F l hn).symm (W_at RR ps k)

theorem rtop (ps : List (Mat α)) : Reads RR EE ps (QZ12.projLat F I l hn).top (fun _ => true) :=
  (matAlg F l hn).trans (QZ12.projRep F I l hn).top ((matAlg F l hn).symm (W_true RR ps))

theorem rneg {ps : List (Mat α)} (hq : Qs RR ps) {x : QZ12.Proj F l hn} {f : List Bool → Bool}
    (rx : Reads RR EE ps x f) : Reads RR EE ps ((QZ12.projLat F I l hn).neg x) (fun bs => !f bs) :=
  reads_neg RR (mat_assoc F l hn) EE hq rx

theorem rmeet {ps : List (Mat α)} (hq : Qs RR ps) {x y : QZ12.Proj F l hn} {f g : List Bool → Bool}
    (rx : Reads RR EE ps x f) (ry : Reads RR EE ps y g) :
    Reads RR EE ps ((QZ12.projLat F I l hn).meet x y) (fun bs => f bs && g bs) :=
  reads_meet RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq rx ry

include hn in
/-- everything is fixed by the identity string -/
theorem fixI (v : Mat α) (Ls : List (Bool × Bool)) (hl : idx Ls = l) (hI : IsI Ls) : Fix F l v (Rf F false false Ls) := by
  subst hl
  exact fix_congr F _ hn (G := matOne F) ⟨(matAlg F _ hn).one_mul v, (matAlg F _ hn).mul_one v⟩
    (fun i j hi hj => (R_one F Ls i j hI hi hj).symm)

end QZ27W

#print axioms QZ27W.mm
#print axioms QZ27W.rq
#print axioms QZ27W.rtop
#print axioms QZ27W.rneg
#print axioms QZ27W.rmeet
#print axioms QZ27W.fixI
