import QZ27P

/-!
# QZ27S — the stabilizer verdict in the kernel's own lattice, from checks on bit-rows. Zero axioms.

(2026-11-29. Written with AI: Logic1. Stage 4 of part A of QZ27: the glue of `QZ27A` (the algebra), `QZ27P` (Pauli
strings as matrices) and the kernel's lattice of all symmetric projections `QZ12.projLat`, in dimension 2·2^n.)

THE ROUTE (the judge's own criterion, `QZ/research/qz/stabilizer.py`: "the knowledge lies inside the claim's value
iff the claim is true on every row of signs that agrees with the knowledge on the common elements"):

  1. every Hermitian string is a MEMBER of the lattice (`mem`: the projection (1 + M)/2 of its matrix);
  2. the knowledge s is the lattice's meet of the settled members, so it is FIXED by each of their matrices
     (`fix_of_le`), by their products (`fix_mul`), and a product of string matrices is a string matrix (`mul_str`);
  3. a common element is also a product of the CLAIM's questions: the member "these answers agree" (`QZ27A.same`,
     built by the lattice's own ∧ ∨ ¬) has that product for its ±1 matrix (`same_has`), and reads as the parity
     function of the signs (`same_reads`);
  4. fixed by the matrix → below the member (`le_of_has`); so s lies below the meet of the members of all the
     common elements, which reads as "the row agrees with the knowledge" (χ);
  5. on the 2^r rows of signs χ → the claim's truth function: a Boolean check (`QZ27A.impOn`), and then
     `verdict_true`:  L.le s (qe L val φ)  - the kernel's lattice value of the kernel's formula. `verdict_false`
     likewise with the negation.

Nothing of size 2^n is computed: the strings are multiplied as bit-rows, the matrices only reasoned about.
NOT HERE: the certificate writer and the control on a document (the next files); the verdict "undetermined" and
any probability (part C of the shape, not built).
-/

namespace QZ27S
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l) (h1 : F.one ≠ F.zero)

local notation "LL" => (QZ12.projLat F I l hn)
local notation "EE" => (QZ12.projRep F I l hn)
local notation "RR" => (matAlg F l hn)

/-- the member z is the projection of the ±1 matrix G: z + z = 1 + G -/
def Has (z : QZ12.Proj F l hn) (G : Mat α) : Prop := meq l (matAdd F z.1 z.1) (matAdd F (matOne F) G)
/-- v is fixed by G from both sides -/
def Fix (v G : Mat α) : Prop := meq l (matMul F l G v) v ∧ meq l (matMul F l v G) v
def negM (G : Mat α) : Mat α := fun i j => F.neg (G i j)

theorem nd01 : NoDup [0, 1] :=
  ⟨fun h => (by cases h with | tail _ h' => cases h'), ⟨fun h => (by cases h), trivial⟩⟩

/-- the index list of a string has no repeats -/
theorem idx_nodup : ∀ Ls : List (Bool × Bool), NoDup (idx Ls)
  | [] => nd01
  | _ :: Ls => dbl_nodup _ (idx_nodup Ls)

/-- THE MEMBER OF A HERMITIAN STRING: sign a, letters Ls (the phase's low bit is the parity of its Y's) -/
def mem (a : Bool) (Ls : List (Bool × Bool)) (hl : idx Ls = l) : QZ12.Proj F l hn :=
  ⟨Pm F I (Rf F a (yS Ls) Ls),
   P_good F I l hn h1 (by rw [← hl]; exact R_sym F a Ls) (by rw [← hl]; exact R_sq F a Ls)⟩

theorem has_mem (a : Bool) (Ls : List (Bool × Bool)) (hl : idx Ls = l) :
    Has F l hn (mem F I l hn h1 a Ls hl) (Rf F a (yS Ls) Ls) := P_double F I l h1 _

theorem has_neg {z : QZ12.Proj F l hn} {G : Mat α} (h : Has F l hn z G) : Has F l hn ((QZ12.projLat F I l hn).neg z) (negM F G) :=
  fun i j hi hj => dbl_ng F (h i j hi hj)

theorem has_congr {z : QZ12.Proj F l hn} {G G' : Mat α} (h : Has F l hn z G) (e : meq l G G') : Has F l hn z G' :=
  fun i j hi hj => (h i j hi hj).trans (congrArg (F.add (matOne F i j)) (e i j hi hj))

/-- below a member → fixed by its matrix -/
theorem fix_of_le {s z : QZ12.Proj F l hn} {G : Mat α} (h : Has F l hn z G) (hs : (QZ12.projLat F I l hn).le s z) : Fix F l s.1 G :=
  ⟨QZ27A.fix_l RR (isOp_double F l hn h) hs, QZ27A.fix_r RR (isOp_double F l hn h) hs⟩

include hn in
theorem fix_mul {v G H : Mat α} (a : Fix F l v G) (b : Fix F l v H) : Fix F l v (matMul F l G H) :=
  ⟨QZ27A.fix_mul RR (mat_assoc F l hn) a.1 b.1, QZ27A.fix_mul_r RR (mat_assoc F l hn) a.2 b.2⟩

include hn in
theorem fix_congr {v G G' : Mat α} (a : Fix F l v G) (e : meq l G G') : Fix F l v G' :=
  ⟨(matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).symm e) ((matAlg F l hn).refl v)) a.1, (matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl v) ((matAlg F l hn).symm e)) a.2⟩

/-- fixed by a member's matrix → below the member -/
theorem le_of_has {s z : QZ12.Proj F l hn} {G : Mat α} (h : Has F l hn z G) (f : Fix F l s.1 G) : (QZ12.projLat F I l hn).le s z :=
  le_of_fix F l hn h f.1 f.2

/-- THE MEMBER "x AND y AGREE" IS THE PROJECTION OF THE PRODUCT OF THEIR MATRICES -/
theorem same_has {ps : List (Mat α)} (hq : Qs RR ps) {x y : QZ12.Proj F l hn} {G H : Mat α}
    {f g : List Bool → Bool} (hx : Has F l hn x G) (rx : Reads RR EE ps x f) (hy : Has F l hn y H)
    (ry : Reads RR EE ps y g) : Has F l hn (same LL x y) (matMul F l G H) :=
  have c : Comm RR x.1 y.1 := comm_congr RR ((matAlg F l hn).symm rx) ((matAlg F l hn).symm ry) (W_comm RR (mat_assoc F l hn) ps f g hq)
  have e := e_same RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) c
  fun i j hi hj => by
    have ee : (same LL x y).1 i j = F.add (matMul F l x.1 y.1 i j)
        (matMul F l (matSub F (matOne F) x.1) (matSub F (matOne F) y.1) i j) := e i j hi hj
    show F.add ((same LL x y).1 i j) ((same LL x y).1 i j) = F.add (matOne F i j) (matMul F l G H i j)
    rw [ee]
    exact same_double F l hn hx hy i j hi hj

/-- … and it reads as "the two signs agree" -/
theorem same_reads {ps : List (Mat α)} (hq : Qs RR ps) {x y : QZ12.Proj F l hn} {f g : List Bool → Bool}
    (rx : Reads RR EE ps x f) (ry : Reads RR EE ps y g) :
    Reads RR EE ps (same LL x y) (fun bs => (f bs && g bs) || (!f bs && !g bs)) :=
  reads_join RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq
    (reads_meet RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq rx ry)
    (reads_meet RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq
      (reads_neg RR (mat_assoc F l hn) EE hq rx) (reads_neg RR (mat_assoc F l hn) EE hq ry))

/-- two members with the same matrix are the same projection -/
theorem has_unique {z z' : QZ12.Proj F l hn} {G : Mat α} (h : Has F l hn z G) (h' : Has F l hn z' G) :
    meq l z.1 z'.1 := fun i j hi hj => dbl_cancel F ((h i j hi hj).trans (h' i j hi hj).symm)

/-- a member whose matrix is MINUS the matrix of a member that reads as f, reads as "not f" -/
theorem reads_flip {ps : List (Mat α)} (hq : Qs RR ps) {x y : QZ12.Proj F l hn} {G : Mat α} {f : List Bool → Bool}
    (hx : Has F l hn x G) (rx : Reads RR EE ps x f) (hy : Has F l hn y (negM F G)) :
    Reads RR EE ps y (fun bs => !f bs) :=
  (matAlg F l hn).trans (has_unique F l hn hy (has_neg F I l hn hx)) (reads_neg RR (mat_assoc F l hn) EE hq rx)

/-! ### strings: products, signs, commutation - on the index list l -/

theorem mul_str (a b a' b' : Bool) (Zs : List ((Bool × Bool) × (Bool × Bool))) (hl : idx (fstS Zs) = l) :
    meq l (matMul F l (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)))
      (Rf F (xor (xor (xor a a') (b && b')) (sgnS Zs)) (xor b b') (mulS Zs)) := by
  subst hl
  exact fun i j hi hj => R_mul F a b a' b' Zs i j hi hj

theorem neg_str (a b : Bool) (Ls : List (Bool × Bool)) (hl : idx Ls = l) :
    meq l (negM F (Rf F a b Ls)) (Rf F (!a) b Ls) := by
  subst hl
  exact fun i j hi hj => R_neg F a b Ls i j hi hj

theorem comm_str (a b a' b' : Bool) (Zs : List ((Bool × Bool) × (Bool × Bool))) (hl : idx (fstS Zs) = l)
    (hc : sgnS Zs = sgnS (swapS Zs)) :
    meq l (matMul F l (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs))) (matMul F l (Rf F a' b' (sndS Zs)) (Rf F a b (fstS Zs))) := by
  subst hl
  exact fun i j hi hj => R_comm F a b a' b' Zs hc i j hi hj

/-! ### the verdict -/

/-- TRUE IN THE LATTICE. s below a member z that reads as χ, and on every row of signs χ → the claim -/
theorem verdict_true {ps : List (Mat α)} (hq : Qs RR ps) (val : Nat → QZ12.Proj F l hn) (ix : Nat → Nat × Bool)
    (φ : V.Fm) (ht : Tied RR EE ps val ix φ) {s z : QZ12.Proj F l hn} {χ : List Bool → Bool} (hz : (QZ12.projLat F I l hn).le s z)
    (rz : Reads RR EE ps z χ) (hc : impOn ps χ (tv ix φ) = true) : (QZ12.projLat F I l hn).le s (qe LL val φ) :=
  (QZ12.projLat F I l hn).le_trans hz (le_congr RR ((matAlg F l hn).symm rz)
    ((matAlg F l hn).symm (reads_fm RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq val ix φ ht))
    (W_le_chk RR (mat_assoc F l hn) ps χ (tv ix φ) hq hc))

/-- FALSE IN THE LATTICE. … and on every row of signs χ → not the claim -/
theorem verdict_false {ps : List (Mat α)} (hq : Qs RR ps) (val : Nat → QZ12.Proj F l hn) (ix : Nat → Nat × Bool)
    (φ : V.Fm) (ht : Tied RR EE ps val ix φ) {s z : QZ12.Proj F l hn} {χ : List Bool → Bool} (hz : (QZ12.projLat F I l hn).le s z)
    (rz : Reads RR EE ps z χ) (hc : impOn ps χ (fun bs => !tv ix φ bs) = true) : (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg (qe LL val φ)) :=
  (QZ12.projLat F I l hn).le_trans hz (le_congr RR ((matAlg F l hn).symm rz)
    ((matAlg F l hn).symm (reads_neg RR (mat_assoc F l hn) EE hq
      (reads_fm RR (mat_assoc F l hn) EE (QZ12.proj_closed F I l hn) hq val ix φ ht)))
    (W_le_chk RR (mat_assoc F l hn) ps χ (fun bs => !tv ix φ bs) hq hc))

end QZ27S

#print axioms QZ27S.idx_nodup
#print axioms QZ27S.has_mem
#print axioms QZ27S.has_neg
#print axioms QZ27S.fix_of_le
#print axioms QZ27S.le_of_has
#print axioms QZ27S.same_has
#print axioms QZ27S.same_reads
#print axioms QZ27S.reads_flip
#print axioms QZ27S.mul_str
#print axioms QZ27S.neg_str
#print axioms QZ27S.comm_str
#print axioms QZ27S.verdict_true
#print axioms QZ27S.verdict_false
