import ZNet
import ZRound
import VR.Meta.CSRNorm
import QZ7
import QZ8
import QZ10
import QZ12
import QZ14
import QZ15
import QZ17
import QZ18
import QZ20

/-!
# QZ21 — certificates with numbers beyond the rationals: data from any computable ring read into the field. Zero axioms.

(2026-11-29, queue item "certificates over Q(√2), Q(√5)". Written with AI.)

QZ18 and QZ20 check a certificate on INTEGER matrices and carry each identity to the field. That fixes the numbers to
the rationals: CHSH's 2·√2 is out of reach. Here the integers are replaced by any ring of data ζ that the kernel can
compute in and that is read into the field by a map `h` keeping +, −, · (`DRing`): every check is a computation in ζ,
every statement is about the field.

  `z2Ring`   the integers of QZ18 (pairs of naturals) - the old layer is this instance
  `ext`      THE STEP: if ζ is such a ring and w in the field has w·w = h(d), then the pairs (a, b), read a + b·w, are
             one again - so √2 over the integers, and a tower (√5, then √ of a number of that field) by repeating it
  the same lemmas as QZ18/QZ20, once for every `DRing`: a product (`lit_mul_eq`), a symmetric projection (`good_g`),
  the observable 2P − 1 (`lit_obs`), a question's projection from the document's vectors (`span_g`) or its Pauli
  matrix (`pauli_g`), the functional's operator term by term (`prod_g`, `op_g`), and its ONE value on the knowledge
  (`scalar_g`):  h(q)·⟨ψ|O|ψ⟩ = h(p)·⟨ψ|ψ⟩.

The classical side of a functional needs nothing new: QZ20's sweep over every assignment is about integers.
Not here: that different data are different numbers (needed only for a "not ≤"; for an extension it is the
irrationality of w), so the lattice steps of QZ18 (join, meet, the undetermined verdict) stay with the integers.
-/

namespace QZ21
open ZNet ZRound QZ7 QZ8 QZ10 QZ12 QZ14 QZ18

variable {α : Type} (F : OF α)

/-- DATA: a ring ζ the kernel computes in, read into the field by `h` -/
structure DRing (ζ : Type) where
  h : ζ → α
  zero : ζ
  one : ζ
  add : ζ → ζ → ζ
  sub : ζ → ζ → ζ
  mul : ζ → ζ → ζ
  ofZ : Z2 → ζ
  eqB : ζ → ζ → Bool
  h_zero : h zero = F.zero
  h_one : h one = F.one
  h_add : ∀ x y, h (add x y) = F.add (h x) (h y)
  h_sub : ∀ x y, h (sub x y) = F.add (h x) (F.neg (h y))
  h_mul : ∀ x y, h (mul x y) = F.mul (h x) (h y)
  h_ofZ : ∀ c, h (ofZ c) = zi F c
  sound : ∀ x y, eqB x y = true → h x = h y

/-- the integers of QZ18 -/
def z2Ring : DRing F Z2 where
  h := zi F
  zero := (0, 0)
  one := (1, 0)
  add := zadd
  sub := zsub
  mul := zmul
  ofZ := fun c => c
  eqB := zeqB
  h_zero := zi_zero F
  h_one := (zi_d0 F 1).trans (ZNet.zero_add F F.one)
  h_add := zi_add F
  h_sub := zi_sub F
  h_mul := zi_mul F
  h_ofZ := fun _ => rfl
  sound := fun _ _ e => zi_congr F (zeqB_sound e)

section Ring
variable (R : VR.CSR.CR α)
theorem rx1 (a b c e w : α) : R.r (R.add (R.add a c) (R.mul w (R.add b e))) (R.add (R.add a (R.mul w b)) (R.add c (R.mul w e))) := by cr_ring R
theorem rx2 (a b c e w : α) : R.r (R.add (R.add a (R.neg c)) (R.mul w (R.add b (R.neg e))))
    (R.add (R.add a (R.mul w b)) (R.neg (R.add c (R.mul w e)))) := by cr_ring R
theorem rx3 (a b c e w : α) : R.r (R.add (R.add (R.mul a c) (R.mul (R.mul w w) (R.mul b e))) (R.mul w (R.add (R.mul a e) (R.mul b c))))
    (R.mul (R.add a (R.mul w b)) (R.add c (R.mul w e))) := by cr_ring R
end Ring

theorem ix1 (a b c e w : α) : F.add (F.add a c) (F.mul w (F.add b e)) = F.add (F.add a (F.mul w b)) (F.add c (F.mul w e)) := rx1 (QZ15.ofCR F) a b c e w
theorem ix2 (a b c e w : α) : F.add (F.add a (F.neg c)) (F.mul w (F.add b (F.neg e))) =
    F.add (F.add a (F.mul w b)) (F.neg (F.add c (F.mul w e))) := rx2 (QZ15.ofCR F) a b c e w
theorem ix3 (a b c e w : α) : F.add (F.add (F.mul a c) (F.mul (F.mul w w) (F.mul b e))) (F.mul w (F.add (F.mul a e) (F.mul b c))) =
    F.mul (F.add a (F.mul w b)) (F.add c (F.mul w e)) := rx3 (QZ15.ofCR F) a b c e w

/-- THE STEP: a root added to the data. A pair (a, b) is read a + b·w, where w·w = h(d) -/
def ext {ζ : Type} (R : DRing F ζ) (d : ζ) (w : α) (hw : F.mul w w = R.h d) : DRing F (ζ × ζ) where
  h := fun x => F.add (R.h x.1) (F.mul w (R.h x.2))
  zero := (R.zero, R.zero)
  one := (R.one, R.zero)
  add := fun x y => (R.add x.1 y.1, R.add x.2 y.2)
  sub := fun x y => (R.sub x.1 y.1, R.sub x.2 y.2)
  mul := fun x y => (R.add (R.mul x.1 y.1) (R.mul d (R.mul x.2 y.2)), R.add (R.mul x.1 y.2) (R.mul x.2 y.1))
  ofZ := fun c => (R.ofZ c, R.zero)
  eqB := fun x y => R.eqB x.1 y.1 && R.eqB x.2 y.2
  h_zero := by
    show F.add (R.h R.zero) (F.mul w (R.h R.zero)) = F.zero
    rw [R.h_zero, F.mul_zero, F.add_zero]
  h_one := by
    show F.add (R.h R.one) (F.mul w (R.h R.zero)) = F.one
    rw [R.h_one, R.h_zero, F.mul_zero, F.add_zero]
  h_add := fun x y => by
    show F.add (R.h (R.add x.1 y.1)) (F.mul w (R.h (R.add x.2 y.2))) = _
    rw [R.h_add, R.h_add]
    exact ix1 F _ _ _ _ w
  h_sub := fun x y => by
    show F.add (R.h (R.sub x.1 y.1)) (F.mul w (R.h (R.sub x.2 y.2))) = _
    rw [R.h_sub, R.h_sub]
    exact ix2 F _ _ _ _ w
  h_mul := fun x y => by
    show F.add (R.h (R.add (R.mul x.1 y.1) (R.mul d (R.mul x.2 y.2)))) (F.mul w (R.h (R.add (R.mul x.1 y.2) (R.mul x.2 y.1)))) = _
    rw [R.h_add, R.h_add, R.h_mul, R.h_mul, R.h_mul, R.h_mul, R.h_mul, ← hw]
    exact ix3 F _ _ _ _ w
  h_ofZ := fun c => by
    show F.add (R.h (R.ofZ c)) (F.mul w (R.h R.zero)) = zi F c
    rw [R.h_ofZ, R.h_zero, F.mul_zero, F.add_zero]
  sound := fun x y e => by
    have e' := QZ17.C2.band _ _ e
    show F.add (R.h x.1) (F.mul w (R.h x.2)) = F.add (R.h y.1) (F.mul w (R.h y.2))
    rw [R.sound _ _ e'.1, R.sound _ _ e'.2]

/-- in the first step over the integers, the datum ((k, 0), (0, 0)) is the natural number k -/
theorem ext_h_nat (d : Z2) (w : α) (hw : F.mul w w = (z2Ring F).h d) (k : Nat) :
    (ext F (z2Ring F) d w hw).h ((k, 0), (0, 0)) = nat F k := by
  show F.add (zi F (k, 0)) (F.mul w (zi F (0, 0))) = nat F k
  rw [zi_d0, zi_zero, F.mul_zero, F.add_zero]

/-- a matrix of data written by its rows; a vector by its entries -/
def grows {ζ : Type} (z : ζ) (r : List (List ζ)) : Nat → Nat → ζ := fun i j => nthD z (nthD [] r i) j
def gents {ζ : Type} (z : ζ) (r : List ζ) : Nat → ζ := fun i => nthD z r i

/-! ### matrices of data and what they stand for -/

variable {ζ : Type} (R : DRing F ζ) (I : Inv F) (l : List Nat) (hn : NoDup l)

abbrev GM (ζ : Type) := Nat → Nat → ζ
abbrev GV (ζ : Type) := Nat → ζ

def gS : List Nat → (Nat → ζ) → ζ
  | [], _ => R.zero
  | k :: l, f => R.add (f k) (gS l f)

theorem h_S (f : Nat → ζ) : ∀ l, R.h (gS F R l f) = S F l (fun k => R.h (f k))
  | [] => R.h_zero
  | k :: l => by
      show R.h (R.add (f k) (gS F R l f)) = F.add (R.h (f k)) (S F l (fun k => R.h (f k)))
      rw [R.h_add, h_S f l]

def gmm (l : List Nat) (A B : GM ζ) : GM ζ := fun i j => gS F R l (fun k => R.mul (A i k) (B k j))
def gmv (l : List Nat) (A : GM ζ) (v : GV ζ) : GV ζ := fun i => gS F R l (fun k => R.mul (A i k) (v k))
def gaddM (A B : GM ζ) : GM ζ := fun i j => R.add (A i j) (B i j)
def gscM (c : ζ) (A : GM ζ) : GM ζ := fun i j => R.mul c (A i j)
/-- c times the identity -/
def gone (c : ζ) : GM ζ := fun i j => if i = j then c else R.zero
def gtr (A : GM ζ) : GM ζ := fun i j => A j i
/-- the same matrix in the field -/
def GEq (l : List Nat) (A B : GM ζ) : Prop := ∀ i j, List.Mem i l → List.Mem j l → R.h (A i j) = R.h (B i j)
def gchk (l : List Nat) (A B : GM ζ) : Bool := QZ17.C2.allB l (fun i => QZ17.C2.allB l (fun j => R.eqB (A i j) (B i j)))
def gvchk (l : List Nat) (u v : GV ζ) : Bool := QZ17.C2.allB l (fun i => R.eqB (u i) (v i))

theorem gchk_sound {l : List Nat} {A B : GM ζ} (h : gchk F R l A B = true) : GEq F R l A B := fun i j hi hj =>
  R.sound _ _ (QZ17.C2.allB_sound l _ (QZ17.C2.allB_sound l _ h i hi) j hj)

variable (dz : ζ) (hd : R.h dz ≠ F.zero)

/-- 1/d, for the common denominator d (a datum) -/
def sc : α := I.inv (R.h dz)
/-- THE MATRIX A CERTIFICATE NAMES: (1/d)·N -/
def lit (N : GM ζ) : Mat α := fun i j => F.mul (sc F R I dz) (R.h (N i j))
def lit2 (N : GM ζ) : Mat α := fun i j => F.mul (F.mul (sc F R I dz) (sc F R I dz)) (R.h (N i j))
def gvec (v : GV ζ) : Vec α := fun i => R.h (v i)
def svec (v : GV ζ) : Vec α := fun i => F.mul (sc F R I dz) (R.h (v i))
/-- a matrix of data as it is (an observable) -/
def gmat (N : GM ζ) : Mat α := fun i j => R.h (N i j)

include hd in
theorem sc_mul : F.mul (sc F R I dz) (R.h dz) = F.one := by
  rw [F.mul_comm]
  exact I.mul_inv hd

theorem mul_lit (A B : GM ζ) : meq l (matMul F l (lit F R I dz A) (lit F R I dz B)) (lit2 F R I dz (gmm F R l A B)) := fun i j _ _ => by
  show S F l (fun k => F.mul (F.mul (sc F R I dz) (R.h (A i k))) (F.mul (sc F R I dz) (R.h (B k j)))) =
    F.mul (F.mul (sc F R I dz) (sc F R I dz)) (R.h (gS F R l (fun k => R.mul (A i k) (B k j))))
  rw [h_S, ← S_mul F (F.mul (sc F R I dz) (sc F R I dz)) (fun k => R.h (R.mul (A i k) (B k j))) l]
  exact S_congr F l (fun k _ => by
    show F.mul (F.mul (sc F R I dz) (R.h (A i k))) (F.mul (sc F R I dz) (R.h (B k j))) =
      F.mul (F.mul (sc F R I dz) (sc F R I dz)) (R.h (R.mul (A i k) (B k j)))
    rw [R.h_mul]
    exact i4 F _ _ _)

include hd in
theorem lit2_eq {X C : GM ζ} (h : GEq F R l X (gscM F R dz C)) : meq l (lit2 F R I dz X) (lit F R I dz C) := fun i j hi hj => by
  have h' : R.h (X i j) = R.h (R.mul dz (C i j)) := h i j hi hj
  show F.mul (F.mul (sc F R I dz) (sc F R I dz)) (R.h (X i j)) = F.mul (sc F R I dz) (R.h (C i j))
  rw [h', R.h_mul, i5, sc_mul F R I dz hd, ZRound.one_mul]

include hd in
/-- A PRODUCT, CHECKED ON DATA: N_A·N_B = d·N_C gives A·B = C -/
theorem lit_mul_eq {A B C : GM ζ} (h : GEq F R l (gmm F R l A B) (gscM F R dz C)) :
    meq l (matMul F l (lit F R I dz A) (lit F R I dz B)) (lit F R I dz C) := fun i j hi hj =>
  (mul_lit F R I l dz A B i j hi hj).trans (lit2_eq F R I l dz hd h i j hi hj)

theorem lit_congr {N N' : GM ζ} (h : GEq F R l N N') : meq l (lit F R I dz N) (lit F R I dz N') := fun i j hi hj =>
  congrArg (F.mul (sc F R I dz)) (h i j hi hj)

include hd in
theorem sc_one (i j : Nat) : F.mul (sc F R I dz) (R.h (gone F R dz i j)) = matOne F i j := by
  show F.mul (sc F R I dz) (R.h (if i = j then dz else R.zero)) = (if i = j then F.one else F.zero)
  match Nat.decEq i j with
  | isTrue h => rw [if_pos h, if_pos h, sc_mul F R I dz hd]
  | isFalse h => rw [if_neg h, if_neg h, R.h_zero, F.mul_zero]

theorem h_one_mat (i j : Nat) : R.h (gone F R R.one i j) = matOne F i j := by
  show R.h (if i = j then R.one else R.zero) = (if i = j then F.one else F.zero)
  match Nat.decEq i j with
  | isTrue h => rw [if_pos h, if_pos h, R.h_one]
  | isFalse h => rw [if_neg h, if_neg h, R.h_zero]

include hd in
theorem lit_one {N : GM ζ} (h : GEq F R l N (gone F R dz)) : meq l (lit F R I dz N) (matOne F) := fun i j hi hj => by
  show F.mul (sc F R I dz) (R.h (N i j)) = matOne F i j
  rw [h i j hi hj, sc_one F R I dz hd]

/-- a symmetric projection: Nᵀ = N and N·N = d·N -/
def goodB (l : List Nat) (N : GM ζ) : Bool := gchk F R l (gtr N) N && gchk F R l (gmm F R l N N) (gscM F R dz N)

include hd in
theorem good_g {N : GM ζ} (h : goodB F R dz l N = true) : Good F l hn (lit F R I dz N) :=
  have h' := QZ17.C2.band _ _ h
  ⟨fun i j hi hj => congrArg (F.mul (sc F R I dz)) (gchk_sound F R h'.1 j i hj hi),
   lit_mul_eq F R I l dz hd (gchk_sound F R h'.2)⟩

/-! ### the functional's operator, on data -/

/-- 2N − d·1: the observable of the projection (1/d)·N, times d -/
def gobs (N : GM ζ) : GM ζ := fun i j => R.sub (R.add (N i j) (N i j)) (gone F R dz i j)

include hd in
theorem lit_obs (N : GM ζ) : meq l (lit F R I dz (gobs F R dz N)) (QZ20.obs F (lit F R I dz N)) := fun i j _ _ => by
  show F.mul (sc F R I dz) (R.h (R.sub (R.add (N i j) (N i j)) (gone F R dz i j))) =
    F.add (F.add (F.mul (sc F R I dz) (R.h (N i j))) (F.mul (sc F R I dz) (R.h (N i j)))) (F.neg (matOne F i j))
  rw [R.h_sub, ← i7, R.h_add, F.mul_add, sc_one F R I dz hd]

theorem lit_add (A B : GM ζ) : meq l (matAdd F (lit F R I dz A) (lit F R I dz B)) (lit F R I dz (gaddM F R A B)) := fun i j _ _ => by
  show F.add (F.mul (sc F R I dz) (R.h (A i j))) (F.mul (sc F R I dz) (R.h (B i j))) = F.mul (sc F R I dz) (R.h (R.add (A i j) (B i j)))
  rw [R.h_add, F.mul_add]

theorem lit_smul (c : Z2) (N : GM ζ) : meq l (QZ20.smul F (zi F c) (lit F R I dz N)) (lit F R I dz (gscM F R (R.ofZ c) N)) := fun i j _ _ => by
  show F.mul (zi F c) (F.mul (sc F R I dz) (R.h (N i j))) = F.mul (sc F R I dz) (R.h (R.mul (R.ofZ c) (N i j)))
  rw [R.h_mul, R.h_ofZ, QZ20.mul_left_comm]

include hd in
theorem prod_nil (env : Nat → Mat α) : meq l (QZ20.prodM F l env []) (lit F R I dz (gone F R dz)) := fun i j hi hj =>
  (lit_one F R I l dz hd (fun _ _ _ _ => rfl) i j hi hj).symm

include hn hd in
/-- one more factor: N_A·N_R = d·N_R' gives A·R = R' -/
theorem prod_g {env : Nat → Mat α} {i : Nat} {is : List Nat} {A Rm R' : GM ζ} (hA : meq l (env i) (lit F R I dz A))
    (hR : meq l (QZ20.prodM F l env is) (lit F R I dz Rm)) (h : gchk F R l (gmm F R l A Rm) (gscM F R dz R') = true) :
    meq l (QZ20.prodM F l env (i :: is)) (lit F R I dz R') :=
  (matAlg F l hn).trans ((matAlg F l hn).mul_congr hA hR) (lit_mul_eq F R I l dz hd (gchk_sound F R h))

theorem op_nil (env : Nat → Mat α) : meq l (QZ20.opE F l env []) (lit F R I dz (fun _ _ => R.zero)) := fun i j _ _ => by
  show F.zero = F.mul (sc F R I dz) (R.h R.zero)
  rw [R.h_zero, F.mul_zero]

include hn in
/-- one more term: N_S' = c·N_T + N_S -/
theorem op_g {env : Nat → Mat α} {t : Z2 × List Nat} {ts : List (Z2 × List Nat)} {T Sm S' : GM ζ}
    (hT : meq l (QZ20.prodM F l env t.2) (lit F R I dz T)) (hS : meq l (QZ20.opE F l env ts) (lit F R I dz Sm))
    (h : gchk F R l S' (gaddM F R (gscM F R (R.ofZ t.1) T) Sm) = true) : meq l (QZ20.opE F l env (t :: ts)) (lit F R I dz S') := by
  have e1 : meq l (QZ20.smul F (zi F t.1) (QZ20.prodM F l env t.2)) (lit F R I dz (gscM F R (R.ofZ t.1) T)) := fun i j hi hj => by
    show F.mul (zi F t.1) (QZ20.prodM F l env t.2 i j) = lit F R I dz (gscM F R (R.ofZ t.1) T) i j
    rw [hT i j hi hj]
    exact lit_smul F R I l dz t.1 T i j hi hj
  exact (matAlg F l hn).trans ((matAlg F l hn).add_congr e1 hS)
    ((matAlg F l hn).trans (lit_add F R I l dz _ _) ((matAlg F l hn).symm (lit_congr F R I l dz (gchk_sound F R h))))

/-- N_O·N_K = d·N_T, N_K·N_T = d·N_W, and q·N_W = p·N_K: P·O·P = (p/q)·P on data -/
def scalarB (l : List Nat) (NK NO NT NW : GM ζ) (p q : ζ) : Bool :=
  gchk F R l (gmm F R l NO NK) (gscM F R dz NT) && gchk F R l (gmm F R l NK NT) (gscM F R dz NW) &&
    gchk F R l (gscM F R q NW) (gscM F R p NK)

include hn hd in
/-- THE QUANTUM VALUE, CHECKED ON DATA: h(q)·⟨ψ|O|ψ⟩ = h(p)·⟨ψ|ψ⟩ in every state ψ of the knowledge -/
theorem scalar_g {NK NO NT NW : GM ζ} {p q : ζ} {O : Mat α} (GK : goodB F R dz l NK = true)
    (hO : meq l O (lit F R I dz NO)) (h : scalarB F R dz l NK NO NT NW p q = true) {ψ : Vec α}
    (hψ : veq l (mv F l (lit F R I dz NK) ψ) ψ) : F.mul (R.h q) (qf F l O ψ) = F.mul (R.h p) (ip F l ψ ψ) := by
  have h' := band3 _ _ _ h
  have e1 : meq l (matMul F l (lit F R I dz NO) (lit F R I dz NK)) (lit F R I dz NT) := lit_mul_eq F R I l dz hd (gchk_sound F R h'.1)
  have e2 : meq l (matMul F l (lit F R I dz NK) (lit F R I dz NT)) (lit F R I dz NW) := lit_mul_eq F R I l dz hd (gchk_sound F R h'.2.1)
  have hW : meq l (matMul F l (lit F R I dz NK) (matMul F l (lit F R I dz NO) (lit F R I dz NK))) (lit F R I dz NW) :=
    (matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl _) e1) e2
  have hab : ∀ i j, List.Mem i l → List.Mem j l →
      F.mul (R.h q) (lit F R I dz NW i j) = F.mul (R.h p) (lit F R I dz NK i j) := fun i j hi hj => by
    have z : R.h (R.mul q (NW i j)) = R.h (R.mul p (NK i j)) := gchk_sound F R h'.2.2 i j hi hj
    show F.mul (R.h q) (F.mul (sc F R I dz) (R.h (NW i j))) = F.mul (R.h p) (F.mul (sc F R I dz) (R.h (NK i j)))
    rw [QZ20.mul_left_comm, ← R.h_mul, z, R.h_mul, QZ20.mul_left_comm]
  rw [QZ20.qf_congr F l hO ψ]
  exact QZ20.scalar_on F l hn (good_g F R I l hn dz hd GK) hW hab hψ

include hn hd in
/-- when nothing is settled the knowledge is everything: every ψ is held -/
theorem held_all {NK : GM ζ} (h : gchk F R l NK (gone F R dz) = true) (ψ : Vec α) : veq l (mv F l (lit F R I dz NK) ψ) ψ := fun i hi =>
  (mv_congr F l (lit_one F R I l dz hd (gchk_sound F R h)) (fun _ _ => rfl) i hi).trans (QZ20.mv_one F l hn ψ i hi)

/-! ### the questions, on data -/

/-- a Pauli question: 2·N = d·(1 + O) -/
def pauliB (l : List Nat) (N O : GM ζ) : Bool :=
  goodB F R dz l N && gchk F R l (gaddM F R N N) (gscM F R dz (gaddM F R (gone F R R.one) O))

include hn hd in
theorem pauli_g {N O : GM ζ} (h : pauliB F R dz l N O = true) :
    meq l (matAdd F (lit F R I dz N) (lit F R I dz N)) (matAdd F (matOne F) (gmat F R O)) ∧
    meq l (matMul F l (matAdd F (matOne F) (gmat F R O)) (lit F R I dz N)) (matAdd F (lit F R I dz N) (lit F R I dz N)) := by
  have h' := QZ17.C2.band _ _ h
  have e : meq l (matAdd F (lit F R I dz N) (lit F R I dz N)) (matAdd F (matOne F) (gmat F R O)) := fun i j hi hj => by
    have hz : R.h (R.add (N i j) (N i j)) = R.h (R.mul dz (R.add (gone F R R.one i j) (O i j))) := gchk_sound F R h'.2 i j hi hj
    show F.add (F.mul (sc F R I dz) (R.h (N i j))) (F.mul (sc F R I dz) (R.h (N i j))) = F.add (matOne F i j) (R.h (O i j))
    rw [← F.mul_add, ← R.h_add, hz, R.h_mul, ← F.mul_assoc, sc_mul F R I dz hd, ZRound.one_mul, R.h_add, h_one_mat]
  exact ⟨e, pauli_cert F l hn (good_g F R I l hn dz hd h'.1) e⟩

def gcomb : List (GV ζ × GV ζ) → GM ζ
  | [] => fun _ _ => R.zero
  | vw :: ps => fun i j => R.add (R.mul (vw.1 i) (vw.2 j)) (gcomb ps i j)

def gpairs : List (GV ζ × GV ζ) → List (Vec α × Vec α)
  | [] => []
  | vw :: ps => (gvec F R vw.1, svec F R I dz vw.2) :: gpairs ps

/-- the document's vectors (data) -/
def gvecs : List (GV ζ × GV ζ) → List (Vec α)
  | [] => []
  | vw :: ps => gvec F R vw.1 :: gvecs ps

theorem fsts_gpairs : ∀ ps : List (GV ζ × GV ζ), fsts (gpairs F R I dz ps) = gvecs F R ps
  | [] => rfl
  | vw :: ps => congrArg (fun t => gvec F R vw.1 :: t) (fsts_gpairs ps)

theorem comb_g : ∀ (ps : List (GV ζ × GV ζ)) (i j : Nat),
    comb F (gpairs F R I dz ps) i j = F.mul (sc F R I dz) (R.h (gcomb F R ps i j))
  | [], _, _ => by
      show F.zero = F.mul (sc F R I dz) (R.h R.zero)
      rw [R.h_zero, F.mul_zero]
  | vw :: ps, i, j => by
      show F.add (F.mul (R.h (vw.1 i)) (F.mul (sc F R I dz) (R.h (vw.2 j)))) (comb F (gpairs F R I dz ps) i j) =
        F.mul (sc F R I dz) (R.h (R.add (R.mul (vw.1 i) (vw.2 j)) (gcomb F R ps i j)))
      rw [comb_g ps i j, R.h_add, R.h_mul]
      exact i10 F _ _ _ _

def gfixB (l : List Nat) (N : GM ζ) : List (GV ζ × GV ζ) → Bool
  | [] => true
  | vw :: ps => gvchk F R l (gmv F R l N vw.1) (fun i => R.mul dz (vw.1 i)) && gfixB l N ps

include hd in
theorem lit_mv {N : GM ζ} {v : GV ζ} (h : gvchk F R l (gmv F R l N v) (fun i => R.mul dz (v i)) = true) :
    veq l (mv F l (lit F R I dz N) (gvec F R v)) (gvec F R v) := fun i hi => by
  have hz : R.h (gS F R l (fun k => R.mul (N i k) (v k))) = R.h (R.mul dz (v i)) := R.sound _ _ (QZ17.C2.allB_sound l _ h i hi)
  show S F l (fun k => F.mul (F.mul (sc F R I dz) (R.h (N i k))) (R.h (v k))) = R.h (v i)
  have e : S F l (fun k => F.mul (F.mul (sc F R I dz) (R.h (N i k))) (R.h (v k))) =
      S F l (fun k => F.mul (sc F R I dz) (R.h (R.mul (N i k) (v k)))) :=
    S_congr F l (fun k _ => by
      show F.mul (F.mul (sc F R I dz) (R.h (N i k))) (R.h (v k)) = F.mul (sc F R I dz) (R.h (R.mul (N i k) (v k)))
      rw [R.h_mul, F.mul_assoc])
  rw [e, S_mul F (sc F R I dz) (fun k => R.h (R.mul (N i k) (v k))) l, ← h_S, hz, R.h_mul, ← F.mul_assoc,
    sc_mul F R I dz hd, ZRound.one_mul]

include hd in
theorem fixed_g {N : GM ζ} : ∀ ps : List (GV ζ × GV ζ), gfixB F R dz l N ps = true → FixedFst F l (lit F R I dz N) (gpairs F R I dz ps)
  | [], _ => True.intro
  | _ :: ps, h =>
      have h' := QZ17.C2.band _ _ h
      ⟨lit_mv F R I l dz hd h'.1, fixed_g ps h'.2⟩

/-- a subspace question: N a symmetric projection (times d), holds every vector, and N = Σ_t v_t·w_tᵀ on data -/
def spanB (l : List Nat) (N : GM ζ) (ps : List (GV ζ × GV ζ)) : Bool :=
  goodB F R dz l N && gfixB F R dz l N ps && gchk F R l N (gcomb F R ps)

include hn hd in
/-- A SUBSPACE QUESTION, CHECKED: the matrix is the kernel's projection of the document's vectors -/
theorem span_g {N : GM ζ} {ps : List (GV ζ × GV ζ)} (h : spanB F R dz l N ps = true) :
    meq l (lit F R I dz N) (projOf F I l (gvecs F R ps)) := by
  have h' := band3 _ _ _ h
  have hc : meq l (lit F R I dz N) (comb F (gpairs F R I dz ps)) := fun i j hi hj => by
    show F.mul (sc F R I dz) (R.h (N i j)) = comb F (gpairs F R I dz ps) i j
    rw [comb_g, gchk_sound F R h'.2.2 i j hi hj]
  have r := projOf_cert F I l hn (gpairs F R I dz ps) (good_g F R I l hn dz hd h'.1) (fixed_g F R I l dz hd ps h'.2.1) hc
  rw [fsts_gpairs] at r
  exact r

end QZ21

#print axioms QZ21.z2Ring
#print axioms QZ21.ext
#print axioms QZ21.ext_h_nat
#print axioms QZ21.lit_mul_eq
#print axioms QZ21.good_g
#print axioms QZ21.lit_obs
#print axioms QZ21.prod_g
#print axioms QZ21.op_g
#print axioms QZ21.scalar_g
#print axioms QZ21.held_all
#print axioms QZ21.pauli_g
#print axioms QZ21.span_g
