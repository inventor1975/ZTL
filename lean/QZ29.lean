import QZ28

/-!
# QZ29 — the trace: the knowledge of a stabilizer document is NOT the zero subspace; UNDETERMINED. Zero axioms.

(2026-11-29. Written with AI: Logic1. DRAFT outside the tree; the shape was agreed with Logic2 in words the same
night. First step of part C of the QZ27 shape.)

THE GAP. A certificate of QZ27 / QZ28 says "what is known ≤ the claim". That holds for every claim when the knowledge
is the zero subspace, so it never showed the opposite verdict false. Here the kernel is given what it lacked: a number
that is zero on the zero matrix and is not zero on the knowledge.

  `trc`             the trace over the index list: the sum of the diagonal
  `trc_comm`        trc (A·B) = trc (B·A)                      (the kernel's `ZNet.S_swap`)
  `trc_anti_zero`   D·D = 1 and D·X = −(X·D)  →  trc X = 0
  `half_trc`        z the member of G (z + z = 1 + G), D·D = 1, D commutes with C, D anticommutes with G:
                    trc (C·z) + trc (C·z) = trc C              - one settled string halves the trace
  `step_ne`         … so trc C ≠ 0 → trc (C·z) ≠ 0
  `sq_str`          a Hermitian string squares to 1
  `trc_one_ne`      trc 1 ≠ 0 on the index list of a string    (by the list's own doubling, never by counting 2^n)
  `consistent`      k ≤ s and trc k ≠ 0  →  s is not below ⊥
  `excl`            s ≤ x and s ≤ ¬x  →  s ≤ ⊥                 - A PROPERTY OF THE LATTICE OF PROJECTIONS: it is proved
                    on the matrices (s = s·x = s·(1 − x) = s − s). `QZ3.NLat` has no such law, on purpose.
  `not_opposite`    s not below ⊥, s ≤ c  →  s is not below ¬c;  `not_opposite_neg` the other way round

THE ROUTE OF A CERTIFICATE. The settled strings g₁ … g_r (commuting, independent), their members z_j, and for each j a
string D_j the writer found - it anticommutes with g_j and commutes with g₁ … g_{j−1}. K₀ = ⊤, K_j = K_{j−1}·z_j (`pm`:
a product of commuting members is a member, below both). r uses of `step_ne` give trc K_r ≠ 0; K_r is below every z_j,
so below their meet - the knowledge; `consistent`. The kernel checks, per certificate, bit-row facts (`rfl`) only:
nothing of size 2^n is computed, and no sum over the 2^r products of the strings is taken.

A settled string that FOLLOWS from the earlier ones needs no step: the product so far is fixed by its matrix (QZ27S), so
it lies below that member already, and the trace is not halved.

UNDETERMINED ACROSS CONTEXTS (the second part of the file) - "what is known lies below NEITHER the claim NOR its
negation", also where a question of the claim excludes a settled answer:

  `witness_not_le`      trc (k·e) ≠ 0, k ≤ s, e ≤ ¬c  →  s is not below c.   If s ≤ c then k = k·c, and c·e = 0.
  `witness_not_le_neg`  trc (k·e) ≠ 0, k ≤ s, e ≤ c   →  s is not below ¬c
  `start_w`             trc (k·⊤) is trc k
  `step_w`              one more question z (the member of G), with a string D that anticommutes with G and commutes
                        with k and with e: trc (k·e) ≠ 0 → trc (k·(e·z)) ≠ 0        (`step_ne` with C = k·e: for D to
                        exist the string must be independent of the others as a bit-row; they need not commute)
  `keep_w`              a question whose matrix fixes k·e from the right: k·e·z = k·e, the trace stays
  `fixr_k`, `fixr_e`, `fixr_mul`, `fixr_congr`   "k·e is fixed from the right by G": by a matrix that fixes k and
                        commutes with e; by one that fixes e; by a product of two; by an equal matrix

A certificate takes two rows of signs over the claim's questions that agree with what is known - on one the claim is
true, on the other false (QZ27 reads that on the rows) - and follows trc (k·e) along each.

NOT HERE. A claim whose own questions do not commute with one another (no member e). Any probability: trc (k·e) is
trc k / 2^m on the rows that agree and 0 on the others - a count the kernel is not asked for yet. And `not_opposite`
is still not "the claim is true of the state": a document is a set of declarations.
-/

namespace QZ29
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W QZ28

variable {α : Type} (F : OF α)

/-- THE TRACE over the index list -/
def trc (l : List Nat) (A : Mat α) : α := S F l (fun i => A i i)

theorem trc_congr (l : List Nat) {A B : Mat α} (h : meq l A B) : trc F l A = trc F l B :=
  S_congr F l (fun i hi => h i i hi hi)

theorem trc_add (l : List Nat) (A B : Mat α) : trc F l (matAdd F A B) = F.add (trc F l A) (trc F l B) :=
  S_add F (fun i => A i i) (fun i => B i i) l

theorem trc_negM (l : List Nat) (A : Mat α) : trc F l (negM F A) = F.neg (trc F l A) :=
  ZNet.S_neg F (fun i => A i i) l

theorem trc_zero (l : List Nat) : trc F l (matZero F) = F.zero := S_zero F l

/-- trc (A·B) = trc (B·A) -/
theorem trc_comm (l : List Nat) (A B : Mat α) : trc F l (matMul F l A B) = trc F l (matMul F l B A) := by
  show S F l (fun i => S F l (fun k => F.mul (A i k) (B k i))) = S F l (fun j => S F l (fun i => F.mul (B j i) (A i j)))
  rw [S_swap F (fun i k => F.mul (A i k) (B k i)) l l]
  exact S_congr F l (fun j _ => S_congr F l (fun i _ => F.mul_comm _ _))

/-- only zero is its own minus -/
theorem self_neg_zero {x : α} (h : x = F.neg x) : x = F.zero :=
  dbl_cancel F (by
    show F.add x x = F.add F.zero F.zero
    rw [F.add_zero]
    exact (congrArg (F.add x) h).trans (F.add_neg x))

/-- the sum of ones over the index list of a string is not zero -/
theorem ones_ne (h1 : F.one ≠ F.zero) : ∀ Ls : List (Bool × Bool), S F (idx Ls) (fun _ => F.one) ≠ F.zero
  | [] => fun e => h1 (dbl_cancel F (by
      show F.add F.one F.one = F.add F.zero F.zero
      have e' : F.add F.one (F.add F.one F.zero) = F.zero := e
      rw [F.add_zero] at e'
      rw [F.add_zero]
      exact e'))
  | _ :: Ls => fun e => ones_ne h1 Ls (dbl_cancel F (by
      show F.add (S F (idx Ls) (fun _ => F.one)) (S F (idx Ls) (fun _ => F.one)) = F.add F.zero F.zero
      have e2 : S F (idx Ls) (fun _ => F.add F.one F.one) = F.zero :=
        (S_dbl F (fun _ => F.one) (idx Ls)).symm.trans e
      have e3 : F.add (S F (idx Ls) (fun _ => F.one)) (S F (idx Ls) (fun _ => F.one)) = F.zero :=
        (S_add F (fun _ => F.one) (fun _ => F.one) (idx Ls)).symm.trans e2
      rw [F.add_zero]
      exact e3))

/-- TRC 1 ≠ 0 on the index list of a string -/
theorem trc_one_ne (h1 : F.one ≠ F.zero) (Ls : List (Bool × Bool)) : trc F (idx Ls) (matOne F) ≠ F.zero := fun e =>
  have e0 : S F (idx Ls) (fun _ => F.one) = trc F (idx Ls) (matOne F) :=
    S_congr F (idx Ls) (fun i _ => by
      show F.one = (if i = i then F.one else F.zero)
      exact (if_pos rfl).symm)
  ones_ne F h1 Ls (e0.trans e)

variable (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l)

theorem ngc {G G' : Mat α} (e : meq l G G') : meq l (negM F G) (negM F G') :=
  fun i j hi hj => congrArg F.neg (e i j hi hj)

include hn in
theorem negM_mul (A B : Mat α) : meq l (matMul F l (negM F A) B) (negM F (matMul F l A B)) :=
  (matAlg F l hn).trans ((matAlg F l hn).mul_congr (negM_neg F l hn A) ((matAlg F l hn).refl B))
    ((matAlg F l hn).trans (QZ27A.neg_mul (matAlg F l hn) A B) ((matAlg F l hn).symm (negM_neg F l hn _)))

include hn in
theorem mul_negM (A B : Mat α) : meq l (matMul F l A (negM F B)) (negM F (matMul F l A B)) :=
  (matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl A) (negM_neg F l hn B))
    ((matAlg F l hn).trans (QZ27A.mul_neg (matAlg F l hn) A B) ((matAlg F l hn).symm (negM_neg F l hn _)))

include hn in
/-- D·D = 1 AND D·X = −(X·D): THE TRACE OF X IS ZERO.  trc X = trc (X·D·D) = trc (D·X·D) = −trc (X·D·D) = −trc X -/
theorem trc_anti_zero {D X : Mat α} (dd : meq l (matMul F l D D) (matOne F)) (ha : Anti F l D X) :
    trc F l X = F.zero :=
  have e1 : meq l (matMul F l (matMul F l X D) D) X :=
    (matAlg F l hn).trans (mat_assoc F l hn X D D)
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl X) dd) ((matAlg F l hn).mul_one X))
  have e2 : meq l (matMul F l D (matMul F l X D)) (negM F (matMul F l (matMul F l X D) D)) :=
    (matAlg F l hn).trans ((matAlg F l hn).symm (mat_assoc F l hn D X D))
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ha ((matAlg F l hn).refl D)) (negM_mul F l hn _ D))
  self_neg_zero F
    ((trc_congr F l e1).symm.trans ((trc_comm F l (matMul F l X D) D).trans ((trc_congr F l e2).trans
      ((trc_negM F l _).trans (congrArg F.neg (trc_congr F l e1))))))

/-- D commutes with C and anticommutes with G: it anticommutes with C·G -/
theorem anti_mul {D C G : Mat α} (dc : Comm (matAlg F l hn) D C) (dg : Anti F l D G) :
    Anti F l D (matMul F l C G) :=
  (matAlg F l hn).trans ((matAlg F l hn).symm (mat_assoc F l hn D C G))
    ((matAlg F l hn).trans ((matAlg F l hn).mul_congr dc ((matAlg F l hn).refl G))
      ((matAlg F l hn).trans (mat_assoc F l hn C D G)
        ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl C) dg)
          ((matAlg F l hn).trans (mul_negM F l hn C _) (ngc F l ((matAlg F l hn).symm (mat_assoc F l hn C G D)))))))

/-- ONE SETTLED STRING HALVES THE TRACE -/
theorem half_trc {C G D : Mat α} {z : QZ12.Proj F l hn} (hz : Has F l hn z G)
    (dd : meq l (matMul F l D D) (matOne F)) (dc : Comm (matAlg F l hn) D C) (dg : Anti F l D G) :
    F.add (trc F l (matMul F l C z.1)) (trc F l (matMul F l C z.1)) = trc F l C :=
  have e : meq l (matAdd F (matMul F l C z.1) (matMul F l C z.1)) (matAdd F C (matMul F l C G)) :=
    (matAlg F l hn).trans ((matAlg F l hn).symm ((matAlg F l hn).mul_add C z.1 z.1))
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl C) hz)
        ((matAlg F l hn).trans ((matAlg F l hn).mul_add C (matOne F) G)
          ((matAlg F l hn).add_congr ((matAlg F l hn).mul_one C) ((matAlg F l hn).refl _))))
  (trc_add F l _ _).symm.trans ((trc_congr F l e).trans ((trc_add F l C _).trans (by
    rw [trc_anti_zero F l hn dd (anti_mul F l hn dc dg), F.add_zero])))

/-- … so a trace that is not zero stays not zero -/
theorem step_ne {C G D : Mat α} {z : QZ12.Proj F l hn} (hz : Has F l hn z G)
    (dd : meq l (matMul F l D D) (matOne F)) (dc : Comm (matAlg F l hn) D C) (dg : Anti F l D G)
    (h : trc F l C ≠ F.zero) : trc F l (matMul F l C z.1) ≠ F.zero :=
  fun e => h ((half_trc F l hn hz dd dc dg).symm.trans (by rw [e, F.add_zero]))

/-- D commutes with G → with the member whose matrix is G -/
theorem comm_has {D G : Mat α} {z : QZ12.Proj F l hn} (hz : Has F l hn z G) (c : Comm (matAlg F l hn) D G) :
    Comm (matAlg F l hn) D z.1 :=
  have c2 : Comm (matAlg F l hn) D (matAdd F z.1 z.1) :=
    comm_congr (matAlg F l hn) ((matAlg F l hn).refl D) ((matAlg F l hn).symm hz)
      (QZ27A.comm_add (matAlg F l hn) (QZ27A.comm_one (matAlg F l hn) D) c)
  fun i j hi hj => by
    have h : F.add (matMul F l D z.1 i j) (matMul F l D z.1 i j) =
        F.add (matMul F l z.1 D i j) (matMul F l z.1 D i j) :=
      (((matAlg F l hn).mul_add D z.1 z.1) i j hi hj).symm.trans
        ((c2 i j hi hj).trans (((matAlg F l hn).add_mul z.1 z.1 D) i j hi hj))
    exact dbl_cancel F h

/-- two members whose matrices commute, commute -/
theorem comm_mem {x y : QZ12.Proj F l hn} {G H : Mat α} (hx : Has F l hn x G) (hy : Has F l hn y H)
    (c : Comm (matAlg F l hn) G H) : Comm (matAlg F l hn) x.1 y.1 :=
  comm_has F l hn hy (comm_symm (matAlg F l hn) (comm_has F l hn hx (comm_symm (matAlg F l hn) c)))

/-- THE PRODUCT OF TWO COMMUTING MEMBERS, as a member -/
def pm (x y : QZ12.Proj F l hn) (c : Comm (matAlg F l hn) x.1 y.1) : QZ12.Proj F l hn :=
  ⟨matMul F l x.1 y.1, QZ12.good_mul F l hn x.2 y.2 c⟩

theorem pm_le_l (x y : QZ12.Proj F l hn) (c : Comm (matAlg F l hn) x.1 y.1) :
    (QZ12.projLat F I l hn).le (pm F l hn x y c) x := mul_le_l (mat_assoc F l hn) x.2.pr c

theorem pm_le_r (x y : QZ12.Proj F l hn) (c : Comm (matAlg F l hn) x.1 y.1) :
    (QZ12.projLat F I l hn).le (pm F l hn x y c) y := mul_le_r (mat_assoc F l hn) y.2.pr c

/-- the whole space has a trace that is not zero -/
theorem top_ne (h1 : F.one ≠ F.zero) (Ls : List (Bool × Bool)) (hl : idx Ls = l) :
    trc F l (QZ12.projLat F I l hn).top.1 ≠ F.zero := by
  subst hl
  exact trc_one_ne F h1 Ls

include hn in
/-- a Hermitian string squares to 1, on the index list l -/
theorem sq_str (a : Bool) (Ls : List (Bool × Bool)) (hl : idx Ls = l) :
    meq l (matMul F l (Rf F a (yS Ls) Ls) (Rf F a (yS Ls) Ls)) (matOne F) := by
  subst hl
  exact R_sq F a Ls

/-- a member whose trace is not zero is not below ⊥ -/
theorem ne_bot {s : QZ12.Proj F l hn} (h : trc F l s.1 ≠ F.zero) :
    ¬ (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot := fun d =>
  h ((trc_congr F l ((matAlg F l hn).trans ((matAlg F l hn).symm d.1) (QZ27A.mul_zero (matAlg F l hn) s.1))).trans
    (trc_zero F l))

/-- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE: something with a trace lies below it -/
theorem consistent {k s : QZ12.Proj F l hn} (hk : trc F l k.1 ≠ F.zero) (ks : (QZ12.projLat F I l hn).le k s) :
    ¬ (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot :=
  fun d => ne_bot F I l hn hk ((QZ12.projLat F I l hn).le_trans ks d)

/-- IN THE LATTICE OF PROJECTIONS: below x and below ¬x → below ⊥.  s = s·x, and s = s·(1 − x) = s − s·x = s − s -/
theorem excl {s x : QZ12.Proj F l hn} (a : (QZ12.projLat F I l hn).le s x)
    (b : (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg x)) :
    (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot :=
  le_bot_of_zero F I l hn
    ((matAlg F l hn).trans ((matAlg F l hn).symm b.1)
      ((matAlg F l hn).trans ((matAlg F l hn).mul_sub s.1 (matOne F) x.1)
        ((matAlg F l hn).trans ((matAlg F l hn).sub_congr ((matAlg F l hn).mul_one s.1) a.1)
          ((matAlg F l hn).sub_self s.1))))

/-- what is known is not zero and lies below the claim: it does NOT lie below the claim's negation -/
theorem not_opposite {s c : QZ12.Proj F l hn} (hs : ¬ (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot)
    (hc : (QZ12.projLat F I l hn).le s c) : ¬ (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg c) :=
  fun h => hs (excl F I l hn hc h)

/-- … and when it lies below the negation, it does not lie below the claim -/
theorem not_opposite_neg {s c : QZ12.Proj F l hn} (hs : ¬ (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot)
    (hc : (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg c)) : ¬ (QZ12.projLat F I l hn).le s c :=
  fun h => hs (excl F I l hn h hc)

/-! ## UNDETERMINED ACROSS CONTEXTS: the trace of k·e

"I know Z, I ask X": what is known lies below neither X nor ¬X, and no consistent document answers X in addition. The
witness is not a member of the lattice but a MATRIX k·e: k the product of the settled members, e the member "the
claim's questions answer this row of signs" (they commute with one another; they need not commute with what is
settled). k·e need not be a projection; it has a trace. -/

/-- THE WITNESS: a matrix k·e with a trace, k below s and e below ¬c - then s is NOT below c -/
theorem witness_not_le {k e s c : QZ12.Proj F l hn} (ht : trc F l (matMul F l k.1 e.1) ≠ F.zero)
    (ks : (QZ12.projLat F I l hn).le k s) (ec : (QZ12.projLat F I l hn).le e ((QZ12.projLat F I l hn).neg c)) :
    ¬ (QZ12.projLat F I l hn).le s c := fun h =>
  have kc : Le (matAlg F l hn) k.1 c.1 := (QZ12.projLat F I l hn).le_trans ks h
  have ce : meq l (matMul F l c.1 e.1) (matZero F) :=
    (matAlg F l hn).sub_eq_self e.1 (matMul F l c.1 e.1)
      ((matAlg F l hn).trans
        ((matAlg F l hn).symm ((matAlg F l hn).trans ((matAlg F l hn).sub_mul (matOne F) c.1 e.1)
          ((matAlg F l hn).sub_congr ((matAlg F l hn).one_mul e.1) ((matAlg F l hn).refl _))))
        ec.2)
  have z : meq l (matMul F l k.1 e.1) (matZero F) :=
    (matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).symm kc.1) ((matAlg F l hn).refl e.1))
      ((matAlg F l hn).trans (mat_assoc F l hn k.1 c.1 e.1)
        ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl k.1) ce) (QZ27A.mul_zero (matAlg F l hn) k.1)))
  ht ((trc_congr F l z).trans (trc_zero F l))

/-- … and with e below c, s is not below ¬c -/
theorem witness_not_le_neg {k e s c : QZ12.Proj F l hn} (ht : trc F l (matMul F l k.1 e.1) ≠ F.zero)
    (ks : (QZ12.projLat F I l hn).le k s) (ec : (QZ12.projLat F I l hn).le e c) :
    ¬ (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg c) :=
  witness_not_le F I l hn ht ks ((QZ12.projLat F I l hn).le_trans ec ((QZ12.projLat F I l hn).le_nn c))

/-- the start: with no question asked, k·⊤ has the trace of k -/
theorem start_w {k : QZ12.Proj F l hn} (h : trc F l k.1 ≠ F.zero) :
    trc F l (matMul F l k.1 (QZ12.projLat F I l hn).top.1) ≠ F.zero := fun e0 =>
  h ((trc_congr F l ((matAlg F l hn).mul_one k.1)).symm.trans e0)

/-- ONE MORE QUESTION HALVES THE TRACE OF k·e -/
theorem step_w {k e z : QZ12.Proj F l hn} {G D : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) (hz : Has F l hn z G)
    (dd : meq l (matMul F l D D) (matOne F)) (dk : Comm (matAlg F l hn) D k.1) (de : Comm (matAlg F l hn) D e.1)
    (dg : Anti F l D G) (h : trc F l (matMul F l k.1 e.1) ≠ F.zero) :
    trc F l (matMul F l k.1 (pm F l hn e z c).1) ≠ F.zero := fun e0 =>
  step_ne F l hn hz dd (QZ27A.comm_mul_r (matAlg F l hn) (mat_assoc F l hn) dk de) dg h
    ((trc_congr F l (mat_assoc F l hn k.1 e.1 z.1)).trans e0)

/-- A QUESTION WHOSE MATRIX FIXES k·e FROM THE RIGHT changes nothing: k·e·z = k·e -/
theorem keep_w {k e z : QZ12.Proj F l hn} {G : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) (hz : Has F l hn z G)
    (fx : meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1))
    (h : trc F l (matMul F l k.1 e.1) ≠ F.zero) :
    trc F l (matMul F l k.1 (pm F l hn e z c).1) ≠ F.zero :=
  have e2 : meq l (matAdd F (matMul F l (matMul F l k.1 e.1) z.1) (matMul F l (matMul F l k.1 e.1) z.1))
      (matAdd F (matMul F l k.1 e.1) (matMul F l k.1 e.1)) :=
    (matAlg F l hn).trans ((matAlg F l hn).symm ((matAlg F l hn).mul_add _ z.1 z.1))
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl _) hz)
        ((matAlg F l hn).trans ((matAlg F l hn).mul_add _ (matOne F) G)
          ((matAlg F l hn).add_congr ((matAlg F l hn).mul_one _) fx)))
  have e1 : meq l (matMul F l (matMul F l k.1 e.1) z.1) (matMul F l k.1 e.1) := fun i j hi hj => by
    have h2 : F.add (matMul F l (matMul F l k.1 e.1) z.1 i j) (matMul F l (matMul F l k.1 e.1) z.1 i j) =
        F.add (matMul F l k.1 e.1 i j) (matMul F l k.1 e.1 i j) := e2 i j hi hj
    exact dbl_cancel F h2
  fun e0 => h ((trc_congr F l e1).symm.trans ((trc_congr F l (mat_assoc F l hn k.1 e.1 z.1)).trans e0))

/-! ### "k·e is fixed from the right" -/

/-- by a matrix that fixes k and commutes with e -/
theorem fixr_k {k e : QZ12.Proj F l hn} {G : Mat α} (fk : Fix F l k.1 G) (ce : Comm (matAlg F l hn) e.1 G) :
    meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1) :=
  (matAlg F l hn).trans (mat_assoc F l hn k.1 e.1 G)
    ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl k.1) ce)
      ((matAlg F l hn).trans ((matAlg F l hn).symm (mat_assoc F l hn k.1 G e.1))
        ((matAlg F l hn).mul_congr fk.2 ((matAlg F l hn).refl e.1))))

/-- by a matrix that fixes e -/
theorem fixr_e {k e : QZ12.Proj F l hn} {G : Mat α} (fe : Fix F l e.1 G) :
    meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1) :=
  (matAlg F l hn).trans (mat_assoc F l hn k.1 e.1 G) ((matAlg F l hn).mul_congr ((matAlg F l hn).refl k.1) fe.2)

include hn in
/-- by a product of two that do -/
theorem fixr_mul {X G H : Mat α} (a : meq l (matMul F l X G) X) (b : meq l (matMul F l X H) X) :
    meq l (matMul F l X (matMul F l G H)) X :=
  (matAlg F l hn).trans ((matAlg F l hn).symm (mat_assoc F l hn X G H))
    ((matAlg F l hn).trans ((matAlg F l hn).mul_congr a ((matAlg F l hn).refl H)) b)

include hn in
/-- by an equal matrix -/
theorem fixr_congr {X G G' : Mat α} (a : meq l (matMul F l X G) X) (e : meq l G G') : meq l (matMul F l X G') X :=
  (matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl X) ((matAlg F l hn).symm e)) a

end QZ29

#print axioms QZ29.trc_comm
#print axioms QZ29.trc_one_ne
#print axioms QZ29.trc_anti_zero
#print axioms QZ29.half_trc
#print axioms QZ29.step_ne
#print axioms QZ29.comm_mem
#print axioms QZ29.pm_le_l
#print axioms QZ29.pm_le_r
#print axioms QZ29.sq_str
#print axioms QZ29.top_ne
#print axioms QZ29.consistent
#print axioms QZ29.excl
#print axioms QZ29.not_opposite
#print axioms QZ29.not_opposite_neg
#print axioms QZ29.witness_not_le
#print axioms QZ29.witness_not_le_neg
#print axioms QZ29.start_w
#print axioms QZ29.step_w
#print axioms QZ29.keep_w
#print axioms QZ29.fixr_k
#print axioms QZ29.fixr_e
#print axioms QZ29.fixr_mul
#print axioms QZ29.fixr_congr
