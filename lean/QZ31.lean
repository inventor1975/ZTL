import QZ15

/-!
# QZ31 — Peres' criterion for two qubits: a separable state has a positive partial transpose. Zero axioms.

(2026-12-17. Written with AI: Logik2, item 4 of the certificates for the QZ judge's new layers. Logik1's witness
certificate `qz_wcert` (qz-private 9819cf7) checks the arithmetic of `F = v'·ρ^TB·v < 0` on integers and says in words
"NOT a theorem here: Peres' criterion". This file is that theorem.)

Over ANY ordered field of the kernel (`ZNet.OF`); a complex number is a pair (re, im); a two-qubit operator is given by
its entries ⟨ik|ρ|jl⟩, i, k, j, l ∈ {0, 1} (i, j the first qubit, k, l the second).

  `pt ρ`            the partial transpose on the second qubit: (pt ρ)(ik, jl) = ρ(il, jk)
  `form v ρ`        F(v, ρ) = Σ conj(v_ik) · ρ(ik, jl) · v_jl
  `form_pt_prod`    P1: for a product of pure states ρ = (a a†) ⊗ (b b†), F(v, pt ρ) = conj(W)·W with
                    W = Σ conj(a_j)·b_l·v_jl — so its real part is |W|² and its imaginary part is 0
  `form_add`, `form_smul`, `form_zero`
                    P2: F(v, ·) is additive and takes a real factor out — the witness is LINEAR in the operator, which is
                    what makes entangle.py's weights w_P = (1/4)·F(v, pt P) exact
  `peres`           P3: for ρ = Σ p_m·(a_m a_m†) ⊗ (b_m b_m†) with every p_m ≥ 0, 0 ≤ Re F(v, pt ρ) for EVERY v
  `bell_value`      P4: for 2·|Φ+⟩⟨Φ+| and v = |01⟩ − |10⟩, F(v, pt ρ) = −2
  `bell_entangled`  so (one ≠ zero) |Φ+⟩⟨Φ+| agrees on its sixteen entries with NO separable mixture

The ring identities are discharged by the kernel's normaliser (`cr_ring`) over an abstract ring of the normaliser
(`VR.CSR.CR`), the field plugged in by `QZ15.ofCR` — the identity of P1 is split in two (one term, then the double sum),
because the normaliser's recursion does not reach the whole sixteen-term identity at once (MEASURED: maximum recursion
depth on the one-shot form; the two halves check in seconds).

NOT here: a converse (a positive partial transpose does not make a state separable beyond 2×3); that the search for v
is good (any v gives a true inequality, a bad one only shows nothing); the probability rule (a premise of qz_wcert).
Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 36 (commit 47575c3).
-/

namespace QZ31

variable {α : Type}

/-- a complex number over the field: re + im·i -/
structure Cx (α : Type) where
  re : α
  im : α

theorem cx_ext {z w : Cx α} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; cases h1; cases h2; rfl

/-- an operator of two qubits by its entries ⟨ik|ρ|jl⟩ -/
def Op (α : Type) := Nat → Nat → Nat → Nat → Cx α

/-- the partial transpose on the second qubit -/
def pt (r : Op α) : Op α := fun i k j l => r i l j k

section Ring
variable (R : VR.CSR.CR α)

def cadd (z w : Cx α) : Cx α := ⟨R.add z.re w.re, R.add z.im w.im⟩
def cmul (z w : Cx α) : Cx α :=
  ⟨R.add (R.mul z.re w.re) (R.neg (R.mul z.im w.im)), R.add (R.mul z.re w.im) (R.mul z.im w.re)⟩
def cj (z : Cx α) : Cx α := ⟨z.re, R.neg z.im⟩
/-- a real factor -/
def csc (p : α) (z : Cx α) : Cx α := ⟨R.mul p z.re, R.mul p z.im⟩
def czero : Cx α := ⟨R.zero, R.zero⟩
/-- Σ over the two qubit values of two indices -/
def s2 (f : Nat → Nat → Cx α) : Cx α := cadd R (cadd R (f 0 0) (f 0 1)) (cadd R (f 1 0) (f 1 1))
/-- equality of the two parts in the ring of the normaliser -/
def CEq (z w : Cx α) : Prop := R.r z.re w.re ∧ R.r z.im w.im

/-- F(v, ρ) = Σ conj(v_ik)·ρ(ik, jl)·v_jl -/
def form (v : Nat → Nat → Cx α) (r : Op α) : Cx α :=
  s2 R (fun i k => s2 R (fun j l => cmul R (cmul R (cj R (v i k)) (r i k j l)) (v j l)))

/-- (a a†) ⊗ (b b†) -/
def prod (a b : Nat → Cx α) : Op α := fun i k j l =>
  cmul R (cmul R (a i) (cj R (a j))) (cmul R (b k) (cj R (b l)))
def radd (r s : Op α) : Op α := fun i k j l => cadd R (r i k j l) (s i k j l)
def rsc (p : α) (r : Op α) : Op α := fun i k j l => csc R p (r i k j l)
def rzero : Op α := fun _ _ _ _ => czero R

/-- a separable mixture Σ p_m·(a_m a_m†) ⊗ (b_m b_m†) -/
def mix : List (α × (Nat → Cx α) × (Nat → Cx α)) → Op α
  | [] => rzero R
  | x :: L => radd R (rsc R x.1 (prod R x.2.1 x.2.2)) (mix L)

/-- the amplitude of v on (a ⊗ conj b): y_jl = conj(a_j)·b_l·v_jl, W = Σ y -/
def yv (v : Nat → Nat → Cx α) (a b : Nat → Cx α) : Nat → Nat → Cx α := fun j l => cmul R (cmul R (cj R (a j)) (b l)) (v j l)

theorem ceq_trans {x y z : Cx α} (h : CEq R x y) (k : CEq R y z) : CEq R x z := ⟨R.trans h.1 k.1, R.trans h.2 k.2⟩
theorem cadd_congr {z z' w w' : Cx α} (h : CEq R z z') (k : CEq R w w') : CEq R (cadd R z w) (cadd R z' w') :=
  ⟨R.add_congr h.1 k.1, R.add_congr h.2 k.2⟩

theorem s2_congr (f g : Nat → Nat → Cx α) (h00 : CEq R (f 0 0) (g 0 0)) (h01 : CEq R (f 0 1) (g 0 1))
    (h10 : CEq R (f 1 0) (g 1 0)) (h11 : CEq R (f 1 1) (g 1 1)) : CEq R (s2 R f) (s2 R g) :=
  cadd_congr R (cadd_congr R h00 h01) (cadd_congr R h10 h11)

/-- a double sum depends only on the sixteen qubit values -/
theorem s22_congr (f g : Nat → Nat → Nat → Nat → Cx α)
    (h : ∀ i k j l, i < 2 → k < 2 → j < 2 → l < 2 → CEq R (f i k j l) (g i k j l)) :
    CEq R (s2 R (fun i k => s2 R (fun j l => f i k j l))) (s2 R (fun i k => s2 R (fun j l => g i k j l))) := by
  have z : 0 < 2 := Nat.zero_lt_succ 1
  have o : 1 < 2 := Nat.lt_succ_self 1
  exact s2_congr R _ _
    (s2_congr R _ _ (h 0 0 0 0 z z z z) (h 0 0 0 1 z z z o) (h 0 0 1 0 z z o z) (h 0 0 1 1 z z o o))
    (s2_congr R _ _ (h 0 1 0 0 z o z z) (h 0 1 0 1 z o z o) (h 0 1 1 0 z o o z) (h 0 1 1 1 z o o o))
    (s2_congr R _ _ (h 1 0 0 0 o z z z) (h 1 0 0 1 o z z o) (h 1 0 1 0 o z o z) (h 1 0 1 1 o z o o))
    (s2_congr R _ _ (h 1 1 0 0 o o z z) (h 1 1 0 1 o o z o) (h 1 1 1 0 o o o z) (h 1 1 1 1 o o o o))

/-! ### P1: one term, then the double sum -/

/-- one term of F(v, pt((a a†) ⊗ (b b†))) is conj(y_ik)·y_jl -/
theorem term_fact (vik vjl ai aj bk bl : Cx α) :
    CEq R (cmul R (cmul R (cj R vik) (cmul R (cmul R ai (cj R aj)) (cmul R bl (cj R bk)))) vjl)
      (cmul R (cj R (cmul R (cmul R (cj R ai) bk) vik)) (cmul R (cmul R (cj R aj) bl) vjl)) :=
  ⟨by dsimp only [cmul, cj]; cr_ring R, by dsimp only [cmul, cj]; cr_ring R⟩

/-- Σ_ik Σ_jl conj(y_ik)·y_jl = conj(Σ y)·(Σ y) -/
theorem sum_fact (y : Nat → Nat → Cx α) :
    CEq R (s2 R (fun i k => s2 R (fun j l => cmul R (cj R (y i k)) (y j l)))) (cmul R (cj R (s2 R y)) (s2 R y)) :=
  ⟨by dsimp only [s2, cadd, cmul, cj]; cr_ring R, by dsimp only [s2, cadd, cmul, cj]; cr_ring R⟩

/-- P1: F(v, pt((a a†) ⊗ (b b†))) = conj(W)·W, W = Σ conj(a_j)·b_l·v_jl -/
theorem form_pt_prod (v : Nat → Nat → Cx α) (a b : Nat → Cx α) :
    CEq R (form R v (pt (prod R a b))) (cmul R (cj R (s2 R (yv R v a b))) (s2 R (yv R v a b))) :=
  ceq_trans R
    (s22_congr R _ (fun i k j l => cmul R (cj R (yv R v a b i k)) (yv R v a b j l))
      (fun i k j l _ _ _ _ => term_fact R (v i k) (v j l) (a i) (a j) (b k) (b l)))
    (sum_fact R (yv R v a b))

/-- conj(W)·W has real part re² + im² -/
theorem norm_re (w : Cx α) : R.r (cmul R (cj R w) w).re (R.add (R.mul w.re w.re) (R.mul w.im w.im)) := by
  dsimp only [cmul, cj]; cr_ring R

/-! ### P2: linearity -/

theorem term_add (x y p q : Cx α) :
    CEq R (cmul R (cmul R (cj R x) (cadd R p q)) y) (cadd R (cmul R (cmul R (cj R x) p) y) (cmul R (cmul R (cj R x) q) y)) :=
  ⟨by dsimp only [cmul, cj, cadd]; cr_ring R, by dsimp only [cmul, cj, cadd]; cr_ring R⟩

theorem s2_add (f g : Nat → Nat → Cx α) : CEq R (s2 R (fun i k => cadd R (f i k) (g i k))) (cadd R (s2 R f) (s2 R g)) :=
  ⟨by dsimp only [s2, cadd]; cr_ring R, by dsimp only [s2, cadd]; cr_ring R⟩

theorem term_sc (x y q : Cx α) (p : α) :
    CEq R (cmul R (cmul R (cj R x) (csc R p q)) y) (csc R p (cmul R (cmul R (cj R x) q) y)) :=
  ⟨by dsimp only [cmul, cj, csc]; cr_ring R, by dsimp only [cmul, cj, csc]; cr_ring R⟩

theorem s2_sc (f : Nat → Nat → Cx α) (p : α) : CEq R (s2 R (fun i k => csc R p (f i k))) (csc R p (s2 R f)) :=
  ⟨by dsimp only [s2, cadd, csc]; cr_ring R, by dsimp only [s2, cadd, csc]; cr_ring R⟩

theorem term_zero (x y : Cx α) : CEq R (cmul R (cmul R (cj R x) (czero R)) y) (czero R) :=
  ⟨by dsimp only [cmul, cj, czero]; cr_ring R, by dsimp only [cmul, cj, czero]; cr_ring R⟩

theorem s2_zero : CEq R (s2 R (fun _ _ => czero R)) (czero R) :=
  ⟨by dsimp only [s2, cadd, czero]; cr_ring R, by dsimp only [s2, cadd, czero]; cr_ring R⟩

/-- the outer sum of inner sums, pointwise at the four qubit values -/
theorem s2_congr2 (f g : Nat → Nat → Cx α) (h : ∀ i k, i < 2 → k < 2 → CEq R (f i k) (g i k)) : CEq R (s2 R f) (s2 R g) := by
  have z : 0 < 2 := Nat.zero_lt_succ 1
  have o : 1 < 2 := Nat.lt_succ_self 1
  exact s2_congr R f g (h 0 0 z z) (h 0 1 z o) (h 1 0 o z) (h 1 1 o o)

/-- P2: F(v, r + s) = F(v, r) + F(v, s) -/
theorem form_add (v : Nat → Nat → Cx α) (r s : Op α) :
    CEq R (form R v (radd R r s)) (cadd R (form R v r) (form R v s)) :=
  ceq_trans R
    (s22_congr R _ (fun i k j l => cadd R (cmul R (cmul R (cj R (v i k)) (r i k j l)) (v j l))
        (cmul R (cmul R (cj R (v i k)) (s i k j l)) (v j l)))
      (fun i k j l _ _ _ _ => term_add R (v i k) (v j l) (r i k j l) (s i k j l)))
    (ceq_trans R
      (s2_congr2 R _ (fun i k => cadd R (s2 R (fun j l => cmul R (cmul R (cj R (v i k)) (r i k j l)) (v j l)))
          (s2 R (fun j l => cmul R (cmul R (cj R (v i k)) (s i k j l)) (v j l))))
        (fun _ _ _ _ => s2_add R _ _))
      (s2_add R _ _))

/-- P2: F(v, p·r) = p·F(v, r) for a real p -/
theorem form_smul (v : Nat → Nat → Cx α) (p : α) (r : Op α) :
    CEq R (form R v (rsc R p r)) (csc R p (form R v r)) :=
  ceq_trans R
    (s22_congr R _ (fun i k j l => csc R p (cmul R (cmul R (cj R (v i k)) (r i k j l)) (v j l)))
      (fun i k j l _ _ _ _ => term_sc R (v i k) (v j l) (r i k j l) p))
    (ceq_trans R
      (s2_congr2 R _ (fun i k => csc R p (s2 R (fun j l => cmul R (cmul R (cj R (v i k)) (r i k j l)) (v j l))))
        (fun _ _ _ _ => s2_sc R _ p))
      (s2_sc R _ p))

theorem form_zero (v : Nat → Nat → Cx α) : CEq R (form R v (rzero R)) (czero R) :=
  ceq_trans R
    (s22_congr R _ (fun _ _ _ _ => czero R) (fun i k j l _ _ _ _ => term_zero R (v i k) (v j l)))
    (ceq_trans R (s2_congr2 R _ (fun _ _ => czero R) (fun _ _ _ _ => s2_zero R)) (s2_zero R))

/-! ### P4: the Bell state -/

/-- the diagonal pattern of |Φ+⟩: 1 at (0,0) and (1,1) -/
def dg (i k : Nat) : α :=
  match i with
  | 0 => (match k with | 0 => R.one | _ => R.zero)
  | 1 => (match k with | 1 => R.one | _ => R.zero)
  | _ => R.zero

/-- 2·|Φ+⟩⟨Φ+|: entries 1 at (00,00), (00,11), (11,00), (11,11) -/
def bell2 : Op α := fun i k j l => ⟨R.mul (dg R i k) (dg R j l), R.zero⟩

/-- v = |01⟩ − |10⟩ -/
def vb (i k : Nat) : Cx α :=
  match i with
  | 0 => (match k with | 1 => ⟨R.one, R.zero⟩ | _ => ⟨R.zero, R.zero⟩)
  | 1 => (match k with | 0 => ⟨R.neg R.one, R.zero⟩ | _ => ⟨R.zero, R.zero⟩)
  | _ => ⟨R.zero, R.zero⟩

/-- P4: F(|01⟩ − |10⟩, pt(2·|Φ+⟩⟨Φ+|)) = −2 -/
theorem bell_value : CEq R (form R (vb R) (pt (bell2 R))) ⟨R.neg (R.add R.one R.one), R.zero⟩ :=
  ⟨by dsimp only [form, pt, bell2, vb, dg, s2, cadd, cmul, cj]; cr_ring R,
   by dsimp only [form, pt, bell2, vb, dg, s2, cadd, cmul, cj]; cr_ring R⟩

end Ring

/-! ### over the kernel's ordered field: the order -/

section Field
open ZNet QZ15
variable (F : OF α)

theorem add_nonneg {a b : α} (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  have h := F.add_le_add ha hb
  rw [F.add_zero] at h
  exact h

/-- the weights of a mixture are not negative -/
def Pos : List (α × (Nat → Cx α) × (Nat → Cx α)) → Prop
  | [] => True
  | x :: L => F.le F.zero x.1 ∧ Pos L

/-- P3, PERES' CRITERION: for a separable ρ = Σ p_m·(a_m a_m†) ⊗ (b_m b_m†) with every p_m ≥ 0, the form of its partial
transpose is not negative at EVERY vector v. -/
theorem peres (v : Nat → Nat → Cx α) :
    ∀ L, Pos F L → F.le F.zero (form (ofCR F) v (pt (mix (ofCR F) L))).re
  | [], _ => by
      have h : (form (ofCR F) v (pt (mix (ofCR F) []))).re = F.zero := (form_zero (ofCR F) v).1
      rw [h]; exact F.le_refl _
  | x :: L, hp => by
      have e1 : (form (ofCR F) v (pt (mix (ofCR F) (x :: L)))).re
          = F.add (form (ofCR F) v (rsc (ofCR F) x.1 (pt (prod (ofCR F) x.2.1 x.2.2)))).re
              (form (ofCR F) v (pt (mix (ofCR F) L))).re := (form_add (ofCR F) v _ _).1
      have e2 : (form (ofCR F) v (rsc (ofCR F) x.1 (pt (prod (ofCR F) x.2.1 x.2.2)))).re
          = F.mul x.1 (form (ofCR F) v (pt (prod (ofCR F) x.2.1 x.2.2))).re := (form_smul (ofCR F) v x.1 _).1
      have e3 := (form_pt_prod (ofCR F) v x.2.1 x.2.2).1
      have e4 := norm_re (ofCR F) (s2 (ofCR F) (yv (ofCR F) v x.2.1 x.2.2))
      have hw : F.le F.zero (form (ofCR F) v (pt (prod (ofCR F) x.2.1 x.2.2))).re := by
        have e34 : (form (ofCR F) v (pt (prod (ofCR F) x.2.1 x.2.2))).re = _ := e3.trans e4
        rw [e34]
        exact add_nonneg F (F.sq_nonneg _) (F.sq_nonneg _)
      rw [e1, e2]
      exact add_nonneg F (F.mul_nonneg hp.1 hw) (peres v L hp.2)

/-- two operators agree on their sixteen qubit entries -/
def Same (r s : Op α) : Prop := ∀ i k j l, i < 2 → k < 2 → j < 2 → l < 2 → r i k j l = s i k j l

theorem form_same (v : Nat → Nat → Cx α) {r s : Op α} (h : Same r s) : form (ofCR F) v r = form (ofCR F) v s := by
  have c := s22_congr (ofCR F) (fun i k j l => cmul (ofCR F) (cmul (ofCR F) (cj (ofCR F) (v i k)) (r i k j l)) (v j l))
    (fun i k j l => cmul (ofCR F) (cmul (ofCR F) (cj (ofCR F) (v i k)) (s i k j l)) (v j l))
    (fun i k j l hi hk hj hl => by
      show CEq (ofCR F) (cmul (ofCR F) (cmul (ofCR F) (cj (ofCR F) (v i k)) (r i k j l)) (v j l))
        (cmul (ofCR F) (cmul (ofCR F) (cj (ofCR F) (v i k)) (s i k j l)) (v j l))
      rw [h i k j l hi hk hj hl]; exact ⟨rfl, rfl⟩)
  exact cx_ext c.1 c.2

theorem same_pt {r s : Op α} (h : Same r s) : Same (pt r) (pt s) := fun i k j l hi hk hj hl => h i l j k hi hl hj hk

/-- in an ordered field with one ≠ zero, −2 is negative -/
theorem neg_two_not_nonneg (h01 : F.one ≠ F.zero) (h : F.le F.zero (F.neg (F.add F.one F.one))) : False := by
  have h1 : F.le F.zero F.one := by
    have s := F.sq_nonneg F.one
    rw [F.mul_one] at s
    exact s
  have t0 : F.le F.zero (F.add F.one F.one) := add_nonneg F h1 h1
  have t1 : F.le (F.add F.one F.one) F.zero := by
    have s := F.add_le_add (F.le_refl (F.add F.one F.one)) h
    rw [F.add_zero, F.add_neg] at s
    exact s
  have t2 : F.le F.one (F.add F.one F.one) := by
    have s := F.add_le_add (F.le_refl F.one) h1
    rw [F.add_zero] at s
    exact s
  exact h01 (F.le_antisymm (F.le_trans t2 t1) h1)

/-- |Φ+⟩⟨Φ+| IS ENTANGLED: no separable mixture with weights ≥ 0 agrees with 2·|Φ+⟩⟨Φ+| on its sixteen entries
(one ≠ zero). -/
theorem bell_entangled (h01 : F.one ≠ F.zero) (L : List (α × (Nat → Cx α) × (Nat → Cx α))) (hp : Pos F L)
    (hs : Same (bell2 (ofCR F)) (mix (ofCR F) L)) : False := by
  have e : form (ofCR F) (vb (ofCR F)) (pt (bell2 (ofCR F))) = form (ofCR F) (vb (ofCR F)) (pt (mix (ofCR F) L)) :=
    form_same F (vb (ofCR F)) (same_pt hs)
  have p := peres F (vb (ofCR F)) L hp
  rw [← e, (bell_value (ofCR F)).1] at p
  exact neg_two_not_nonneg F h01 p

end Field

end QZ31

#print axioms QZ31.form_pt_prod
#print axioms QZ31.form_add
#print axioms QZ31.form_smul
#print axioms QZ31.peres
#print axioms QZ31.bell_value
#print axioms QZ31.bell_entangled
