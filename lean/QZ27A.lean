import QZ7
import QZ9
import QZ12

/-!
# QZ27A — the stabilizer argument without matrices: what signs and anticommutation force. Zero axioms.

(2026-11-29. Written with AI: Logic1, part A of the QZ27 shape agreed with Logic2; part B, the Kronecker product, is
his `QZ27B`. First user: the calibration E4 (`QZ/calib/e4_codes.py`), whose five-qubit verdicts have no certificate.)

A Pauli question on n qubits is a matrix of dimension 2^n: out of the kernel's reach from four qubits on. But the
stabilizer argument (`QZ/research/qz/stabilizer.py`, ARGUED there) never looks inside the matrices. It uses only

  * the ±1 OPERATOR `g` of a question with projection `p`:  g = p − (1 − p)   (`IsOp`);
  * that a part of `p` is FIXED by `g`: g·v = v = v·g   (`fix_l`, `fix_r`);
  * how operators multiply (for Pauli strings: by the bit-row rule - that is the bridge, not here).

So everything is said in the kernel's abstract algebra `QZ7.Alg` (associative), plus ONE more requirement,
`NoTwo`: only zero is its own minus.

  `sign_zero`   fixed by g and by −g                    → zero
  `anti_zero`   fixed by g and by h, and g·h = −(h·g)   → zero      (two anticommuting questions share nothing)
                (no certificate uses these two yet: they are for the verdict INCONSISTENT and for a claim that
                joins anticommuting questions - finding 1 of the calibration E4)

THE QUESTIONS OF ONE CONTEXT (projections that commute with one another, `Qs`). `W ps f` is the sum of the cells
(one sign per question) on which the Boolean function `f` of the signs is true, written as Shannon's expansion
p·(…) + (1 − p)·(…) so that the thin laws of `Alg` suffice (it has no associativity of addition).

  `W_mul`, `W_ng`, `W_at`   product = "both true", complement = "not true", question k = "sign k is yes"
  `reads_fm`    in ANY lattice of projections that holds products of commuting members (`QZ7.Rep`, `QZ9.Closed` -
                the kernel's `QZ12.projRep` is one, `proj_closed`): the lattice's value `QZ3.qe` of a kernel formula
                whose atoms are tied to the questions IS `W ps (tv φ)`, `tv` the formula's truth function.
                The join, which a lattice knows only as a least upper bound, is shown to be ¬(¬x ∧ ¬y) there.
  `same`, `e_same`    the member "x and y agree" (x ∧ y) ∨ (¬x ∧ ¬y) of two commuting members is x·y + (1 − x)(1 − y)
  `impOn`, `W_le_chk` a CHECK on the 2^r rows of signs that f implies g, and its soundness: W f ≤ W g

  `mat_noTwo`   the kernel's matrices over any ordered field, in any dimension, meet `NoTwo` (by the order, no
                division); associativity is `QZ9.mat_assoc`.
  `f2_not_noTwo`, `sign_zero_needs_noTwo`   NEGATIVE CONTROL: over the two-element field `NoTwo` fails and
                `sign_zero` with it.

NOT HERE: the tie of `IsOp` to the kernel's `P + P = 1 + M` and Pauli strings as matrices of dimension 2^n
(`QZ27P`, over `QZ27B.mixed`); the verdict in the kernel's lattice `QZ12.projLat` (`QZ27S`: it goes by the members of
the common elements - `same`, `e_same`, `impOn`, `W_le_chk` here are its steps); the
control on a document (`QZ27C`). Nothing here says anything about the verdict "undetermined" or about a probability.
-/

namespace QZ27A
open QZ3 QZ7 QZ9

variable {A : Type} (R : Alg A)

/-- minus x -/
def neg (x : A) : A := R.sub R.zero x

/-- only zero is its own minus -/
def NoTwo : Prop := ∀ x, R.eqv x (neg R x) → R.eqv x R.zero

theorem mul_zero (a : A) : R.eqv (R.mul a R.zero) R.zero :=
  R.trans (R.mul_congr (R.refl a) (R.symm (R.sub_self R.zero)))
    (R.trans (R.mul_sub a R.zero R.zero) (R.sub_self _))

theorem zero_mul (a : A) : R.eqv (R.mul R.zero a) R.zero :=
  R.trans (R.mul_congr (R.symm (R.sub_self R.zero)) (R.refl a))
    (R.trans (R.sub_mul R.zero R.zero a) (R.sub_self _))

theorem neg_congr {x y : A} (h : R.eqv x y) : R.eqv (neg R x) (neg R y) := R.sub_congr (R.refl _) h

theorem mul_neg (a x : A) : R.eqv (R.mul a (neg R x)) (neg R (R.mul a x)) :=
  R.trans (R.mul_sub a R.zero x) (R.sub_congr (mul_zero R a) (R.refl _))

theorem neg_mul (x a : A) : R.eqv (R.mul (neg R x) a) (neg R (R.mul x a)) :=
  R.trans (R.sub_mul R.zero x a) (R.sub_congr (zero_mul R a) (R.refl _))

/-! ### the ±1 operator of a question -/

/-- g is the ±1 operator of the question whose projection is p: g = p − (1 − p) -/
def IsOp (g p : A) : Prop := R.eqv g (R.sub p (R.sub R.one p))

/-- a part of p is fixed by p's operator, from the left: g·v = p·v − (v − p·v) = v − 0 -/
theorem fix_l {g p v : A} (hg : IsOp R g p) (h : Le R v p) : R.eqv (R.mul g v) v :=
  R.trans (R.mul_congr hg (R.refl v))
    (R.trans (R.sub_mul p (R.sub R.one p) v)
      (R.trans (R.sub_congr h.2
          (R.trans (R.sub_mul R.one p v) (R.trans (R.sub_congr (R.one_mul v) h.2) (R.sub_self v))))
        (R.sub_zero v)))

/-- and from the right -/
theorem fix_r {g p v : A} (hg : IsOp R g p) (h : Le R v p) : R.eqv (R.mul v g) v :=
  R.trans (R.mul_congr (R.refl v) hg)
    (R.trans (R.mul_sub v p (R.sub R.one p))
      (R.trans (R.sub_congr h.1
          (R.trans (R.mul_sub v R.one p) (R.trans (R.sub_congr (R.mul_one v) h.1) (R.sub_self v))))
        (R.sub_zero v)))

/-- fixed by g and by h → fixed by g·h -/
theorem fix_mul (hA : Assoc R) {g h v : A} (hg : R.eqv (R.mul g v) v) (hh : R.eqv (R.mul h v) v) :
    R.eqv (R.mul (R.mul g h) v) v :=
  R.trans (hA g h v) (R.trans (R.mul_congr (R.refl g) hh) hg)

/-- and from the right -/
theorem fix_mul_r (hA : Assoc R) {g h v : A} (hg : R.eqv (R.mul v g) v) (hh : R.eqv (R.mul v h) v) :
    R.eqv (R.mul v (R.mul g h)) v :=
  R.trans (R.symm (hA v g h)) (R.trans (R.mul_congr hg (R.refl h)) hh)

/-- 1 = (p + p')(q + q') written out, p' = 1 − p -/
theorem one_exp (p q : A) : R.eqv R.one (R.add (R.add (R.mul p q) (R.mul (ng R p) q))
    (R.add (R.mul p (ng R q)) (R.mul (ng R p) (ng R q)))) :=
  R.trans (R.symm (R.mul_one R.one))
    (R.trans (R.mul_congr (R.symm (add_ng R p)) (R.symm (add_ng R q)))
      (R.trans (R.mul_add _ q (ng R q)) (R.add_congr (R.add_mul p (ng R p) q) (R.add_mul p (ng R p) (ng R q)))))

/-- the product of two operators written out: (p − p')(q − q') -/
theorem op_mul_exp {g h p q : A} (hg : IsOp R g p) (hh : IsOp R h q) :
    R.eqv (R.mul g h) (R.sub (R.sub (R.mul p q) (R.mul (ng R p) q))
      (R.sub (R.mul p (ng R q)) (R.mul (ng R p) (ng R q)))) :=
  R.trans (R.mul_congr hg hh)
    (R.trans (R.mul_sub _ q (ng R q)) (R.sub_congr (R.sub_mul p (ng R p) q) (R.sub_mul p (ng R p) (ng R q))))

/-! ### what signs force -/

/-- FIXED BY g AND BY −g → ZERO -/
theorem sign_zero (h2 : NoTwo R) {g v : A} (hg : R.eqv (R.mul g v) v) (hn : R.eqv (R.mul (neg R g) v) v) :
    R.eqv v R.zero :=
  h2 v (R.trans (R.symm hn) (R.trans (neg_mul R g v) (neg_congr R hg)))

/-- TWO ANTICOMMUTING QUESTIONS SHARE NOTHING: fixed by g and by h, and g·h = −(h·g) → zero -/
theorem anti_zero (hA : Assoc R) (h2 : NoTwo R) {g h v : A} (hg : R.eqv (R.mul g v) v) (hh : R.eqv (R.mul h v) v)
    (ha : R.eqv (R.mul g h) (neg R (R.mul h g))) : R.eqv v R.zero :=
  sign_zero R h2 (fix_mul R hA hh hg) (R.trans (R.mul_congr (R.symm ha) (R.refl v)) (fix_mul R hA hg hh))

/-! ### the cells of commuting questions: Shannon's expansion in the algebra

`W ps f` is the sum of the cells of the questions `ps` on which `f` is true, a cell being a product of the questions
or their complements, one per question (a row of signs). It is written as a nested expansion along the questions,
p·(…) + (1 − p)·(…), so that no law of addition beyond the algebra's own is needed. -/

/-- q commutes with every member -/
def CommWith (q : A) : List A → Prop
  | [] => True
  | p :: ps => Comm R q p ∧ CommWith q ps

/-- the questions of one context: projections that commute with one another -/
def Qs : List A → Prop
  | [] => True
  | p :: ps => IsP R p ∧ CommWith R p ps ∧ Qs ps

def W : List A → (List Bool → Bool) → A
  | [], f => cond (f []) R.one R.zero
  | p :: ps, f => R.add (R.mul p (W ps (fun bs => f (true :: bs)))) (R.mul (ng R p) (W ps (fun bs => f (false :: bs))))

theorem W_congr : ∀ (ps : List A) (f g : List Bool → Bool), (∀ bs, f bs = g bs) → W R ps f = W R ps g
  | [], f, g, h => by
      show cond (f []) R.one R.zero = cond (g []) R.one R.zero
      rw [h []]
  | p :: ps, f, g, h => by
      show R.add (R.mul p (W R ps (fun bs => f (true :: bs)))) (R.mul (ng R p) (W R ps (fun bs => f (false :: bs)))) =
        R.add (R.mul p (W R ps (fun bs => g (true :: bs)))) (R.mul (ng R p) (W R ps (fun bs => g (false :: bs))))
      rw [W_congr ps (fun bs => f (true :: bs)) (fun bs => g (true :: bs)) (fun bs => h (true :: bs)),
        W_congr ps (fun bs => f (false :: bs)) (fun bs => g (false :: bs)) (fun bs => h (false :: bs))]

theorem comm_one (q : A) : Comm R q R.one := R.trans (R.mul_one q) (R.symm (R.one_mul q))
theorem comm_zero (q : A) : Comm R q R.zero := R.trans (mul_zero R q) (R.symm (zero_mul R q))
theorem comm_add {q a b : A} (ha : Comm R q a) (hb : Comm R q b) : Comm R q (R.add a b) :=
  R.trans (R.mul_add q a b) (R.trans (R.add_congr ha hb) (R.symm (R.add_mul a b q)))
theorem comm_mul_r (hA : Assoc R) {q a b : A} (ha : Comm R q a) (hb : Comm R q b) : Comm R q (R.mul a b) :=
  comm_symm R (comm_mul hA (comm_symm R ha) (comm_symm R hb))

/-- what commutes with every question commutes with every sum of their cells -/
theorem comm_W (hA : Assoc R) {q : A} : ∀ (ps : List A) (f : List Bool → Bool), CommWith R q ps → Comm R q (W R ps f)
  | [], f, _ => by
      show Comm R q (cond (f []) R.one R.zero)
      cases f [] with
      | true => exact comm_one R q
      | false => exact comm_zero R q
  | p :: ps, f, ⟨hp, hs⟩ =>
      comm_add R (comm_mul_r R hA hp (comm_W hA ps _ hs)) (comm_mul_r R hA (comm_ng R hp) (comm_W hA ps _ hs))

/-- (a·x)·(b·y) = (a·b)·(x·y) where x and b commute -/
theorem sandwich (hA : Assoc R) {a x b y : A} (hc : Comm R x b) :
    R.eqv (R.mul (R.mul a x) (R.mul b y)) (R.mul (R.mul a b) (R.mul x y)) :=
  R.trans (hA a x (R.mul b y))
    (R.trans (R.mul_congr (R.refl a)
        (R.trans (R.symm (hA x b y)) (R.trans (R.mul_congr hc (R.refl y)) (hA b x y))))
      (R.symm (hA a b (R.mul x y))))

/-- THE PRODUCT OF TWO SUMS OF CELLS IS THE SUM OVER THE ROWS WHERE BOTH ARE TRUE -/
theorem W_mul (hA : Assoc R) : ∀ (ps : List A) (f g : List Bool → Bool), Qs R ps →
    R.eqv (R.mul (W R ps f) (W R ps g)) (W R ps (fun bs => f bs && g bs))
  | [], f, g, _ => by
      show R.eqv (R.mul (cond (f []) R.one R.zero) (cond (g []) R.one R.zero)) (cond (f [] && g []) R.one R.zero)
      cases f [] <;> cases g []
      · exact zero_mul R _
      · exact zero_mul R _
      · exact mul_zero R _
      · exact R.mul_one _
  | p :: ps, f, g, ⟨hp, hc, hq⟩ => by
      have cA : Comm R (W R ps (fun bs => f (true :: bs))) p := comm_symm R (comm_W R hA ps _ hc)
      have cB : Comm R (W R ps (fun bs => f (false :: bs))) p := comm_symm R (comm_W R hA ps _ hc)
      have t1 := R.trans (sandwich R hA (a := p) (y := W R ps (fun bs => g (true :: bs))) cA)
        (R.mul_congr hp (W_mul hA ps (fun bs => f (true :: bs)) (fun bs => g (true :: bs)) hq))
      have t2 := R.trans (sandwich R hA (a := ng R p) (y := W R ps (fun bs => g (true :: bs))) cB)
        (R.trans (R.mul_congr (ng_mul R hp) (R.refl _)) (zero_mul R _))
      have t3 := R.trans (sandwich R hA (a := p) (y := W R ps (fun bs => g (false :: bs))) (comm_ng R cA))
        (R.trans (R.mul_congr (orth_ng R hp).1 (R.refl _)) (zero_mul R _))
      have t4 := R.trans (sandwich R hA (a := ng R p) (y := W R ps (fun bs => g (false :: bs))) (comm_ng R cB))
        (R.mul_congr (isP_ng R hp) (W_mul hA ps (fun bs => f (false :: bs)) (fun bs => g (false :: bs)) hq))
      exact R.trans (R.mul_add _ _ _)
        (R.add_congr
          (R.trans (R.add_mul _ _ _) (R.trans (R.add_congr t1 t2) (R.add_zero _)))
          (R.trans (R.add_mul _ _ _) (R.trans (R.add_congr t3 t4) (R.zero_add _))))

theorem b_and_self : ∀ a : Bool, (a && a) = a := by decide
theorem b_and_comm : ∀ a b : Bool, (b && a) = (a && b) := by decide
theorem b_demorgan : ∀ a b : Bool, (!(!a && !b)) = (a || b) := by decide
theorem b_or_l : ∀ {a : Bool} (b : Bool), a = true → (a || b) = true
  | true, _, _ => rfl
theorem b_or_r : ∀ (a : Bool) {b : Bool}, b = true → (a || b) = true
  | true, true, _ => rfl
  | false, true, _ => rfl

theorem W_isP (hA : Assoc R) (ps : List A) (f : List Bool → Bool) (hq : Qs R ps) : IsP R (W R ps f) := by
  have e := W_mul R hA ps f f hq
  rw [W_congr R ps (fun bs => f bs && f bs) f (fun bs => b_and_self (f bs))] at e
  exact e

theorem and_of_imp : ∀ a b : Bool, (a = true → b = true) → (a && b) = a
  | false, _, _ => rfl
  | true, b, h => by rw [h rfl]; rfl

theorem and_of_imp' : ∀ a b : Bool, (a = true → b = true) → (b && a) = a
  | false, b, _ => by cases b <;> rfl
  | true, b, h => by rw [h rfl]; rfl

/-- f true only where g is true → the sum of f's cells is a part of the sum of g's -/
theorem W_le (hA : Assoc R) (ps : List A) (f g : List Bool → Bool) (hq : Qs R ps)
    (h : ∀ bs, f bs = true → g bs = true) : Le R (W R ps f) (W R ps g) := by
  have e1 := W_mul R hA ps f g hq
  have e2 := W_mul R hA ps g f hq
  rw [W_congr R ps (fun bs => f bs && g bs) f (fun bs => and_of_imp _ _ (h bs))] at e1
  rw [W_congr R ps (fun bs => g bs && f bs) f (fun bs => and_of_imp' _ _ (h bs))] at e2
  exact ⟨e1, e2⟩

theorem W_comm (hA : Assoc R) (ps : List A) (f g : List Bool → Bool) (hq : Qs R ps) :
    Comm R (W R ps f) (W R ps g) := by
  have e2 := W_mul R hA ps g f hq
  rw [W_congr R ps (fun bs => g bs && f bs) (fun bs => f bs && g bs) (fun bs => b_and_comm (f bs) (g bs))] at e2
  exact R.trans (W_mul R hA ps f g hq) (R.symm e2)

theorem ng_congr {p q : A} (h : R.eqv p q) : R.eqv (ng R p) (ng R q) := R.sub_congr (R.refl _) h

/-- THE COMPLEMENT OF A SUM OF CELLS IS THE SUM OVER THE OTHER ROWS -/
theorem W_ng (hA : Assoc R) : ∀ (ps : List A) (f : List Bool → Bool), Qs R ps →
    R.eqv (ng R (W R ps f)) (W R ps (fun bs => !f bs))
  | [], f, _ => by
      show R.eqv (R.sub R.one (cond (f []) R.one R.zero)) (cond (!f []) R.one R.zero)
      cases f [] with
      | true => exact R.sub_self _
      | false => exact R.sub_zero _
  | p :: ps, f, ⟨hp, hc, hq⟩ => by
      -- X = p·a + (1 − p)·b;  1 − X = p·(1 − X) + (1 − p)·(1 − X);  p·(1 − X) = p − p·a = p·(1 − a)
      have pa : R.eqv (R.mul p (R.mul p (W R ps (fun bs => f (true :: bs))))) (R.mul p (W R ps (fun bs => f (true :: bs)))) :=
        R.trans (R.symm (hA p p _)) (R.mul_congr hp (R.refl _))
      have pb : R.eqv (R.mul p (R.mul (ng R p) (W R ps (fun bs => f (false :: bs))))) R.zero :=
        R.trans (R.symm (hA p (ng R p) _)) (R.trans (R.mul_congr (orth_ng R hp).1 (R.refl _)) (zero_mul R _))
      have qa : R.eqv (R.mul (ng R p) (R.mul p (W R ps (fun bs => f (true :: bs))))) R.zero :=
        R.trans (R.symm (hA (ng R p) p _)) (R.trans (R.mul_congr (ng_mul R hp) (R.refl _)) (zero_mul R _))
      have qb : R.eqv (R.mul (ng R p) (R.mul (ng R p) (W R ps (fun bs => f (false :: bs)))))
          (R.mul (ng R p) (W R ps (fun bs => f (false :: bs)))) :=
        R.trans (R.symm (hA (ng R p) (ng R p) _)) (R.mul_congr (isP_ng R hp) (R.refl _))
      have h1 : R.eqv (R.mul p (ng R (W R (p :: ps) f))) (R.mul p (W R ps (fun bs => !f (true :: bs)))) :=
        R.trans (R.mul_sub p R.one _)
          (R.trans (R.sub_congr (R.refl _)
              (R.trans (R.mul_add p _ _) (R.trans (R.add_congr pa pb) (R.add_zero _))))
            (R.trans (R.symm (R.mul_sub p R.one _)) (R.mul_congr (R.refl p) (W_ng hA ps (fun bs => f (true :: bs)) hq))))
      have h2 : R.eqv (R.mul (ng R p) (ng R (W R (p :: ps) f))) (R.mul (ng R p) (W R ps (fun bs => !f (false :: bs)))) :=
        R.trans (R.mul_sub (ng R p) R.one _)
          (R.trans (R.sub_congr (R.refl _)
              (R.trans (R.mul_add (ng R p) _ _) (R.trans (R.add_congr qa qb) (R.zero_add _))))
            (R.trans (R.symm (R.mul_sub (ng R p) R.one _)) (R.mul_congr (R.refl _) (W_ng hA ps (fun bs => f (false :: bs)) hq))))
      exact R.trans (R.symm (R.one_mul _))
        (R.trans (R.mul_congr (R.symm (add_ng R p)) (R.refl _))
          (R.trans (R.add_mul p (ng R p) _) (R.add_congr h1 h2)))

/-- 1 − (1 − p) = p for a projection -/
theorem ng_ng {p : A} (hp : IsP R p) : R.eqv (ng R (ng R p)) p :=
  have z1 : R.eqv (R.mul p (ng R (ng R p))) p :=
    R.trans (R.mul_sub p R.one (ng R p)) (R.trans (R.sub_congr (R.mul_one p) (orth_ng R hp).1) (R.sub_zero p))
  have z2 : R.eqv (R.mul (ng R p) (ng R (ng R p))) R.zero := (orth_ng R (isP_ng R hp)).1
  R.trans (R.symm (R.one_mul _)) (R.trans (R.mul_congr (R.symm (add_ng R p)) (R.refl _))
    (R.trans (R.add_mul p (ng R p) _) (R.trans (R.add_congr z1 z2) (R.add_zero p))))

theorem W_true : ∀ ps : List A, R.eqv (W R ps (fun _ => true)) R.one
  | [] => R.refl _
  | p :: ps => R.trans (R.add_congr (R.trans (R.mul_congr (R.refl p) (W_true ps)) (R.mul_one p))
      (R.trans (R.mul_congr (R.refl _) (W_true ps)) (R.mul_one _))) (add_ng R p)

theorem W_false : ∀ ps : List A, R.eqv (W R ps (fun _ => false)) R.zero
  | [] => R.refl _
  | p :: ps => R.trans (R.add_congr (R.trans (R.mul_congr (R.refl p) (W_false ps)) (mul_zero R p))
      (R.trans (R.mul_congr (R.refl _) (W_false ps)) (mul_zero R _))) (R.add_zero _)

/-- the sign of question k in a row -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | b :: bs, k => match k with
    | 0 => b
    | k + 1 => nth bs k

/-- question k of the list (zero beyond its end) -/
def qat : List A → Nat → A
  | [], _ => R.zero
  | p :: ps, k => match k with
    | 0 => p
    | k + 1 => qat ps k

/-- THE SUM OF THE CELLS WHERE QUESTION k IS "YES" IS QUESTION k -/
theorem W_at : ∀ (ps : List A) (k : Nat), R.eqv (W R ps (fun bs => nth bs k)) (qat R ps k)
  | [], _ => R.refl _
  | p :: ps, 0 =>
      R.trans (R.add_congr (R.trans (R.mul_congr (R.refl p) (W_true R ps)) (R.mul_one p))
        (R.trans (R.mul_congr (R.refl _) (W_false R ps)) (mul_zero R _))) (R.add_zero p)
  | p :: ps, k + 1 =>
      R.trans (R.symm (R.add_mul p (ng R p) _))
        (R.trans (R.mul_congr (add_ng R p) (R.refl _)) (R.trans (R.one_mul _) (W_at ps k)))

/-! ### the lattice's value of a formula over commuting questions is the sum of the cells where it is true -/

section lattice
variable {α : Type} {L : NLat α}

/-- the lattice member x is the sum of the cells on which f is true -/
def Reads (E : Rep R L) (ps : List A) (x : α) (f : List Bool → Bool) : Prop := R.eqv (E.e x) (W R ps f)

theorem reads_neg (hA : Assoc R) (E : Rep R L) {ps : List A} (hq : Qs R ps) {x : α} {f : List Bool → Bool}
    (h : Reads R E ps x f) : Reads R E ps (L.neg x) (fun bs => !f bs) :=
  R.trans (E.neg x) (R.trans (ng_congr R h) (W_ng R hA ps f hq))

theorem reads_meet (hA : Assoc R) (E : Rep R L) (hcl : Closed E) {ps : List A} (hq : Qs R ps) {x y : α}
    {f g : List Bool → Bool} (hx : Reads R E ps x f) (hy : Reads R E ps y g) :
    Reads R E ps (L.meet x y) (fun bs => f bs && g bs) :=
  R.trans (meet_of_comm hA E hcl x y (comm_congr R (R.symm hx) (R.symm hy) (W_comm R hA ps f g hq)))
    (R.trans (R.mul_congr hx hy) (W_mul R hA ps f g hq))

/-- the join, which the lattice knows only as a least upper bound: it is ¬(¬x ∧ ¬y) -/
theorem reads_join (hA : Assoc R) (E : Rep R L) (hcl : Closed E) {ps : List A} (hq : Qs R ps) {x y : α}
    {f g : List Bool → Bool} (hx : Reads R E ps x f) (hy : Reads R E ps y g) :
    Reads R E ps (L.join x y) (fun bs => f bs || g bs) := by
  have ht0 : Reads R E ps (L.neg (L.meet (L.neg x) (L.neg y))) (fun bs => !(!f bs && !g bs)) :=
    reads_neg R hA E hq (reads_meet R hA E hcl hq (reads_neg R hA E hq hx) (reads_neg R hA E hq hy))
  have e := W_congr R ps (fun bs => !(!f bs && !g bs)) (fun bs => f bs || g bs)
    (fun bs => b_demorgan (f bs) (g bs))
  have ht : Reads R E ps (L.neg (L.meet (L.neg x) (L.neg y))) (fun bs => f bs || g bs) := by
    show R.eqv _ (W R ps (fun bs => f bs || g bs))
    rw [← e]; exact ht0
  have xt : L.le x (L.neg (L.meet (L.neg x) (L.neg y))) :=
    E.le_of (le_congr R (R.symm hx) (R.symm ht) (W_le R hA ps f _ hq (fun bs h => b_or_l (g bs) h)))
  have yt : L.le y (L.neg (L.meet (L.neg x) (L.neg y))) :=
    E.le_of (le_congr R (R.symm hy) (R.symm ht) (W_le R hA ps g _ hq (fun bs h => b_or_r (f bs) h)))
  have h1 : L.le (L.join x y) (L.neg (L.meet (L.neg x) (L.neg y))) := L.join_le xt yt
  have h2 : L.le (L.neg (L.meet (L.neg x) (L.neg y))) (L.join x y) :=
    E.le_of (le_congr R (R.symm (E.neg _)) (R.trans (ng_congr R (E.neg _)) (ng_ng R (E.isP _)))
      (QZ12.ng_anti R (E.le_to (L.le_meet (L.anti (L.le_join_l x y)) (L.anti (L.le_join_r x y))))))
  exact R.trans (le_antisymm R (E.le_to h1) (E.le_to h2)) ht

theorem orth_congr2 {p p' q q' : A} (hp : R.eqv p p') (hq : R.eqv q q') (o : Orth R p q) : Orth R p' q' :=
  ⟨R.trans (R.mul_congr (R.symm hp) (R.symm hq)) o.1, R.trans (R.mul_congr (R.symm hq) (R.symm hp)) o.2⟩

/-- THE JOIN OF TWO ORTHOGONAL MEMBERS IS THEIR SUM -/
theorem e_join_orth (E : Rep R L) {u v : α} (ho : Orth R (E.e u) (E.e v)) :
    R.eqv (E.e (L.join u v)) (R.add (E.e u) (E.e v)) :=
  have ⟨t, ht⟩ := E.sum u v ho
  have hu : L.le u t := E.le_of (le_congr R (R.refl _) (R.symm ht) (le_add_l R (E.isP u) ho))
  have hv : L.le v t := E.le_of (le_congr R (R.refl _) (R.symm ht) (le_add_r R (E.isP v) ho))
  have h1 : Le R (E.e (L.join u v)) (E.e t) := E.le_to (L.join_le hu hv)
  have h2 : Le R (E.e t) (E.e (L.join u v)) :=
    le_congr R (R.symm ht) (R.refl _) (add_le R (E.le_to (L.le_join_l u v)) (E.le_to (L.le_join_r u v)))
  R.trans (le_antisymm R h1 h2) ht

/-- "x and y agree": (x ∧ y) ∨ (¬x ∧ ¬y) -/
def same (L : NLat α) (x y : α) : α := L.join (L.meet x y) (L.meet (L.neg x) (L.neg y))

/-- FOR COMMUTING x, y THE MEMBER "x AND y AGREE" IS x·y + (1 − x)·(1 − y) -/
theorem e_same (hA : Assoc R) (E : Rep R L) (hcl : Closed E) {x y : α} (c : Comm R (E.e x) (E.e y)) :
    R.eqv (E.e (same L x y)) (R.add (R.mul (E.e x) (E.e y)) (R.mul (ng R (E.e x)) (ng R (E.e y)))) :=
  have c1 : Comm R (E.e y) (ng R (E.e x)) := comm_ng R (comm_symm R c)
  have c2 : Comm R (ng R (E.e y)) (E.e x) := comm_symm R (comm_ng R c)
  have cn : Comm R (ng R (E.e x)) (ng R (E.e y)) := comm_symm R (comm_ng R c2)
  have m1 := meet_of_comm hA E hcl x y c
  have m2 := R.trans (meet_of_comm hA E hcl (L.neg x) (L.neg y) (comm_congr R (R.symm (E.neg x)) (R.symm (E.neg y)) cn))
    (R.mul_congr (E.neg x) (E.neg y))
  have o : Orth R (R.mul (E.e x) (E.e y)) (R.mul (ng R (E.e x)) (ng R (E.e y))) :=
    ⟨R.trans (sandwich R hA c1) (R.trans (R.mul_congr (orth_ng R (E.isP x)).1 (R.refl _)) (zero_mul R _)),
     R.trans (sandwich R hA c2) (R.trans (R.mul_congr (ng_mul R (E.isP x)) (R.refl _)) (zero_mul R _))⟩
  R.trans (e_join_orth R E (orth_congr2 R (R.symm m1) (R.symm m2) o)) (R.add_congr m1 m2)

/-- on the rows of the questions, wherever f is true g is true: a CHECK (2^r rows) -/
def impOn : List A → (List Bool → Bool) → (List Bool → Bool) → Bool
  | [], f, g => !f [] || g []
  | _ :: ps, f, g => impOn ps (fun bs => f (true :: bs)) (fun bs => g (true :: bs)) &&
      impOn ps (fun bs => f (false :: bs)) (fun bs => g (false :: bs))

theorem band_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
theorem band_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
theorem imp_and : ∀ {a b : Bool}, (!a || b) = true → (a && b) = a
  | true, true, _ => rfl
  | false, _, _ => rfl

/-- where the check holds, the sums of cells are equal on "f and g" and "f" -/
theorem W_and_of_imp : ∀ (ps : List A) (f g : List Bool → Bool), impOn ps f g = true →
    W R ps (fun bs => f bs && g bs) = W R ps f
  | [], f, g, h => by
      show cond (f [] && g []) R.one R.zero = cond (f []) R.one R.zero
      rw [imp_and h]
  | p :: ps, f, g, h => by
      show R.add (R.mul p (W R ps (fun bs => f (true :: bs) && g (true :: bs))))
          (R.mul (ng R p) (W R ps (fun bs => f (false :: bs) && g (false :: bs)))) =
        R.add (R.mul p (W R ps (fun bs => f (true :: bs)))) (R.mul (ng R p) (W R ps (fun bs => f (false :: bs))))
      rw [W_and_of_imp ps _ _ (band_l h), W_and_of_imp ps _ _ (band_r h)]

/-- THE CHECK IS SOUND: the sum of f's cells is a part of the sum of g's -/
theorem W_le_chk (hA : Assoc R) (ps : List A) (f g : List Bool → Bool) (hq : Qs R ps) (h : impOn ps f g = true) :
    Le R (W R ps f) (W R ps g) := by
  have e1 := W_mul R hA ps f g hq
  have e2 := W_mul R hA ps g f hq
  rw [W_congr R ps (fun bs => g bs && f bs) (fun bs => f bs && g bs) (fun bs => b_and_comm (f bs) (g bs))] at e2
  rw [W_and_of_imp R ps f g h] at e1 e2
  exact ⟨e1, e2⟩

/-- the truth function of a formula on the rows of signs; atom n asks question `(ix n).1`, and with `(ix n).2` it
asks for the answer "no" (a string written with a minus sign is the negation of the question) -/
def tv (ix : Nat → Nat × Bool) : V.Fm → List Bool → Bool
  | .atom n => fun bs => xor (ix n).2 (nth bs (ix n).1)
  | .top => fun _ => true
  | .bot => fun _ => false
  | .neg φ => fun bs => !tv ix φ bs
  | .conj φ ψ => fun bs => tv ix φ bs && tv ix ψ bs
  | .disj φ ψ => fun bs => tv ix φ bs || tv ix ψ bs
  | .imp φ ψ => fun bs => !tv ix φ bs || tv ix ψ bs
  | .xor φ ψ => fun bs => (tv ix φ bs && !tv ix ψ bs) || (!tv ix φ bs && tv ix ψ bs)
  | .xnor φ ψ => fun bs => (tv ix φ bs && tv ix ψ bs) || (!tv ix φ bs && !tv ix ψ bs)

/-- every atom of the formula is tied to its question -/
def Tied (E : Rep R L) (ps : List A) (val : Nat → α) (ix : Nat → Nat × Bool) : V.Fm → Prop
  | .atom n => Reads R E ps (val n) (fun bs => xor (ix n).2 (nth bs (ix n).1))
  | .top => True
  | .bot => True
  | .neg φ => Tied E ps val ix φ
  | .conj φ ψ => Tied E ps val ix φ ∧ Tied E ps val ix ψ
  | .disj φ ψ => Tied E ps val ix φ ∧ Tied E ps val ix ψ
  | .imp φ ψ => Tied E ps val ix φ ∧ Tied E ps val ix ψ
  | .xor φ ψ => Tied E ps val ix φ ∧ Tied E ps val ix ψ
  | .xnor φ ψ => Tied E ps val ix φ ∧ Tied E ps val ix ψ

/-- THE VALUE OF A FORMULA OVER COMMUTING QUESTIONS IS THE SUM OF THE CELLS ON WHICH IT IS TRUE -/
theorem reads_fm (hA : Assoc R) (E : Rep R L) (hcl : Closed E) {ps : List A} (hq : Qs R ps) (val : Nat → α)
    (ix : Nat → Nat × Bool) : ∀ φ : V.Fm, Tied R E ps val ix φ → Reads R E ps (qe L val φ) (tv ix φ)
  | .atom _, h => h
  | .top, _ => R.trans E.top (R.symm (W_true R ps))
  | .bot, _ => R.trans E.bot (R.symm (W_false R ps))
  | .neg φ, h => reads_neg R hA E hq (reads_fm hA E hcl hq val ix φ h)
  | .conj φ ψ, ⟨h1, h2⟩ => reads_meet R hA E hcl hq (reads_fm hA E hcl hq val ix φ h1) (reads_fm hA E hcl hq val ix ψ h2)
  | .disj φ ψ, ⟨h1, h2⟩ => reads_join R hA E hcl hq (reads_fm hA E hcl hq val ix φ h1) (reads_fm hA E hcl hq val ix ψ h2)
  | .imp φ ψ, ⟨h1, h2⟩ =>
      reads_join R hA E hcl hq (reads_neg R hA E hq (reads_fm hA E hcl hq val ix φ h1)) (reads_fm hA E hcl hq val ix ψ h2)
  | .xor φ ψ, ⟨h1, h2⟩ =>
      have a := reads_fm hA E hcl hq val ix φ h1
      have b := reads_fm hA E hcl hq val ix ψ h2
      reads_join R hA E hcl hq (reads_meet R hA E hcl hq a (reads_neg R hA E hq b))
        (reads_meet R hA E hcl hq (reads_neg R hA E hq a) b)
  | .xnor φ ψ, ⟨h1, h2⟩ =>
      have a := reads_fm hA E hcl hq val ix φ h1
      have b := reads_fm hA E hcl hq val ix ψ h2
      reads_join R hA E hcl hq (reads_meet R hA E hcl hq a b)
        (reads_meet R hA E hcl hq (reads_neg R hA E hq a) (reads_neg R hA E hq b))

end lattice

/-! ### the kernel's matrices meet the two requirements, over every ordered field and in every dimension -/

section matrices
open ZNet QZ8
variable {α : Type}

/-- in an ordered field, a = −a only for zero (by the order: a + a = 0 = 0 + 0) -/
theorem of_self_neg (F : OF α) {a : α} (h : a = F.add F.zero (F.neg a)) : a = F.zero := by
  have h1 : F.add a (F.add F.zero (F.neg a)) = F.zero := by
    rw [F.add_comm F.zero (F.neg a), F.add_zero, F.add_neg]
  have e : F.add a a = F.add F.zero F.zero := by
    rw [F.add_zero]
    exact (congrArg (F.add a) h).trans h1
  have l1 : F.le (F.add a a) (F.add F.zero F.zero) := by rw [e]; exact F.le_refl _
  have l2 : F.le (F.add F.zero F.zero) (F.add a a) := by rw [e]; exact F.le_refl _
  exact F.le_antisymm (F.le_of_double l1) (F.le_of_double l2)

/-- `NoTwo` HOLDS FOR THE KERNEL'S MATRICES (associativity is `QZ9.mat_assoc`) -/
theorem mat_noTwo (F : OF α) (l : List Nat) (hn : NoDup l) : NoTwo (matAlg F l hn) :=
  fun _ h i j hi hj => of_self_neg F (h i j hi hj)

end matrices

/-! ### NEGATIVE CONTROL: without `NoTwo` the theorems are false. The two-element field, where 1 + 1 = 0. -/

def f2 : Alg Bool where
  eqv := Eq
  add := Bool.xor
  sub := Bool.xor
  mul := and
  zero := false
  one := true
  refl := fun _ => rfl
  symm := fun h => h.symm
  trans := fun h k => h.trans k
  add_congr := fun h k => by cases h; cases k; rfl
  sub_congr := fun h k => by cases h; cases k; rfl
  mul_congr := fun h k => by cases h; cases k; rfl
  mul_add := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_sub := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  sub_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_one := fun a => by cases a <;> rfl
  one_mul := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  zero_add := fun a => by cases a <;> rfl
  sub_self := fun a => by cases a <;> rfl
  sub_zero := fun a => by cases a <;> rfl
  add_sub := fun a b => by cases a <;> cases b <;> rfl
  sub_eq_self := fun a b => by cases a <;> cases b <;> decide

/-- there the element 1 is fixed by 1 and by −1 = 1, and is not zero: `sign_zero` needs `NoTwo` -/
theorem sign_zero_needs_noTwo :
    f2.eqv (f2.mul true true) true ∧ f2.eqv (f2.mul (neg f2 true) true) true ∧ ¬ f2.eqv true f2.zero :=
  ⟨rfl, rfl, fun (h : true = false) => Bool.noConfusion h⟩

theorem f2_not_noTwo : ¬ NoTwo f2 := fun h => Bool.noConfusion (h true rfl : true = false)

end QZ27A

#print axioms QZ27A.fix_l
#print axioms QZ27A.fix_r
#print axioms QZ27A.sign_zero
#print axioms QZ27A.anti_zero
#print axioms QZ27A.W_mul
#print axioms QZ27A.W_ng
#print axioms QZ27A.W_at
#print axioms QZ27A.e_same
#print axioms QZ27A.W_le_chk
#print axioms QZ27A.one_exp
#print axioms QZ27A.op_mul_exp
#print axioms QZ27A.reads_fm
#print axioms QZ27A.mat_noTwo
#print axioms QZ27A.sign_zero_needs_noTwo
#print axioms QZ27A.f2_not_noTwo
