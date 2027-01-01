import QZ3
import QZ4
import QZCtx

/-!
# QZCtxL — the lattice side of QZCtx: the Kochen–Specker formula is TRUE in the lattice. Zero axioms.

(2026-11-28, Logik2; word-first T2(a), T2(d) in QZ/THEOREMS-WORDFIRST.md. Written with AI.)

  `ctx_true_in_lattice`  in any lattice of QZ3 (`NLat`) with NON-CONTRADICTION (x ∧ ¬x ≤ ⊥ — QZ3 does not assume it;
                         the lattice of subspaces has it), if every basis's rays join to ⊤ and are pairwise
                         orthogonal (a ≤ ¬b), the formula `QZCtx.ctx B` is ⊤: true in every state. With QZCtx:
                         the same formula that the kernel calls CLASSICALLY FALSE (exactly for KS-uncolourable families)
                         is true in the lattice.
  `splits_pair`          QZ4's `Splits` of the full space along x then y contains "x is compatible with y"
                         (x ≤ (x ∧ y) ∨ (x ∧ ¬y)). That compatibility fails for non-commuting projections is QZ9
                         (split_comm: splitting ⇒ commuting); here only the unfolding — so a KS family, whose rays of
                         different bases do not commute, makes the QZ judge withdraw the stable verdict.
Hypotheses, named, not hidden: completeness and orthogonality of each basis are given (no subspace lattice is built
here; calib/ks18_lattice.py measures them for the 18 rays).
-/

namespace QZCtxL
open V QZ3 QZ4 QZCtx

variable {α : Type} (L : NLat α)

/-- every ray of the list is orthogonal to the ray of `a` -/
def OrthTo (val : Nat → α) (a : Nat) : List Nat → Prop
  | [] => True
  | b :: bs => L.le (val a) (L.neg (val b)) ∧ OrthTo val a bs

/-- the rays of the list are pairwise orthogonal -/
def Orth (val : Nat → α) : List Nat → Prop
  | [] => True
  | a :: as => OrthTo L val a as ∧ Orth val as

/-- every basis complete (its rays join to ⊤) and orthogonal -/
def Good (val : Nat → α) : List (List Nat) → Prop
  | [] => True
  | b :: bs => (L.le L.top (qe L val (bigOr b)) ∧ Orth L val b) ∧ Good val bs

/-- two orthogonal rays: ¬(a ∧ b) is ⊤ -/
theorem excl_pair_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (val : Nat → α) (a b : Nat) (h : L.le (val a) (L.neg (val b))) :
    L.le L.top (L.neg (L.meet (val a) (val b))) :=
  L.le_trans (L.le_neg_bot L.top)
    (L.anti (L.le_trans (L.le_meet (L.le_trans (L.meet_le_l _ _) h) (L.meet_le_r _ _)) (nc (val b))))

theorem allNot_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (val : Nat → α) (a : Nat) : ∀ bs, OrthTo L val a bs → L.le L.top (qe L val (allNot a bs))
  | [], _ => L.le_top L.top
  | b :: bs, ⟨h, hs⟩ => L.le_meet (excl_pair_top L nc val a b h) (allNot_top nc val a bs hs)

theorem excl_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (val : Nat → α) : ∀ b, Orth L val b → L.le L.top (qe L val (excl b))
  | [], _ => L.le_top L.top
  | a :: as, ⟨h, hs⟩ => L.le_meet (allNot_top L nc val a as h) (excl_top nc val as hs)

/-- THE KOCHEN–SPECKER FORMULA IS TRUE IN THE LATTICE: ⊤, in every state -/
theorem ctx_true_in_lattice (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (val : Nat → α) : ∀ B, Good L val B → L.le L.top (qe L val (ctx B))
  | [], _ => L.le_top L.top
  | b :: bs, ⟨⟨hc, ho⟩, hs⟩ => L.le_meet (L.le_meet hc (excl_top L nc val b ho)) (ctx_true_in_lattice nc val bs hs)

/-! ### The form that sees orthogonality

`¬(a ∧ b)` is ⊤ for ANY two different rays, so `ctx` is true in the lattice whether or not the rays of a basis are orthogonal: as a test of the
directions it is empty (calib/ks18_lattice.py says so; an adversarial reader found on 2027-01-01 that the paper did not).  The Sasaki form
`¬a ∨ (a ∧ ¬b)` is ⊤ for orthogonal rays, here, and for others it is not (measured). -/

/-- excluded middle from non-contradiction, where ¬¬x ≤ x -/
theorem lem_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (dn : ∀ x, L.le (L.neg (L.neg x)) x) (x : α) : L.le L.top (L.join (L.neg x) x) :=
  L.le_trans (L.le_neg_bot L.top) (L.le_trans (L.anti (L.le_trans
    (L.le_meet (L.anti (L.le_join_l _ _)) (L.anti (L.le_join_r _ _))) (nc (L.neg x)))) (dn _))

/-- **two orthogonal rays: ¬a ∨ (a ∧ ¬b) is ⊤** -/
theorem sasaki_pair_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (dn : ∀ x, L.le (L.neg (L.neg x)) x) (x y : α) (h : L.le x (L.neg y)) :
    L.le L.top (L.join (L.neg x) (L.meet x (L.neg y))) :=
  L.le_trans (lem_top L nc dn x) (L.join_le (L.le_join_l _ _) (L.le_trans (L.le_meet (L.le_trans (L.le_nn x) (dn x)) h) (L.le_join_r _ _)))

/-- `¬a ∨ (a ∧ ¬b)` for every `b` of the list -/
def allNotS (a : Nat) : List Nat → Fm
  | [] => .top
  | b :: bs => .conj (.disj (.neg (.atom a)) (.conj (.atom a) (.neg (.atom b)))) (allNotS a bs)

/-- every pair of the list excluded in the Sasaki form -/
def exclS : List Nat → Fm
  | [] => .top
  | a :: as => .conj (allNotS a as) (exclS as)

/-- in every basis exactly one yes, exclusion in the Sasaki form -/
def ctxS : List (List Nat) → Fm
  | [] => .top
  | b :: bs => .conj (.conj (bigOr b) (exclS b)) (ctxS bs)

theorem allNotS_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (dn : ∀ x, L.le (L.neg (L.neg x)) x) (val : Nat → α) (a : Nat) :
    ∀ bs, OrthTo L val a bs → L.le L.top (qe L val (allNotS a bs))
  | [], _ => L.le_top L.top
  | b :: bs, ⟨h, hs⟩ => L.le_meet (sasaki_pair_top L nc dn (val a) (val b) h) (allNotS_top nc dn val a bs hs)

theorem exclS_top (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (dn : ∀ x, L.le (L.neg (L.neg x)) x) (val : Nat → α) :
    ∀ b, Orth L val b → L.le L.top (qe L val (exclS b))
  | [], _ => L.le_top L.top
  | a :: as, ⟨h, hs⟩ => L.le_meet (allNotS_top L nc dn val a as h) (exclS_top nc dn val as hs)

/-- **THE KOCHEN–SPECKER FORMULA IN THE FORM THAT SEES ORTHOGONALITY IS TRUE IN THE LATTICE**, for complete orthogonal bases -/
theorem ctxS_true_in_lattice (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot) (dn : ∀ x, L.le (L.neg (L.neg x)) x) (val : Nat → α) :
    ∀ B, Good L val B → L.le L.top (qe L val (ctxS B))
  | [], _ => L.le_top L.top
  | b :: bs, ⟨⟨hc, ho⟩, hs⟩ => L.le_meet (L.le_meet hc (exclS_top L nc dn val b ho)) (ctxS_true_in_lattice nc dn val bs hs)

/-- classically the two forms say the same of a pair -/
theorem same_classically : ∀ x y : Bool, (!x || (x && !y)) = !(x && y)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- `Splits` of ⊤ along x then y contains: x (= ⊤ ∧ x) is compatible with y -/
theorem splits_pair (s x y : α) (rest : List α) (h : Splits L s (x :: y :: rest)) :
    L.le (L.meet s x) (L.join (L.meet (L.meet s x) y) (L.meet (L.meet s x) (L.neg y))) :=
  h.2.1.1

end QZCtxL

#print axioms QZCtxL.excl_pair_top
#print axioms QZCtxL.ctx_true_in_lattice
#print axioms QZCtxL.splits_pair
#print axioms QZCtxL.sasaki_pair_top
#print axioms QZCtxL.ctxS_true_in_lattice
