import ZNet
import QZ8
import QZ17
/-!
# QZ17N — "times i" for every dimension: C^n carried as R^2n has a complex structure for every n. Zero axioms.

(2026-12-13, the curator: «Делай». Written with AI, Logik2.)

QZ17 proved that the symmetric projections commuting with a complex structure `CStr` (a matrix u whose inverse is its
transpose) are a lattice, with the Born weight a probability on it and "splits ⇔ commutes"; the structure itself was
written out and checked only for C² (`QZ17.C2.cstr`). Here it is built for every index list that comes in pairs:

  `pr`        the partner of an index: 0 ↔ 1, 2 ↔ 3, … (real and imaginary part of one complex coordinate)
  `uN`        "times i": (re, im) ↦ (−im, re) on every pair — row i has one entry, at column `pr i`
  `cstrN`     on every index list without repeats that holds the partner of each of its members, uN is a complex
              structure: uN · uNᵀ = 1 = uNᵀ · uN (`uv_one`, `vu_one`)
  `cl n`      the index list of C^n: [2n−2, 2n−1, …, 0, 1]; `cl_nodup`, `cl_closed`, so `cstr n : CStr F (cl n)`
              for every n, over every ordered field of the kernel
  `cx_splits_iff_comm_n`  QZ17's "splits ⇔ commutes" in C^n, for every n

So QZ17's lattice, Born weight and `cx_splits_iff_comm` hold for C^n of every n, not only for C². The layout differs
from `QZ17.C2` (there re₀, re₁, im₀, im₁; here re₀, im₀, re₁, im₁) — a renaming of indices, not a different structure.
Still not here (as in QZ17): Hermitian forms as such.
-/

namespace QZ17N
open ZNet QZ8 QZ17

/-- the partner index: 0 ↔ 1, 2 ↔ 3, … -/
def pr : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => pr n + 2

/-- odd indices carry the imaginary part -/
def odd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => odd n

theorem pr_pr : ∀ n, pr (pr n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show pr (pr n) + 2 = n + 2
      rw [pr_pr n]

theorem pr_inj {a b : Nat} (h : pr a = pr b) : a = b := by
  rw [← pr_pr a, h, pr_pr b]

variable {α : Type} (F : OF α)

/-- the sign of row i of "times i": +1 on an imaginary row (im ← re), −1 on a real row (re ← −im) -/
def sg (i : Nat) : α := if odd i = true then F.one else F.neg F.one

theorem sg_sq (i : Nat) : F.mul (sg F i) (sg F i) = F.one := by
  unfold sg
  cases odd i with
  | true => exact F.mul_one F.one
  | false =>
      show F.mul (F.neg F.one) (F.neg F.one) = F.one
      rw [F.neg_mul, mul_neg, F.neg_neg, F.mul_one]

/-- "times i" on R^2n -/
def uN : Mat α := fun i j => if j = pr i then sg F i else F.zero
/-- its inverse, the transpose -/
def vN : Mat α := tr (uN F)

/-- an index list that holds the partner of each of its members -/
def Closed (l : List Nat) : Prop := ∀ i, List.Mem i l → List.Mem (pr i) l

theorem mul_ite (a : α) (c : α) (k j : Nat) :
    F.mul a (if k = j then c else F.zero) = F.mul (F.mul a c) (if k = j then F.one else F.zero) := by
  match Nat.decEq k j with
  | isTrue h => rw [if_pos h, if_pos h, F.mul_one]
  | isFalse h => rw [if_neg h, if_neg h, F.mul_zero, F.mul_zero]

theorem uv_one (l : List Nat) (hn : NoDup l) (hc : Closed l) : meq l (matMul F l (uN F) (vN F)) (matOne F) := by
  intro i j _ hj
  show S F l (fun k => F.mul (if k = pr i then sg F i else F.zero) (if k = pr j then sg F j else F.zero)) = _
  rw [S_congr F l (fun k _ => mul_ite F _ (sg F j) k (pr j))]
  rw [S_delta F _ (pr j) l hn (hc j hj)]
  show F.mul (if pr j = pr i then sg F i else F.zero) (sg F j) = if i = j then F.one else F.zero
  match Nat.decEq i j with
  | isTrue h => rw [if_pos (congrArg pr h).symm, if_pos h, h, sg_sq]
  | isFalse h =>
      rw [if_neg (fun e => h (pr_inj e).symm), if_neg h, zero_mul]

theorem vu_one (l : List Nat) (hn : NoDup l) (hc : Closed l) : meq l (matMul F l (vN F) (uN F)) (matOne F) := by
  intro i j hi _
  show S F l (fun k => F.mul (if i = pr k then sg F k else F.zero) (if j = pr k then sg F k else F.zero)) = _
  have hk : ∀ k, List.Mem k l →
      F.mul (if i = pr k then sg F k else F.zero) (if j = pr k then sg F k else F.zero) =
      F.mul (F.mul (if j = pr k then sg F k else F.zero) (sg F (pr i))) (if k = pr i then F.one else F.zero) := by
    intro k _
    match Nat.decEq k (pr i) with
    | isTrue h =>
        have e : i = pr k := by rw [h, pr_pr]
        rw [if_pos e, if_pos h, F.mul_one, F.mul_comm, h]
    | isFalse h =>
        have e : ¬ i = pr k := fun e => h (by rw [e, pr_pr])
        rw [if_neg e, if_neg h, zero_mul, F.mul_zero]
  rw [S_congr F l hk, S_delta F _ (pr i) l hn (hc i hi)]
  show F.mul (if j = pr (pr i) then sg F (pr i) else F.zero) (sg F (pr i)) = if i = j then F.one else F.zero
  rw [pr_pr]
  match Nat.decEq i j with
  | isTrue h => rw [if_pos h.symm, if_pos h, sg_sq]
  | isFalse h => rw [if_neg (fun e => h e.symm), if_neg h, zero_mul]

/-- **"times i" is a complex structure on every paired index list** -/
def cstrN (l : List Nat) (hn : NoDup l) (hc : Closed l) : CStr F l :=
  ⟨uN F, vN F, uv_one F l hn hc, vu_one F l hn hc, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ### the index list of C^n -/

/-- 2k -/
def ev : Nat → Nat
  | 0 => 0
  | k + 1 => ev k + 2

theorem pr_ev : ∀ k, pr (ev k) = ev k + 1
  | 0 => rfl
  | k + 1 => by
      show pr (ev k) + 2 = ev k + 2 + 1
      rw [pr_ev k]

theorem pr_ev1 : ∀ k, pr (ev k + 1) = ev k
  | 0 => rfl
  | k + 1 => by
      show pr (ev k + 1) + 2 = ev k + 2
      rw [pr_ev1 k]

/-- C^n: [re, im] of coordinate n−1, …, of coordinate 0 -/
def cl : Nat → List Nat
  | 0 => []
  | k + 1 => ev k :: (ev k + 1) :: cl k

theorem cl_lt : ∀ k i, List.Mem i (cl k) → i < ev k
  | 0, _, h => nomatch h
  | k + 1, i, h => by
      cases h with
      | head => exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
      | tail _ h =>
          cases h with
          | head => exact Nat.lt_succ_self _
          | tail _ h => exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (cl_lt k i h))

theorem cl_nodup : ∀ k, NoDup (cl k)
  | 0 => True.intro
  | k + 1 => by
      refine ⟨fun h => ?_, fun h => Nat.lt_irrefl _ (Nat.lt_of_succ_lt (cl_lt k _ h)), cl_nodup k⟩
      match C2.mem_cons_inv h with
      | .inl e => exact Nat.succ_ne_self _ e.symm
      | .inr h => exact Nat.lt_irrefl _ (cl_lt k _ h)

theorem cl_closed : ∀ k, Closed (cl k)
  | 0 => fun _ h => nomatch h
  | k + 1 => fun i h => by
      cases h with
      | head => rw [pr_ev]; exact List.Mem.tail _ (List.Mem.head _)
      | tail _ h =>
          cases h with
          | head => rw [pr_ev1]; exact List.Mem.head _
          | tail _ h => exact List.Mem.tail _ (List.Mem.tail _ (cl_closed k i h))

/-- **C^n has a complex structure for every n, over every ordered field of the kernel** -/
def cstr (n : Nat) : CStr F (cl n) := cstrN F (cl n) (cl_nodup n) (cl_closed n)

/-- **…so in C^n, for every n, a state splits along a complex question exactly when their projections commute** -/
theorem cx_splits_iff_comm_n (I : QZ12.Inv F) (n : Nat) (s a : CProj F (cl n) (cl_nodup n) (cstr F n)) :
    (cxLat F (cl n) (cl_nodup n) I (cstr F n)).le s ((cxLat F (cl n) (cl_nodup n) I (cstr F n)).join
      ((cxLat F (cl n) (cl_nodup n) I (cstr F n)).meet s a)
      ((cxLat F (cl n) (cl_nodup n) I (cstr F n)).meet s ((cxLat F (cl n) (cl_nodup n) I (cstr F n)).neg a)))
      ↔ QZ9.Comm (QZ8.matAlg F (cl n) (cl_nodup n)) s.1 a.1 :=
  cx_splits_iff_comm F (cl n) (cl_nodup n) I (cstr F n) s a

end QZ17N

#print axioms QZ17N.pr_pr
#print axioms QZ17N.pr_inj
#print axioms QZ17N.sg_sq
#print axioms QZ17N.mul_ite
#print axioms QZ17N.uv_one
#print axioms QZ17N.vu_one
#print axioms QZ17N.pr_ev
#print axioms QZ17N.pr_ev1
#print axioms QZ17N.cl_lt
#print axioms QZ17N.cl_nodup
#print axioms QZ17N.cl_closed
#print axioms QZ17N.cx_splits_iff_comm_n
