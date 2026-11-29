import ZNet
import QZ8
import QOF

/-!
# QZ27B — the Kronecker product of the kernel's matrices: the mixed-product rule. Zero axioms.

(2026-11-29. Written with AI: Logic2, part B of the QZ27 shape agreed with Logic1 - the bridge from the abstract
algebra of Pauli strings to the kernel's own matrices of dimension 2^n.)

A matrix of the kernel is a function `Nat → Nat → α` read on an index list. One qubit more is the index `2a + b`,
`b ∈ {0, 1}`; the indices are taken apart by `half` and `bit`, defined here by their own recursion (no lemma about
Nat's division or multiplication is used - in Lean 4.29.1 those carry `propext`, MEASURED).

  `kron2 A M`     (A ⊗ M)(i, j) = A(half i, half j) · M(bit i, bit j)      - M the last qubit
  `dbl l`         the index list of one qubit more: 2a, 2a+1 for a in l
  `S_dbl`         a sum over `dbl l` is a sum over l of the two halves
  `mixed`         THE MIXED-PRODUCT RULE: (A ⊗ M)(B ⊗ N) = (A·B) ⊗ (M·N)  (the second factor over [0, 1])
  `dbl_nodup`     one qubit more keeps the index list free of repeats (so `QZ8.matAlg` applies)
  `Control`       Z ⊗ X computed by `kron2` is the textbook 4×4 matrix, by `decide`
-/

namespace QZ27B
open ZNet QZ8

/-- 2a by its own recursion -/
def tw : Nat → Nat
  | 0 => 0
  | n + 1 => tw n + 2

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

def bit : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => bit n

theorem half_tw : ∀ a, half (tw a) = a
  | 0 => rfl
  | a + 1 => by
      show half (tw a) + 1 = a + 1
      rw [half_tw a]

theorem half_tw1 : ∀ a, half (tw a + 1) = a
  | 0 => rfl
  | a + 1 => by
      show half (tw a + 1) + 1 = a + 1
      rw [half_tw1 a]

theorem bit_tw : ∀ a, bit (tw a) = 0
  | 0 => rfl
  | a + 1 => by
      show bit (tw a) = 0
      exact bit_tw a

theorem bit_tw1 : ∀ a, bit (tw a + 1) = 1
  | 0 => rfl
  | a + 1 => by
      show bit (tw a + 1) = 1
      exact bit_tw1 a

/-- the index list of one qubit more -/
def dbl : List Nat → List Nat
  | [] => []
  | a :: l => tw a :: (tw a + 1) :: dbl l

variable {α : Type} (F : OF α)

/-- the Kronecker product, the second factor the last qubit -/
def kron2 (A M : Mat α) : Mat α := fun i j => F.mul (A (half i) (half j)) (M (bit i) (bit j))

theorem S_dbl (f : Nat → α) : ∀ l, S F (dbl l) f = S F l (fun a => F.add (f (tw a)) (f (tw a + 1)))
  | [] => rfl
  | a :: l => by
      show F.add (f (tw a)) (F.add (f (tw a + 1)) (S F (dbl l) f)) =
        F.add (F.add (f (tw a)) (f (tw a + 1))) (S F l (fun a => F.add (f (tw a)) (f (tw a + 1))))
      rw [S_dbl f l, F.add_assoc]

theorem mlc (a b c : α) : F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

theorem m4 (a m b n : α) : F.mul (F.mul a m) (F.mul b n) = F.mul (F.mul a b) (F.mul m n) := by
  rw [F.mul_assoc, mlc F m b n, ← F.mul_assoc]

/-- THE MIXED-PRODUCT RULE: (A ⊗ M)·(B ⊗ N) = (A·B) ⊗ (M·N), at every index -/
theorem mixed (l : List Nat) (A B M N : Mat α) (i j : Nat) :
    matMul F (dbl l) (kron2 F A M) (kron2 F B N) i j =
      kron2 F (matMul F l A B) (matMul F [0, 1] M N) i j := by
  show S F (dbl l) (fun k => F.mul (F.mul (A (half i) (half k)) (M (bit i) (bit k)))
        (F.mul (B (half k) (half j)) (N (bit k) (bit j)))) =
      F.mul (S F l (fun k => F.mul (A (half i) k) (B k (half j))))
        (F.add (F.mul (M (bit i) 0) (N 0 (bit j))) (F.add (F.mul (M (bit i) 1) (N 1 (bit j))) F.zero))
  rw [S_dbl, F.mul_comm, ← S_mul]
  refine S_congr F l (fun a _ => ?_)
  rw [half_tw, half_tw1, bit_tw, bit_tw1, m4 F (A (half i) a) (M (bit i) 0), m4 F (A (half i) a) (M (bit i) 1),
    ← F.mul_add, F.add_zero, F.mul_comm]

/-! ### one qubit more keeps the list free of repeats -/

theorem tw_ne_tw1 : ∀ a b, tw a ≠ tw b + 1 := fun a b h => by
  have e : bit (tw a) = bit (tw b + 1) := congrArg bit h
  rw [bit_tw, bit_tw1] at e
  exact absurd e (by decide)

theorem mem_half : ∀ (l : List Nat) {k : Nat}, List.Mem k (dbl l) → List.Mem (half k) l
  | [], _, h => by cases h
  | a :: l, k, h => by
      cases h with
      | head => rw [half_tw]; exact List.Mem.head l
      | tail _ h' =>
          cases h' with
          | head => rw [half_tw1]; exact List.Mem.head l
          | tail _ h'' => exact List.Mem.tail a (mem_half l h'')

theorem mem_tail_of_ne {x y : Nat} {L : List Nat} (h : List.Mem x (y :: L)) (ne : x ≠ y) : List.Mem x L := by
  cases h with
  | head => exact absurd rfl ne
  | tail _ h' => exact h'

theorem dbl_nodup : ∀ l, NoDup l → NoDup (dbl l)
  | [], _ => trivial
  | a :: l, ⟨ha, hl⟩ => by
      refine ⟨fun m => ?_, fun m => ?_, dbl_nodup l hl⟩
      · have m' := mem_tail_of_ne m (fun e => tw_ne_tw1 a a e)
        have := mem_half l m'
        rw [half_tw] at this
        exact ha this
      · have := mem_half l m
        rw [half_tw1] at this
        exact ha this

end QZ27B

/-! ### CONTROL over the kernel's rationals: `kron2` is the textbook Kronecker product -/

namespace QZ27B.Control
open ZNet QZ8 QOF

def o : QC := qOF.one
def z : QC := qOF.zero
def m : QC := qOF.neg qOF.one
def pZ : Mat QC := fun i j => if i = 0 ∧ j = 0 then o else if i = 1 ∧ j = 1 then m else z
def pX : Mat QC := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then o else z
/-- Z ⊗ X written out by hand, rows 0..3 -/
def zx : Mat QC := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then o else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then m else z

theorem zx_is_kron : ∀ i, i < 4 → ∀ j, j < 4 → kron2 qOF pZ pX i j = zx i j := by decide +kernel

/-- NEGATIVE CONTROL: the entry (2, 3) of Z ⊗ X is −1, not +1 - the check would see a wrong index map -/
theorem zx_neg : kron2 qOF pZ pX 2 3 ≠ o := by decide +kernel

/-- the index list of two qubits is 0, 1, 2, 3 -/
theorem dbl01 : dbl [0, 1] = [0, 1, 2, 3] := rfl

end QZ27B.Control

#print axioms QZ27B.S_dbl
#print axioms QZ27B.mixed
#print axioms QZ27B.dbl_nodup
#print axioms QZ27B.Control.zx_is_kron
#print axioms QZ27B.Control.zx_neg
