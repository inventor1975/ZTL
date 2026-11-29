import QZ18
import QZ27B
import QZ27A

/-!
# QZ27P — Pauli strings as the kernel's matrices of dimension 2·2^n, and how they multiply. Zero axioms.

(2026-11-29. Written with AI: Logic1. Stage 3 of part A of QZ27; stands on Logic2's `QZ27B.mixed`.)

A signed Pauli string is a phase i^k (k = 0..3) and one letter per qubit; a letter is X^x·Z^z (x, z bits), so
Y = i·X·Z is the letter (1, 1) with one more unit of phase. The kernel's field is real, so i is the real 2×2 matrix
J = [[0, −1], [1, 0]] and it is the FIRST Kronecker factor; the letters follow, each by `QZ27B.kron2`:

  `Rf a b Ls`   the matrix of the string with phase k = 2a + b and letters Ls (the head of the list is the LAST
                factor - the lowest bit of the index); over the index list `idx Ls` (2·2^n indices)
  `R_neg`       minus the matrix is the matrix with two more units of phase
  `R_mul`       THE BIT-ROW RULE: the product of the matrices of two strings is the matrix of the string whose
                letters are the bitwise sums, and whose phase is the sum of the phases plus two for every qubit
                where the first string has Z and the second has X

Every 2×2 fact is a check on integers by `decide`, carried into the field by `QZ18.zi`; the step to n qubits is
`QZ27B.mixed`. Nothing here says yet that such a matrix is a projection's operator or which strings commute: that
is read off `R_mul` in the next stage.
-/

namespace QZ27P
open ZNet QZ8 QZ18 QZ27B

/-! ### 2×2 integer matrices: the phase and the letters -/

def e2 (a b c d : Z2) : ZM := fun i j =>
  match i, j with
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d
  | _, _ => (0, 0)

/-- minus an integer -/
def zng (x : Z2) : Z2 := (x.2, x.1)
def sg (s : Bool) (x : Z2) : Z2 := cond s (zng x) x

/-- i^(2a + b) as a real 2×2 matrix: 1, J, −1, −J -/
def jm (a b : Bool) : ZM :=
  cond b (e2 (0, 0) (sg a (0, 1)) (sg a (1, 0)) (0, 0)) (e2 (sg a (1, 0)) (0, 0) (0, 0) (sg a (1, 0)))

/-- the letter X^x·Z^z -/
def lm (x z : Bool) : ZM :=
  match x, z with
  | false, false => e2 (1, 0) (0, 0) (0, 0) (1, 0)
  | true, false => e2 (0, 0) (1, 0) (1, 0) (0, 0)
  | false, true => e2 (1, 0) (0, 0) (0, 0) (0, 1)
  | true, true => e2 (0, 0) (0, 1) (1, 0) (0, 0)

/-- the phases add: i^(2a+b)·i^(2a'+b') -/
theorem jm_mul : ∀ a b a' b' : Bool,
    zchk [0, 1] (zmm [0, 1] (jm a b) (jm a' b')) (jm (xor (xor a a') (b && b')) (xor b b')) = true := by decide +kernel

/-- the letters multiply: X^x Z^z · X^x' Z^z' = (−1)^(z·x') X^(x+x') Z^(z+z') -/
theorem lm_mul : ∀ x z x' z' : Bool,
    zchk [0, 1] (zmm [0, 1] (lm x z) (lm x' z')) (fun i j => sg (z && x') (lm (xor x x') (xor z z') i j)) = true := by
  decide +kernel

/-- minus a phase is two more units of it -/
theorem jm_neg : ∀ a b : Bool, zchk [0, 1] (fun i j => zng (jm a b i j)) (jm (!a) b) = true := by decide +kernel

/-- NEGATIVE CONTROL: the check sees a wrong sign - Z·X is not +X·Z -/
theorem lm_mul_sign : zchk [0, 1] (zmm [0, 1] (lm false true) (lm true false)) (lm true true) = false := by decide +kernel

/-! ### into the field -/

variable {α : Type} (F : OF α)

theorem zi_zng (x : Z2) : zi F (zng x) = F.neg (zi F x) := by
  show F.add (nat F x.2) (F.neg (nat F x.1)) = F.neg (F.add (nat F x.1) (F.neg (nat F x.2)))
  rw [ZNet.neg_add, F.neg_neg, F.add_comm]

/-- the product of two integer matrices in the field is the integer product in the field, at every index -/
theorem zmat_mul (l : List Nat) (A B : ZM) (i j : Nat) :
    matMul F l (zmat F A) (zmat F B) i j = zi F (zmm l A B i j) := by
  show S F l (fun k => F.mul (zi F (A i k)) (zi F (B k j))) = zi F (zS l (fun k => zmul (A i k) (B k j)))
  rw [zi_S]
  exact S_congr F l (fun k _ => (zi_mul F (A i k) (B k j)).symm)

theorem bit_mem : ∀ i, List.Mem (bit i) [0, 1]
  | 0 => List.Mem.head _
  | 1 => List.Mem.tail _ (List.Mem.head _)
  | n + 2 => bit_mem n

/-! ### strings -/

/-- the index list of a string: 2 (for the phase) times 2 per letter -/
def idx : List (Bool × Bool) → List Nat
  | [] => [0, 1]
  | _ :: Ls => dbl (idx Ls)

/-- THE MATRIX OF A STRING: phase 2a + b, letters Ls -/
def Rf (a b : Bool) : List (Bool × Bool) → Mat α
  | [] => zmat F (jm a b)
  | L :: Ls => kron2 F (Rf a b Ls) (zmat F (lm L.1 L.2))

/-- MINUS THE MATRIX OF A STRING IS THE STRING WITH TWO MORE UNITS OF PHASE -/
theorem R_neg (a b : Bool) : ∀ (Ls : List (Bool × Bool)) (i j : Nat), List.Mem i (idx Ls) → List.Mem j (idx Ls) →
    F.neg (Rf F a b Ls i j) = Rf F (!a) b Ls i j
  | [], i, j, hi, hj => by
      show F.neg (zi F (jm a b i j)) = zi F (jm (!a) b i j)
      rw [← zi_zng]
      exact zi_congr F (zchk_sound (jm_neg a b) i j hi hj)
  | L :: Ls, i, j, hi, hj => by
      show F.neg (F.mul (Rf F a b Ls (half i) (half j)) (zi F (lm L.1 L.2 (bit i) (bit j)))) =
        F.mul (Rf F (!a) b Ls (half i) (half j)) (zi F (lm L.1 L.2 (bit i) (bit j)))
      rw [← F.neg_mul, R_neg a b Ls (half i) (half j) (mem_half _ hi) (mem_half _ hj)]

/-! ### two strings of the same length, letter against letter -/

/-- the letters of the first, of the second, and of the product -/
def fstS : List ((Bool × Bool) × (Bool × Bool)) → List (Bool × Bool)
  | [] => []
  | (L, _) :: Zs => L :: fstS Zs
def sndS : List ((Bool × Bool) × (Bool × Bool)) → List (Bool × Bool)
  | [] => []
  | (_, L') :: Zs => L' :: sndS Zs
def mulS : List ((Bool × Bool) × (Bool × Bool)) → List (Bool × Bool)
  | [] => []
  | (L, L') :: Zs => (xor L.1 L'.1, xor L.2 L'.2) :: mulS Zs
/-- the parity of the qubits where the first has Z and the second has X -/
def sgnS : List ((Bool × Bool) × (Bool × Bool)) → Bool
  | [] => false
  | (L, L') :: Zs => xor (L.2 && L'.1) (sgnS Zs)

theorem idx_fst : ∀ Zs, idx (fstS Zs) = idx (mulS Zs)
  | [] => rfl
  | (_, _) :: Zs => congrArg dbl (idx_fst Zs)

theorem hi_flip : ∀ a a' b b' t : Bool,
    (!(xor (xor (xor a a') (b && b')) t)) = xor (xor (xor a a') (b && b')) (xor true t) := by decide

/-- THE BIT-ROW RULE -/
theorem R_mul (a b a' b' : Bool) : ∀ (Zs : List ((Bool × Bool) × (Bool × Bool))) (i j : Nat),
    List.Mem i (idx (fstS Zs)) → List.Mem j (idx (fstS Zs)) →
    matMul F (idx (fstS Zs)) (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)) i j =
      Rf F (xor (xor (xor a a') (b && b')) (sgnS Zs)) (xor b b') (mulS Zs) i j
  | [], i, j, hi, hj => by
      show matMul F [0, 1] (zmat F (jm a b)) (zmat F (jm a' b')) i j =
        zi F (jm (xor (xor (xor a a') (b && b')) false) (xor b b') i j)
      rw [zmat_mul, Bool.xor_false]
      exact zi_congr F (zchk_sound (jm_mul a b a' b') i j hi hj)
  | (L, L') :: Zs, i, j, hi, hj => by
      have ih := R_mul a b a' b' Zs (half i) (half j) (mem_half _ hi) (mem_half _ hj)
      have lt : matMul F [0, 1] (zmat F (lm L.1 L.2)) (zmat F (lm L'.1 L'.2)) (bit i) (bit j) =
          zi F (sg (L.2 && L'.1) (lm (xor L.1 L'.1) (xor L.2 L'.2) (bit i) (bit j))) := by
        rw [zmat_mul]
        exact zi_congr F (zchk_sound (lm_mul L.1 L.2 L'.1 L'.2) (bit i) (bit j) (bit_mem i) (bit_mem j))
      show matMul F (dbl (idx (fstS Zs))) (kron2 F (Rf F a b (fstS Zs)) (zmat F (lm L.1 L.2)))
          (kron2 F (Rf F a' b' (sndS Zs)) (zmat F (lm L'.1 L'.2))) i j =
        F.mul (Rf F (xor (xor (xor a a') (b && b')) (xor (L.2 && L'.1) (sgnS Zs))) (xor b b') (mulS Zs) (half i) (half j))
          (zi F (lm (xor L.1 L'.1) (xor L.2 L'.2) (bit i) (bit j)))
      rw [mixed]
      show F.mul (matMul F (idx (fstS Zs)) (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)) (half i) (half j))
          (matMul F [0, 1] (zmat F (lm L.1 L.2)) (zmat F (lm L'.1 L'.2)) (bit i) (bit j)) = _
      rw [ih, lt]
      cases hs : (L.2 && L'.1) with
      | false => rw [Bool.false_xor]; rfl
      | true =>
          show F.mul _ (zi F (zng _)) = _
          rw [zi_zng, F.mul_comm, F.neg_mul, F.mul_comm, ← F.neg_mul,
            R_neg F _ _ (mulS Zs) (half i) (half j) (idx_fst Zs ▸ mem_half _ hi) (idx_fst Zs ▸ mem_half _ hj), hi_flip]

/-! ### the identity, the transpose, the square -/

theorem jm_one : zchk [0, 1] (jm false false) (zone 1) = true := by decide +kernel
theorem lm_one : zchk [0, 1] (lm false false) (zone 1) = true := by decide +kernel
/-- the transpose of a phase: J is antisymmetric -/
theorem jm_tr : ∀ a b : Bool, zchk [0, 1] (fun i j => jm a b j i) (jm (xor a b) b) = true := by decide +kernel
/-- the transpose of a letter: X·Z is antisymmetric -/
theorem lm_tr : ∀ x z : Bool, zchk [0, 1] (fun i j => lm x z j i) (fun i j => sg (z && x) (lm x z i j)) = true := by
  decide +kernel

/-- n + 1 is not 0. `Nat.succ_ne_zero` carries `propext` in Lean 4.29.1 (MEASURED 2026-11-29, probe_ax.lean) -/
theorem sne (m : Nat) : m + 1 ≠ 0 := fun h => Nat.noConfusion h

/-- an index is its half and its last bit -/
theorem hb0 : ∀ j, half 0 = half j → bit 0 = bit j → 0 = j
  | 0, _, _ => rfl
  | 1, _, h => absurd h.symm (sne 0)
  | _ + 2, h, _ => absurd h.symm (sne _)

theorem hb1 : ∀ j, half 1 = half j → bit 1 = bit j → 1 = j
  | 0, _, h => absurd h (sne 0)
  | 1, _, _ => rfl
  | _ + 2, h, _ => absurd h.symm (sne _)

theorem hb_inj : ∀ i j, half i = half j → bit i = bit j → i = j
  | 0, j, h, k => hb0 j h k
  | 1, j, h, k => hb1 j h k
  | m + 2, j, h, k =>
      match j, h, k with
      | 0, h, _ => absurd h (sne _)
      | 1, h, _ => absurd h (sne _)
      | n + 2, h, k => congrArg (· + 2) (hb_inj m n (Nat.succ.inj h) k)

/-- 1 ⊗ 1 = 1, at every index -/
theorem one_kron (i j : Nat) : kron2 F (matOne F) (matOne F) i j = matOne F i j := by
  show F.mul (if half i = half j then F.one else F.zero) (if bit i = bit j then F.one else F.zero) =
    (if i = j then F.one else F.zero)
  match Nat.decEq i j with
  | isTrue h => rw [if_pos h, if_pos (congrArg half h), if_pos (congrArg bit h), F.mul_one]
  | isFalse h =>
      rw [if_neg h]
      match Nat.decEq (half i) (half j) with
      | isFalse h1 => rw [if_neg h1, F.mul_comm, F.mul_zero]
      | isTrue h1 =>
          match Nat.decEq (bit i) (bit j) with
          | isTrue h2 => exact absurd (hb_inj i j h1 h2) h
          | isFalse h2 => rw [if_neg h2, F.mul_zero]

/-- every letter is the identity -/
def IsI : List (Bool × Bool) → Prop
  | [] => True
  | L :: Ls => L = (false, false) ∧ IsI Ls

/-- THE STRING OF IDENTITIES WITH PHASE 0 IS THE IDENTITY MATRIX -/
theorem R_one : ∀ (Ls : List (Bool × Bool)) (i j : Nat), IsI Ls → List.Mem i (idx Ls) → List.Mem j (idx Ls) →
    Rf F false false Ls i j = matOne F i j
  | [], i, j, _, hi, hj => by
      show zi F (jm false false i j) = matOne F i j
      rw [← zi_zone1 F]
      exact zi_congr F (zchk_sound jm_one i j hi hj)
  | L :: Ls, i, j, ⟨hL, hI⟩, hi, hj => by
      subst hL
      show F.mul (Rf F false false Ls (half i) (half j)) (zi F (lm false false (bit i) (bit j))) = matOne F i j
      rw [R_one Ls _ _ hI (mem_half _ hi) (mem_half _ hj),
        zi_congr F (zchk_sound lm_one (bit i) (bit j) (bit_mem i) (bit_mem j)), zi_zone1 F]
      exact one_kron F i j

/-- the parity of the letters X·Z (the Y's) -/
def yS : List (Bool × Bool) → Bool
  | [] => false
  | L :: Ls => xor (L.2 && L.1) (yS Ls)

theorem tr_flip : ∀ a b t : Bool, (!(xor a (xor b t))) = xor a (xor b (xor true t)) := by decide

/-- THE TRANSPOSE OF A STRING'S MATRIX: the sign (−1)^(b + number of Y's) -/
theorem R_tr (a b : Bool) : ∀ (Ls : List (Bool × Bool)) (i j : Nat), List.Mem i (idx Ls) → List.Mem j (idx Ls) →
    Rf F a b Ls j i = Rf F (xor a (xor b (yS Ls))) b Ls i j
  | [], i, j, hi, hj => by
      show zi F (jm a b j i) = zi F (jm (xor a (xor b false)) b i j)
      rw [Bool.xor_false]
      exact zi_congr F (zchk_sound (jm_tr a b) i j hi hj)
  | L :: Ls, i, j, hi, hj => by
      show F.mul (Rf F a b Ls (half j) (half i)) (zi F (lm L.1 L.2 (bit j) (bit i))) =
        F.mul (Rf F (xor a (xor b (xor (L.2 && L.1) (yS Ls)))) b Ls (half i) (half j)) (zi F (lm L.1 L.2 (bit i) (bit j)))
      rw [R_tr a b Ls (half i) (half j) (mem_half _ hi) (mem_half _ hj),
        zi_congr F (zchk_sound (lm_tr L.1 L.2) (bit i) (bit j) (bit_mem i) (bit_mem j))]
      cases hs : (L.2 && L.1) with
      | false => rw [Bool.false_xor]; rfl
      | true =>
          show F.mul _ (zi F (zng _)) = _
          rw [zi_zng, F.mul_comm, F.neg_mul, F.mul_comm, ← F.neg_mul,
            R_neg F _ _ Ls (half i) (half j) (mem_half _ hi) (mem_half _ hj), tr_flip]

/-- a string against itself -/
def dup : List (Bool × Bool) → List ((Bool × Bool) × (Bool × Bool))
  | [] => []
  | L :: Ls => (L, L) :: dup Ls

theorem xs : ∀ a : Bool, xor a a = false := by decide
theorem fst_dup : ∀ Ls, fstS (dup Ls) = Ls
  | [] => rfl
  | L :: Ls => congrArg (L :: ·) (fst_dup Ls)
theorem snd_dup : ∀ Ls, sndS (dup Ls) = Ls
  | [] => rfl
  | L :: Ls => congrArg (L :: ·) (snd_dup Ls)
theorem sgn_dup : ∀ Ls, sgnS (dup Ls) = yS Ls
  | [] => rfl
  | L :: Ls => congrArg (xor (L.2 && L.1)) (sgn_dup Ls)
theorem mul_dup : ∀ Ls, IsI (mulS (dup Ls))
  | [] => trivial
  | L :: Ls => ⟨by show (xor L.1 L.1, xor L.2 L.2) = (false, false); rw [xs, xs], mul_dup Ls⟩

/-- A HERMITIAN STRING (the low bit of the phase is the parity of its Y's) HAS A SYMMETRIC MATRIX -/
theorem R_sym (a : Bool) (Ls : List (Bool × Bool)) : sym (idx Ls) (Rf F a (yS Ls) Ls) := fun i j hi hj => by
  have h := R_tr F a (yS Ls) Ls j i hj hi
  rw [xs, Bool.xor_false] at h
  exact h

/-- … AND ITS SQUARE IS THE IDENTITY -/
theorem R_sq (a : Bool) (Ls : List (Bool × Bool)) :
    meq (idx Ls) (matMul F (idx Ls) (Rf F a (yS Ls) Ls) (Rf F a (yS Ls) Ls)) (matOne F) := fun i j hi hj => by
  have h := R_mul F a (yS Ls) a (yS Ls) (dup Ls) i j (by rw [fst_dup]; exact hi) (by rw [fst_dup]; exact hj)
  rw [fst_dup, snd_dup, sgn_dup, xs a, xs (yS Ls), Bool.false_xor, Bool.and_self, xs (yS Ls)] at h
  rw [h]
  exact R_one F (mulS (dup Ls)) i j (mul_dup Ls) (by rw [← idx_fst, fst_dup]; exact hi) (by rw [← idx_fst, fst_dup]; exact hj)

/-! ### the projection of a ±1 matrix: P = (1 + M)/2

Said for ANY matrix M that is symmetric and squares to the identity on the index list (a Hermitian string's matrix
is one: `R_sym`, `R_sq`). No matrix of the size is ever multiplied out: every statement is by the algebra. -/

section projection
variable (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l) (h1 : F.one ≠ F.zero)

include h1 in
theorem two_ne : nat F 2 ≠ F.zero := nat_ne_zero F h1 2 (fun h => Nat.noConfusion h)

theorem dbl_eq (x : α) : F.add x x = F.mul (nat F 2) x := by
  show F.add x x = F.mul (F.add (F.add F.zero F.one) F.one) x
  rw [ZNet.zero_add, ZNet.add_mul, F.mul_comm F.one x, F.mul_one]

include h1 in
/-- half of x + x is x -/
theorem hf_dbl (x : α) : F.mul (sc F I 2) (F.add x x) = x := by
  rw [dbl_eq, ← F.mul_assoc, sc_mul F I 2 (two_ne F h1), F.mul_comm, F.mul_one]

/-- THE PROJECTION (1 + M)/2 -/
def Pm (M : Mat α) : Mat α := fun i j => F.mul (sc F I 2) (F.add (matOne F i j) (M i j))

include h1 in
/-- P + P = 1 + M: the kernel's own tie of a Pauli question to its projection (`QZ18.pauli_cert`) -/
theorem P_double (M : Mat α) : meq l (matAdd F (Pm F I M) (Pm F I M)) (matAdd F (matOne F) M) := fun i j _ _ => by
  show F.add (F.mul (sc F I 2) (F.add (matOne F i j) (M i j))) (F.mul (sc F I 2) (F.add (matOne F i j) (M i j))) =
    F.add (matOne F i j) (M i j)
  rw [← F.mul_add, hf_dbl F I h1]

theorem smul_l (c : α) (A B : Mat α) (i j : Nat) :
    matMul F l (fun i j => F.mul c (A i j)) B i j = F.mul c (matMul F l A B i j) := by
  show S F l (fun k => F.mul (F.mul c (A i k)) (B k j)) = F.mul c (S F l (fun k => F.mul (A i k) (B k j)))
  rw [← S_mul]
  exact S_congr F l (fun k _ => F.mul_assoc _ _ _)

theorem smul_r (c : α) (A B : Mat α) (i j : Nat) :
    matMul F l A (fun i j => F.mul c (B i j)) i j = F.mul c (matMul F l A B i j) := by
  show S F l (fun k => F.mul (A i k) (F.mul c (B k j))) = F.mul c (S F l (fun k => F.mul (A i k) (B k j)))
  rw [← S_mul]
  exact S_congr F l (fun k _ => mlc F _ _ _)

theorem P_mul (M M' : Mat α) (i j : Nat) :
    matMul F l (Pm F I M) (Pm F I M') i j =
      F.mul (sc F I 2) (F.mul (sc F I 2) (matMul F l (matAdd F (matOne F) M) (matAdd F (matOne F) M') i j)) := by
  show matMul F l (fun i j => F.mul (sc F I 2) (matAdd F (matOne F) M i j))
    (fun i j => F.mul (sc F I 2) (matAdd F (matOne F) M' i j)) i j = _
  rw [smul_l, smul_r]

include hn in
/-- (1 + M)(1 + M) = (1 + M) + (1 + M) where M·M = 1 -/
theorem sq_one_add {M : Mat α} (hs : meq l (matMul F l M M) (matOne F)) :
    meq l (matMul F l (matAdd F (matOne F) M) (matAdd F (matOne F) M))
      (matAdd F (matAdd F (matOne F) M) (matAdd F (matOne F) M)) :=
  (matAlg F l hn).trans ((matAlg F l hn).mul_add _ _ _)
    ((matAlg F l hn).add_congr ((matAlg F l hn).mul_one _)
      ((matAlg F l hn).trans ((matAlg F l hn).add_mul _ _ _)
        ((matAlg F l hn).trans ((matAlg F l hn).add_congr ((matAlg F l hn).one_mul M) hs)
          (fun _ _ _ _ => F.add_comm _ _))))

include h1 in
/-- (1 + M)/2 IS A SYMMETRIC PROJECTION: a member of the kernel's lattice `QZ12.projLat` -/
theorem P_good {M : Mat α} (hy : sym l M) (hs : meq l (matMul F l M M) (matOne F)) : QZ12.Good F l hn (Pm F I M) :=
  ⟨fun i j hi hj => by
      show F.mul (sc F I 2) (F.add (matOne F i j) (M i j)) = F.mul (sc F I 2) (F.add (matOne F j i) (M j i))
      rw [QZ12.one_sym F l i j hi hj, hy i j hi hj],
   fun i j hi hj => by
      show matMul F l (Pm F I M) (Pm F I M) i j = Pm F I M i j
      rw [P_mul, sq_one_add F l hn hs i j hi hj]
      show F.mul (sc F I 2) (F.mul (sc F I 2) (F.add (F.add (matOne F i j) (M i j)) (F.add (matOne F i j) (M i j)))) =
        F.mul (sc F I 2) (F.add (matOne F i j) (M i j))
      rw [hf_dbl F I h1]⟩

/-- the projections of two matrices that commute, commute -/
theorem P_comm {M M' : Mat α} (hc : QZ9.Comm (matAlg F l hn) M M') :
    QZ9.Comm (matAlg F l hn) (Pm F I M) (Pm F I M') := fun i j hi hj => by
  have c : QZ9.Comm (matAlg F l hn) (matAdd F (matOne F) M) (matAdd F (matOne F) M') :=
    QZ27A.comm_add _ (QZ27A.comm_one _ _)
      (QZ9.comm_symm _ (QZ27A.comm_add _ (QZ27A.comm_one _ M') (QZ9.comm_symm _ hc)))
  show matMul F l (Pm F I M) (Pm F I M') i j = matMul F l (Pm F I M') (Pm F I M) i j
  have e : matMul F l (matAdd F (matOne F) M) (matAdd F (matOne F) M') i j =
      matMul F l (matAdd F (matOne F) M') (matAdd F (matOne F) M) i j := c i j hi hj
  rw [P_mul, P_mul, e]

theorem op_entry {p o m : α} (h : F.add p p = F.add o m) : m = F.add p (F.neg (F.add o (F.neg p))) := by
  have e1 : F.add (F.neg o) (F.add o m) = m := by
    rw [← F.add_assoc (F.neg o) o m, F.add_comm (F.neg o) o, F.add_neg, ZNet.zero_add]
  have e2 : F.add p (F.add (F.neg o) p) = F.add (F.neg o) (F.add p p) := by
    rw [← F.add_assoc p (F.neg o) p, F.add_comm p (F.neg o), F.add_assoc (F.neg o) p p]
  rw [ZNet.neg_add, F.neg_neg, e2, h, e1]

/-- P + P = 1 + M → M IS THE ±1 OPERATOR OF P in the sense of `QZ27A.IsOp`: M = P − (1 − P) -/
theorem isOp_double {P M : Mat α} (h : meq l (matAdd F P P) (matAdd F (matOne F) M)) :
    QZ27A.IsOp (matAlg F l hn) M P := fun i j hi hj => op_entry F (h i j hi hj)

theorem dbl_ng {o p m : α} (e : F.add p p = F.add o m) :
    F.add (F.add o (F.neg p)) (F.add o (F.neg p)) = F.add o (F.neg m) := by
  have s1 : F.add (F.neg p) (F.add o (F.neg p)) = F.add o (F.neg (F.add p p)) := by
    rw [ZNet.neg_add, ← F.add_assoc (F.neg p) o (F.neg p), F.add_comm (F.neg p) o, F.add_assoc o (F.neg p) (F.neg p)]
  rw [F.add_assoc o (F.neg p) (F.add o (F.neg p)), s1, e, ZNet.neg_add, ← F.add_assoc o (F.neg o) (F.neg m), F.add_neg,
    ZNet.zero_add]

/-- … AND −M IS THE OPERATOR OF THE COMPLEMENT 1 − P -/
theorem isOp_ng {P M : Mat α} (h : meq l (matAdd F P P) (matAdd F (matOne F) M)) :
    QZ27A.IsOp (matAlg F l hn) (fun i j => F.neg (M i j)) (matSub F (matOne F) P) :=
  isOp_double F l hn (P := matSub F (matOne F) P) (fun i j hi hj => dbl_ng F (h i j hi hj))


/-! ### fixed by the operator → inside the projection; the projection of a product -/

theorem dbl_cancel {x y : α} (h : F.add x x = F.add y y) : x = y :=
  F.le_antisymm (F.le_of_double (by rw [h]; exact F.le_refl _)) (F.le_of_double (by rw [h]; exact F.le_refl _))

/-- X + X = 1 + G, and v is fixed by G from both sides → v ≤ X -/
theorem le_of_fix {v X G : Mat α} (hd : meq l (matAdd F X X) (matAdd F (matOne F) G))
    (fl : meq l (matMul F l G v) v) (fr : meq l (matMul F l v G) v) : QZ7.Le (matAlg F l hn) v X :=
  have e1 : (matAlg F l hn).eqv (matAdd F (matMul F l v X) (matMul F l v X)) (matAdd F v v) :=
    (matAlg F l hn).trans ((matAlg F l hn).symm ((matAlg F l hn).mul_add v X X))
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl v) hd)
        ((matAlg F l hn).trans ((matAlg F l hn).mul_add v (matOne F) G)
          ((matAlg F l hn).add_congr ((matAlg F l hn).mul_one v) fr)))
  have e2 : (matAlg F l hn).eqv (matAdd F (matMul F l X v) (matMul F l X v)) (matAdd F v v) :=
    (matAlg F l hn).trans ((matAlg F l hn).symm ((matAlg F l hn).add_mul X X v))
      ((matAlg F l hn).trans ((matAlg F l hn).mul_congr hd ((matAlg F l hn).refl v))
        ((matAlg F l hn).trans ((matAlg F l hn).add_mul (matOne F) G v)
          ((matAlg F l hn).add_congr ((matAlg F l hn).one_mul v) fl)))
  ⟨fun i j hi hj => dbl_cancel F (x := matMul F l v X i j) (y := v i j) (e1 i j hi hj),
   fun i j hi hj => dbl_cancel F (x := matMul F l X v i j) (y := v i j) (e2 i j hi hj)⟩

end projection

section ring
variable (R : VR.CSR.CR α)
theorem r4 (a b c d : α) : R.r (R.add (R.add a d) (R.add a d))
    (R.add (R.add (R.add a b) (R.add c d)) (R.add (R.add a (R.neg b)) (R.neg (R.add c (R.neg d))))) := by cr_ring R
end ring

section projection2
variable (l : List Nat) (hn : NoDup l)

include hn in
/-- THE PROJECTION OF A PRODUCT: with P + P = 1 + M and Q + Q = 1 + N, the matrix X = P·Q + (1 − P)·(1 − Q)
("the two answers agree") has X + X = 1 + M·N. Pure algebra: 1 = (P + P')(Q + Q'), M·N = (P − P')(Q − Q'). -/
theorem same_double {P Q M N : Mat α} (hP : meq l (matAdd F P P) (matAdd F (matOne F) M))
    (hQ : meq l (matAdd F Q Q) (matAdd F (matOne F) N)) :
    meq l (matAdd F (matAdd F (matMul F l P Q) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q)))
        (matAdd F (matMul F l P Q) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q))))
      (matAdd F (matOne F) (matMul F l M N)) := fun i j hi hj => by
  have e1 : matOne F i j = F.add (F.add (matMul F l P Q i j) (matMul F l (matSub F (matOne F) P) Q i j)) (F.add (matMul F l P (matSub F (matOne F) Q) i j) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q) i j)) :=
    QZ27A.one_exp (matAlg F l hn) P Q i j hi hj
  have e2 : matMul F l M N i j = F.add (F.add (matMul F l P Q i j) (F.neg (matMul F l (matSub F (matOne F) P) Q i j))) (F.neg (F.add (matMul F l P (matSub F (matOne F) Q) i j) (F.neg (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q) i j)))) :=
    QZ27A.op_mul_exp (matAlg F l hn) (isOp_double F l hn hP) (isOp_double F l hn hQ) i j hi hj
  show F.add (F.add (matMul F l P Q i j) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q) i j)) (F.add (matMul F l P Q i j) (matMul F l (matSub F (matOne F) P) (matSub F (matOne F) Q) i j)) = F.add (matOne F i j) (matMul F l M N i j)
  rw [e1, e2]
  exact r4 (QZ15.ofCR F) _ _ _ _

end projection2

/-! ### which strings commute -/

def swapS : List ((Bool × Bool) × (Bool × Bool)) → List ((Bool × Bool) × (Bool × Bool))
  | [] => []
  | (L, L') :: Zs => (L', L) :: swapS Zs

theorem xc : ∀ a b : Bool, xor a b = xor b a := by decide
theorem ac : ∀ a b : Bool, (a && b) = (b && a) := by decide
theorem fst_swap : ∀ Zs, fstS (swapS Zs) = sndS Zs
  | [] => rfl
  | (_, L') :: Zs => congrArg (L' :: ·) (fst_swap Zs)
theorem snd_swap : ∀ Zs, sndS (swapS Zs) = fstS Zs
  | [] => rfl
  | (L, _) :: Zs => congrArg (L :: ·) (snd_swap Zs)
theorem mul_swap : ∀ Zs, mulS (swapS Zs) = mulS Zs
  | [] => rfl
  | (L, L') :: Zs => by
      show (xor L'.1 L.1, xor L'.2 L.2) :: mulS (swapS Zs) = (xor L.1 L'.1, xor L.2 L'.2) :: mulS Zs
      rw [mul_swap Zs, xc L'.1 L.1, xc L'.2 L.2]
theorem idx_snd : ∀ Zs, idx (sndS Zs) = idx (fstS Zs)
  | [] => rfl
  | (_, _) :: Zs => congrArg dbl (idx_snd Zs)

/-- TWO STRINGS COMMUTE when the number of qubits where one has Z and the other X has the same parity both ways -/
theorem R_comm (a b a' b' : Bool) (Zs : List ((Bool × Bool) × (Bool × Bool))) (hc : sgnS Zs = sgnS (swapS Zs))
    (i j : Nat) (hi : List.Mem i (idx (fstS Zs))) (hj : List.Mem j (idx (fstS Zs))) :
    matMul F (idx (fstS Zs)) (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)) i j =
      matMul F (idx (fstS Zs)) (Rf F a' b' (sndS Zs)) (Rf F a b (fstS Zs)) i j := by
  have h := R_mul F a' b' a b (swapS Zs) i j (by rw [fst_swap, idx_snd]; exact hi) (by rw [fst_swap, idx_snd]; exact hj)
  rw [fst_swap, snd_swap, mul_swap, idx_snd, ← hc, xc a' a, ac b' b, xc b' b] at h
  rw [R_mul F a b a' b' Zs i j hi hj, h]


end QZ27P

#print axioms QZ27P.jm_mul
#print axioms QZ27P.lm_mul
#print axioms QZ27P.lm_mul_sign
#print axioms QZ27P.zi_zng
#print axioms QZ27P.zmat_mul
#print axioms QZ27P.R_neg
#print axioms QZ27P.R_mul
#print axioms QZ27P.hb_inj
#print axioms QZ27P.one_kron
#print axioms QZ27P.R_one
#print axioms QZ27P.R_tr
#print axioms QZ27P.R_sym
#print axioms QZ27P.R_sq
#print axioms QZ27P.P_double
#print axioms QZ27P.P_good
#print axioms QZ27P.P_comm
#print axioms QZ27P.isOp_double
#print axioms QZ27P.isOp_ng
#print axioms QZ27P.le_of_fix
#print axioms QZ27P.same_double
#print axioms QZ27P.R_comm
