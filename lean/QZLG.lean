import ZNet
import ZRound
import QZ7
import QZ8
import QZ9
import QZ15
import QZ19Q3
import QZ20
import VR.Meta.CSRNorm

/-!
# QZLG — measurements in time: a sequential correlation is a Jordan product (Lüders), and Leggett–Garg's
K₃ = 3/2 exactly over Q(√3). Zero axioms. (2026-11-29, written with AI, Logik2 — the kernel side of the QZ judge's
item J1/J2, Logik1's layer of histories.)

1. `jordan_luders`: for any matrix P and any B, with A = 2P − 1 (the ±1 question of P) and P̄ = 1 − P,
       A·B + B·A  =  2·(P·B·P − P̄·B·P̄).
   Read with P a symmetric projection and B a ±1 observable: measure A first (Lüders: the state becomes P·ψ or P̄·ψ),
   then B; the expectation of the product of the two outcomes is ⟨ψ|P B P|ψ⟩ − ⟨ψ|P̄ B P̄|ψ⟩, so it is ½⟨{A, B}⟩
   (`seq_expect`, through the quadratic form). With B := ½{B', C} the same identity gives the three-time case: the
   EARLIEST question is the outer one (`jordan_luders3`). The identity needs no P·P = P: it is algebra.
2. Leggett–Garg, one qubit precessing by π/3 per step (`lg_*`): the doubled observables 2σ(0), 2σ(π/3), 2σ(2π/3)
   over Q(√3) (QZ19Q3) give {A₁,A₂} = {A₂,A₃} = 4·1 and {A₁,A₃} = −4·1 (doubled entries: no fractions), so
       K₃ = C₁₂ + C₂₃ − C₁₃ = 3/2 in EVERY state,
   while every assignment of ±1 values gives at most 1 (`lg_classical`, by QZ20's sweep).
   Boundary, said: the classical side "one value per question per time" encodes BOTH macrorealism and non-invasive
   measurability; 3/2 refutes them together, not one of them.
-/

namespace QZLG
open ZNet ZRound QZ7 QZ8 QZ9

variable {α : Type} (F : OF α) (l : List Nat) (hn : NoDup l)

/-- 1 − P -/
def mng (P : Mat α) : Mat α := matSub F (matOne F) P
/-- the ±1 observable 2P − 1 -/
def obs (P : Mat α) : Mat α := matSub F (matAdd F P P) (matOne F)
/-- the Jordan product, doubled: A·B + B·A -/
def jor2 (A B : Mat α) : Mat α := matAdd F (matMul F l A B) (matMul F l B A)
/-- the Lüders sum of the ±1 question P measured before B: P·B·P − (1−P)·B·(1−P) -/
def luders (P B : Mat α) : Mat α :=
  matSub F (matMul F l (matMul F l P B) P) (matMul F l (matMul F l (mng F P) B) (mng F P))

section Ring
variable (R : VR.CSR.CR α)
theorem rg (b x y z : α) :
    R.r (R.add (R.add (R.add x x) (R.neg b)) (R.add (R.add y y) (R.neg b)))
      (R.add (R.add z (R.neg (R.add (R.add b (R.neg x)) (R.neg (R.add y (R.neg z))))))
             (R.add z (R.neg (R.add (R.add b (R.neg x)) (R.neg (R.add y (R.neg z))))))) := by cr_ring R
end Ring

include hn in
/-- (1 − P)·B = B − P·B, entry by entry -/
theorem mngB (P B : Mat α) {i j : Nat} (hi : List.Mem i l) (hj : List.Mem j l) :
    matMul F l (mng F P) B i j = F.add (B i j) (F.neg (matMul F l P B i j)) := by
  have h1 : matMul F l (mng F P) B i j = F.add (matMul F l (matOne F) B i j) (F.neg (matMul F l P B i j)) :=
    (matAlg F l hn).sub_mul (matOne F) P B i j hi hj
  have h2 : matMul F l (matOne F) B i j = B i j := (matAlg F l hn).one_mul B i j hi hj
  rw [h1, h2]

include hn in
/-- THE LÜDERS IDENTITY: A·B + B·A = 2·(P·B·P − (1−P)·B·(1−P)) for A = 2P − 1 -/
theorem jordan_luders (P B : Mat α) :
    meq l (jor2 F l (obs F P) B) (matAdd F (luders F l P B) (luders F l P B)) := fun i j hi hj => by
  -- (2P − 1)·B = (P·B + P·B) − B
  have hA : matMul F l (obs F P) B i j = F.add (F.add (matMul F l P B i j) (matMul F l P B i j)) (F.neg (B i j)) := by
    have h1 : matMul F l (obs F P) B i j =
        F.add (matMul F l (matAdd F P P) B i j) (F.neg (matMul F l (matOne F) B i j)) :=
      (matAlg F l hn).sub_mul (matAdd F P P) (matOne F) B i j hi hj
    have h2 : matMul F l (matAdd F P P) B i j = F.add (matMul F l P B i j) (matMul F l P B i j) :=
      (matAlg F l hn).add_mul P P B i j hi hj
    have h3 : matMul F l (matOne F) B i j = B i j := (matAlg F l hn).one_mul B i j hi hj
    rw [h1, h2, h3]
  -- B·(2P − 1) = (B·P + B·P) − B
  have hB : matMul F l B (obs F P) i j = F.add (F.add (matMul F l B P i j) (matMul F l B P i j)) (F.neg (B i j)) := by
    have h1 : matMul F l B (obs F P) i j =
        F.add (matMul F l B (matAdd F P P) i j) (F.neg (matMul F l B (matOne F) i j)) :=
      (matAlg F l hn).mul_sub B (matAdd F P P) (matOne F) i j hi hj
    have h2 : matMul F l B (matAdd F P P) i j = F.add (matMul F l B P i j) (matMul F l B P i j) :=
      (matAlg F l hn).mul_add B P P i j hi hj
    have h3 : matMul F l B (matOne F) i j = B i j := (matAlg F l hn).mul_one B i j hi hj
    rw [h1, h2, h3]
  -- ((1−P)·B)·(1−P) = (B − P·B) − (B·P − (P·B)·P)
  have hN : matMul F l (matMul F l (mng F P) B) (mng F P) i j =
      F.add (F.add (B i j) (F.neg (matMul F l P B i j)))
        (F.neg (F.add (matMul F l B P i j) (F.neg (matMul F l (matMul F l P B) P i j)))) := by
    have h1 : matMul F l (matMul F l (mng F P) B) (mng F P) i j =
        F.add (matMul F l (matMul F l (mng F P) B) (matOne F) i j) (F.neg (matMul F l (matMul F l (mng F P) B) P i j)) :=
      (matAlg F l hn).mul_sub (matMul F l (mng F P) B) (matOne F) P i j hi hj
    have h2 : matMul F l (matMul F l (mng F P) B) (matOne F) i j = matMul F l (mng F P) B i j :=
      (matAlg F l hn).mul_one (matMul F l (mng F P) B) i j hi hj
    have e : meq l (matMul F l (mng F P) B) (matSub F B (matMul F l P B)) := fun a c ha hc => mngB F l hn P B ha hc
    have h3 : matMul F l (matMul F l (mng F P) B) P i j = matMul F l (matSub F B (matMul F l P B)) P i j :=
      (matAlg F l hn).mul_congr e ((matAlg F l hn).refl P) i j hi hj
    have h4 : matMul F l (matSub F B (matMul F l P B)) P i j =
        F.add (matMul F l B P i j) (F.neg (matMul F l (matMul F l P B) P i j)) :=
      (matAlg F l hn).sub_mul B (matMul F l P B) P i j hi hj
    rw [h1, h2, h3, h4, mngB F l hn P B hi hj]
  show F.add (matMul F l (obs F P) B i j) (matMul F l B (obs F P) i j) =
    F.add (F.add (matMul F l (matMul F l P B) P i j) (F.neg (matMul F l (matMul F l (mng F P) B) (mng F P) i j)))
          (F.add (matMul F l (matMul F l P B) P i j) (F.neg (matMul F l (matMul F l (mng F P) B) (mng F P) i j)))
  rw [hA, hB, hN]
  exact rg (QZ15.ofCR F) _ _ _ _

include hn in
/-- THREE TIMES: with the later two read as their Jordan product, the earliest question is the outer one -/
theorem jordan_luders3 (P B C : Mat α) :
    meq l (jor2 F l (obs F P) (jor2 F l B C))
      (matAdd F (luders F l P (jor2 F l B C)) (luders F l P (jor2 F l B C))) :=
  jordan_luders F l hn P (jor2 F l B C)

include hn in
/-- THE SEQUENTIAL EXPECTATION in a state ψ: ⟨ψ|{A, B}|ψ⟩ = 2·⟨ψ|P B P − (1−P) B (1−P)|ψ⟩ -/
theorem seq_expect (P B : Mat α) (ψ : Nat → α) :
    qf F l (jor2 F l (obs F P) B) ψ = F.add (qf F l (luders F l P B) ψ) (qf F l (luders F l P B) ψ) :=
  (qf_congr F l ψ (jordan_luders F l hn P B)).trans (qf_add F l _ _ ψ)

end QZLG

/-! ### Leggett–Garg over Q(√3): one qubit, a step of π/3 -/

namespace QZLG.LG
open ZNet ZRound QZ7 QZ8 QZ19 QZ19Q3 QOF

/-- a + b·√3 with a, b whole numbers (signed) -/
def w (a : Int) (b : Int) : Ed three :=
  ⟨if a < 0 then qOF.neg (frac a.natAbs false 0) else frac a.natAbs false 0,
   if b < 0 then qOF.neg (frac b.natAbs false 0) else frac b.natAbs false 0⟩

def l2 : List Nat := [0, 1]

/-- a 2×2 matrix -/
def m2 (a b c d : Ed three) : Mat (Ed three) := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- the doubled observables 2σ(θ) = 2(cos θ·σz + sin θ·σx) at θ = 0, π/3, 2π/3 -/
def A1 : Mat (Ed three) := m2 (w 2 0) (w 0 0) (w 0 0) (w (-2) 0)
def A2 : Mat (Ed three) := m2 (w 1 0) (w 0 1) (w 0 1) (w (-1) 0)
def A3 : Mat (Ed three) := m2 (w (-1) 0) (w 0 1) (w 0 1) (w 1 0)

/-- c times the identity -/
def sc (c : Ed three) : Mat (Ed three) := m2 c (w 0 0) (w 0 0) c

theorem meq2 {M N : Mat (Ed three)} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0)
    (h11 : M 1 1 = N 1 1) : meq l2 M N := fun i j hi hj => by
  cases hi with
  | head => cases hj with
    | head => exact h00
    | tail _ h => cases h with
      | head => exact h01
      | tail _ h' => exact nomatch h'
  | tail _ hi' => cases hi' with
    | head => cases hj with
      | head => exact h10
      | tail _ h => cases h with
        | head => exact h11
        | tail _ h' => exact nomatch h'
    | tail _ h' => exact nomatch h'

/-- {A₁, A₂} = 4·1 (that is, 8·cos(π/3)) -/
theorem lg_12 : meq l2 (QZLG.jor2 r3 l2 A1 A2) (sc (w 4 0)) :=
  meq2 (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))
       (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))

/-- {A₂, A₃} = 4·1 -/
theorem lg_23 : meq l2 (QZLG.jor2 r3 l2 A2 A3) (sc (w 4 0)) :=
  meq2 (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))
       (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))

/-- {A₁, A₃} = −4·1 (8·cos(2π/3)) -/
theorem lg_13 : meq l2 (QZLG.jor2 r3 l2 A1 A3) (sc (w (-4) 0)) :=
  meq2 (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))
       (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))

/-- THE QUANTUM SIDE: {A₁,A₂} + {A₂,A₃} − {A₁,A₃} = 12·1, so with Cᵢⱼ = ⅛·⟨{Aᵢ,Aⱼ}⟩ (doubled observables, the
Jordan product doubled) K₃ = 12/8 = 3/2 in every state -/
theorem lg_K3 : meq l2 (matSub r3 (matAdd r3 (QZLG.jor2 r3 l2 A1 A2) (QZLG.jor2 r3 l2 A2 A3)) (QZLG.jor2 r3 l2 A1 A3))
    (sc (w 12 0)) :=
  meq2 (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))
       (ext2 (by decide +kernel) (by decide +kernel)) (ext2 (by decide +kernel) (by decide +kernel))

/-- THE CLASSICAL SIDE: q₁q₂ + q₂q₃ − q₁q₃ ≤ 1 for every assignment of ±1 values (QZ20's sweep, none left out) -/
def lgTerms : List (QZ18.Z2 × List Nat) := [((1, 0), [0, 1]), ((1, 0), [1, 2]), ((0, 1), [0, 2])]

theorem lg_classical : ∀ s : Nat → Bool, QZ20.zle (QZ20.fval s lgTerms) (1, 0) :=
  QZ20.classical_bound (vs := [0, 1, 2]) (by decide) (by decide)

end QZLG.LG

#print axioms QZLG.jordan_luders
#print axioms QZLG.jordan_luders3
#print axioms QZLG.seq_expect
#print axioms QZLG.LG.lg_12
#print axioms QZLG.LG.lg_23
#print axioms QZLG.LG.lg_13
#print axioms QZLG.LG.lg_K3
#print axioms QZLG.LG.lg_classical
