/-! # QZCarousel — the quantum truth-carousel: a quarter turn that rests only with the phase i. Zero axioms. (2026-12-14)

The curator (2026-12-14), after `QZLiar`: «Ну это лжецы, а карусель истины?» Jourdain's carousel A := B, B := ¬A
(period 4, `Facts.carousel_no_fp`, `zpassport`). Written on signs (true = +1, false = −1) its step is
(a, b) ↦ (b, −a): the matrix R = [[0,1],[−1,0]], a QUARTER TURN of the plane — where the liar's X was a swap.

    carousel_bits_period / carousel_bits_restless   on classical bits: period 4, no fixed point
    r_twice, r_four          R² = −1, R⁴ = 1: a quarter turn
    real_restless            no state with real (integer) amplitudes rests under R, not even up to a factor:
                             −a = c²a has no real solution — the carousel cannot rest classically
    r_vi, r_vmi              with complex amplitudes it can: v = (1, i) rests with the phase i, (1, −i) with −i
    i_period4                the phase i returns after exactly 4 steps: the carousel's period moves into the phase
    vi_state_fixed           the state itself (|v⟩⟨v|, where the phase cancels against its conjugate) is fixed

WHAT IT SAYS: the liar rests on a REAL superposition (|+⟩) and its leftover oscillation is a sign, period 2; the
carousel needs COMPLEX amplitudes to rest, and its leftover oscillation is the phase i, period 4. The period of the
paradox becomes the order of the phase. This is why "VR has complex numbers" matters here (QZ17).
WHAT IT DOES NOT SAY: that sentences are qubits, or that ZTL should take phases as values. A hint, as asked.
-/

namespace QZCarousel

/-! ## On classical bits -/

def stepB (p : Bool × Bool) : Bool × Bool := (p.2, !p.1)

theorem carousel_bits_period : ∀ a b : Bool, stepB (stepB (stepB (stepB (a, b)))) = (a, b) := by decide
theorem carousel_bits_restless : ∀ a b : Bool, stepB (a, b) ≠ (a, b) ∧ stepB (stepB (a, b)) ≠ (a, b) := by decide

/-! ## Gaussian integers: x + y·i as (x, y) -/

abbrev G := Int × Int
def gmul (z w : G) : G := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gneg (z : G) : G := (-z.1, -z.2)
def gconj (z : G) : G := (z.1, -z.2)
def g1 : G := (1, 0)
def g0 : G := (0, 0)
def gi : G := (0, 1)
def gmi : G := (0, -1)

/-- two complex amplitudes -/
abbrev CVec := G × G
/-- the carousel as a matrix: (a, b) ↦ (b, −a) -/
def R (v : CVec) : CVec := (v.2, gneg v.1)
def csc (c : G) (v : CVec) : CVec := (gmul c v.1, gmul c v.2)

theorem r_twice : R (R (g1, g0)) = (gneg g1, gneg g0) ∧ R (R (g0, g1)) = (gneg g0, gneg g1) := by decide
theorem r_four (v : CVec) : R (R (R (R v))) = (gneg (gneg v.1), gneg (gneg v.2)) := rfl

/-- with real amplitudes no state rests, not even up to a real factor -/
theorem real_restless : ∀ c : Int, R ((1, 0), (0, 0)) ≠ csc (c, 0) ((1, 0), (0, 0)) := by
  intro c h
  have k : gneg (1, 0) = gmul (c, 0) (0, 0) := congrArg Prod.snd h
  have k1 : (-1 : Int) = c * 0 - 0 * 0 := congrArg Prod.fst k
  rw [Int.mul_zero, Int.mul_zero] at k1
  exact absurd k1 (by decide)

def vi : CVec := (g1, gi)
def vmi : CVec := (g1, gmi)

/-- **(1, i) rests under the quarter turn, with the phase i** -/
theorem r_vi : R vi = csc gi vi := by decide
/-- **(1, −i) rests with the phase −i** -/
theorem r_vmi : R vmi = csc gmi vmi := by decide

def gpow : Nat → G → G
  | 0, _ => g1
  | k + 1, z => gmul z (gpow k z)

/-- the phase i comes back after exactly four steps -/
theorem i_period4 : gpow 4 gi = g1 ∧ gpow 1 gi ≠ g1 ∧ gpow 2 gi ≠ g1 ∧ gpow 3 gi ≠ g1 := by decide

/-- the state as a matrix ρ j k = v_j · conj v_k (index false = first, true = second) -/
def comp (v : CVec) : Bool → G
  | false => v.1
  | true  => v.2
def rho (v : CVec) (j k : Bool) : G := gmul (comp v j) (gconj (comp v k))

/-- **the state itself is fixed**: the phase cancels against its conjugate -/
theorem vi_state_fixed : ∀ j k : Bool, rho (R vi) j k = rho vi j k := by decide
theorem vmi_state_fixed : ∀ j k : Bool, rho (R vmi) j k = rho vmi j k := by decide

/-- a real (classical) state moves -/
theorem real_state_moves : rho (R (g1, g0)) false false ≠ rho (g1, g0) false false := by decide

end QZCarousel

#print axioms QZCarousel.carousel_bits_period
#print axioms QZCarousel.carousel_bits_restless
#print axioms QZCarousel.r_twice
#print axioms QZCarousel.r_four
#print axioms QZCarousel.real_restless
#print axioms QZCarousel.r_vi
#print axioms QZCarousel.r_vmi
#print axioms QZCarousel.i_period4
#print axioms QZCarousel.vi_state_fixed
#print axioms QZCarousel.vmi_state_fixed
#print axioms QZCarousel.real_state_moves
