/-! # QZLiar — the quantum liar: NOT has resting states, and one of them keeps the oscillation in its phase.
Zero axioms. (2026-12-14)

The curator (2026-12-14): «а может QZ даст ответ, ну или намёк» on what makes a paradox; then «да сделай».
`ZLawvere` proved: a paradox is self-reference closed by an operation with NO fixed point; ZTL's table negation has
none (¬Z = F), the judge's phase negation has one (n). Here the quantum NOT, the gate X = [[0,1],[1,0]] on a qubit,
written with integer amplitudes (normalisation by 1/√2 changes no statement below):

    x_e0, x_e1             on the two classical states |0⟩, |1⟩ X is the liar's step: it swaps them
    classical_restless     neither classical state rests under X, not even up to a factor (no classical fixed ray)
    x_twice                X twice is nothing: period 2, as the liar's
    x_plus                 the superposition |+⟩ = |0⟩ + |1⟩ RESTS: X|+⟩ = |+⟩
    x_minus                |−⟩ = |0⟩ − |1⟩ rests as a state but flips its sign: X|−⟩ = −|−⟩
    minus_phase_period     the sign comes back after two steps: the oscillation lives in the phase, period 2
    minus_state_fixed      the state itself (the matrix |−⟩⟨−|, where the sign cancels) is fixed by X·X
    mixed_fixed            the even mixture (the identity matrix, "half |0⟩, half |1⟩") is fixed too

WHAT IT SAYS: the classical liar cannot rest (Lawvere: NOT has no fixed point); the quantum NOT can — on a
superposition — and on |−⟩ the restlessness does not disappear but moves into the sign (the phase), with period 2.
Deutsch (1991, from memory) resolved time-loop paradoxes this way, by the mixture.
WHAT IT DOES NOT SAY: that the liar sentence IS a qubit, or that ZTL should take a phase value. A hint, as asked.
The facts here are elementary linear algebra; the module only makes them kernel-checked in the QZ line.
-/

namespace QZLiar

/-- a qubit's amplitudes on |0⟩ and |1⟩ (integers suffice for every statement here) -/
abbrev Vec := Int × Int

/-- the quantum NOT -/
def X (v : Vec) : Vec := (v.2, v.1)
def sc (c : Int) (v : Vec) : Vec := (c * v.1, c * v.2)

def e0 : Vec := (1, 0)
def e1 : Vec := (0, 1)
def plus : Vec := (1, 1)
def minus : Vec := (1, -1)

theorem x_e0 : X e0 = e1 := rfl
theorem x_e1 : X e1 = e0 := rfl

/-- no classical state rests under X, not even up to a factor -/
theorem classical_restless : (∀ c : Int, X e0 ≠ sc c e0) ∧ (∀ c : Int, X e1 ≠ sc c e1) := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩
  · have k : (1 : Int) = c * 0 := congrArg Prod.snd h
    rw [Int.mul_zero] at k; exact absurd k (by decide)
  · have k : (1 : Int) = c * 0 := congrArg Prod.fst h
    rw [Int.mul_zero] at k; exact absurd k (by decide)

theorem x_twice (v : Vec) : X (X v) = v := rfl

/-- **the superposition rests** -/
theorem x_plus : X plus = plus := rfl

/-- **|−⟩ rests as a state, with its sign flipped** -/
theorem x_minus : X minus = sc (-1) minus := by decide

/-- the sign returns after two steps: period 2 in the phase -/
theorem minus_phase_period : sc (-1) (sc (-1) minus) = minus ∧ sc (-1) minus ≠ minus := by decide

/-- the state as a matrix: ρ i j = v_i · v_j (index false = |0⟩, true = |1⟩) -/
def comp (v : Vec) : Bool → Int
  | false => v.1
  | true  => v.2
def rho (v : Vec) (i j : Bool) : Int := comp v i * comp v j

/-- X ρ X permutes both indices; for |−⟩ the sign cancels and the state is fixed -/
theorem minus_state_fixed : ∀ i j : Bool, rho minus (!i) (!j) = rho minus i j := by decide

theorem plus_state_fixed : ∀ i j : Bool, rho plus (!i) (!j) = rho plus i j := by decide

/-- the even mixture (identity matrix) is fixed -/
def mixed (i j : Bool) : Int := if i == j then 1 else 0
theorem mixed_fixed : ∀ i j : Bool, mixed (!i) (!j) = mixed i j := by decide

/-- but a classical state is not: X moves |0⟩⟨0| to |1⟩⟨1| -/
theorem classical_state_moves : rho e0 (!false) (!false) ≠ rho e0 false false := by decide

end QZLiar

#print axioms QZLiar.x_e0
#print axioms QZLiar.x_e1
#print axioms QZLiar.classical_restless
#print axioms QZLiar.x_twice
#print axioms QZLiar.x_plus
#print axioms QZLiar.x_minus
#print axioms QZLiar.minus_phase_period
#print axioms QZLiar.minus_state_fixed
#print axioms QZLiar.plus_state_fixed
#print axioms QZLiar.mixed_fixed
#print axioms QZLiar.classical_state_moves
