import QZCarousel
/-! # QZLoop — a loop of any length rests on a superposition; its oscillation moves into a k-th root of unity.
Zero axioms. (2026-12-14)

The curator (2026-12-14): two logics for paradoxes (ZTL + quantum = QZ); asked for the general form of
`QZLiar` (period 2 → the sign) and `QZCarousel` (period 4 → the phase i).

A paradox's step PERMUTES its classical configurations; when they form one cycle c₀ → c₁ → … → c_{k−1} → c₀ the
step on amplitudes is the cyclic shift `rot` of a list of length k (the amplitude of c_j moves to c_{j−1}; either
direction gives the same theorem). Nothing is assumed about the numbers but a product `mul` and a unit `one`:

    loop_rests        for ANY ω with ω^k = 1 the superposition Σ ω^j |c_j⟩ rests: rot v = ω·v
                      — the state stands, the phase advances by ω each step
    loop_rests_one    ω = 1 (with 1·1 = 1): the even superposition rests outright
    classical_moves   (over ℤ) no classical configuration rests: rot moves |c₀⟩ for every length k ≥ 2
    liar_instance     k = 2, ω = −1 over ℤ: QZLiar's |−⟩
    carousel_instance k = 4, ω = i over the Gaussian integers: the carousel's four configurations rest on
                      Σ iʲ |c_j⟩ with the phase i (order 4: `QZCarousel.i_period4`)

WHAT IT DOES NOT SAY: that every eigen-phase of the loop is a k-th root of unity (true in linear algebra, not proved
here); that a primitive k-th root exists in our arithmetic for every k (−1 and i are; k = 3 needs √−3, a field
like those of QZ19 — not done); that a quantum resting state makes the paradox TRUE (it is a state, not a truth
value; ZLiar's "never true" stands).
-/

namespace QZLoop

section
variable {α : Type} (mul : α → α → α) (one : α)

def pw (ω : α) : Nat → α
  | 0     => one
  | n + 1 => mul ω (pw ω n)

/-- the amplitudes ω^s, ω^(s+1), …, n of them -/
def geo (ω : α) (s : Nat) : Nat → List α
  | 0     => []
  | n + 1 => pw mul one ω s :: geo ω (s + 1) n

/-- the cyclic shift -/
def rot : List α → List α
  | []     => []
  | a :: l => l ++ [a]

theorem map_geo (ω : α) : ∀ n s, (geo mul one ω s n).map (mul ω) = geo mul one ω (s + 1) n
  | 0, _     => rfl
  | n + 1, s => by
      show mul ω (pw mul one ω s) :: (geo mul one ω (s + 1) n).map (mul ω) = pw mul one ω (s + 1) :: geo mul one ω (s + 1 + 1) n
      rw [map_geo ω n (s + 1)]; rfl

theorem geo_snoc (ω : α) : ∀ n s, geo mul one ω s (n + 1) = geo mul one ω s n ++ [pw mul one ω (s + n)]
  | 0, _     => rfl
  | n + 1, s => by
      show pw mul one ω s :: geo mul one ω (s + 1) (n + 1) = pw mul one ω s :: (geo mul one ω (s + 1) n ++ [pw mul one ω (s + (n + 1))])
      rw [geo_snoc ω n (s + 1)]
      have e : s + 1 + n = s + (n + 1) := Nat.succ_add s n
      rw [e]

/-- **a loop of length k+1 rests on Σ ωʲ|cⱼ⟩ for every ω with ω^(k+1) = 1, with the phase ω** -/
theorem loop_rests (ω : α) (k : Nat) (h : pw mul one ω (k + 1) = one) :
    rot (geo mul one ω 0 (k + 1)) = (geo mul one ω 0 (k + 1)).map (mul ω) := by
  rw [map_geo]
  show geo mul one ω 1 k ++ [one] = geo mul one ω 1 (k + 1)
  rw [geo_snoc]
  have e : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [e, h]

/-- the even superposition rests outright (phase 1) -/
theorem loop_rests_one (h1 : mul one one = one) (k : Nat) :
    rot (geo mul one one 0 (k + 1)) = (geo mul one one 0 (k + 1)).map (mul one) := by
  apply loop_rests
  induction k with
  | zero => exact h1
  | succ k ih => show mul one (pw mul one one (k + 1)) = one; rw [ih, h1]
end

/-- a classical configuration as amplitudes: 1 on c₀, 0 elsewhere -/
def basis0 : Nat → List Int
  | 0     => []
  | n + 1 => 1 :: List.replicate n 0

/-- **no classical configuration rests**: for every loop of length ≥ 2 the shift moves |c₀⟩ -/
theorem classical_moves : ∀ k, rot (basis0 (k + 2)) ≠ basis0 (k + 2) := by
  intro k h
  have e : (List.replicate (k + 1) (0 : Int) ++ [1]).head? = (1 :: List.replicate (k + 1) (0 : Int)).head? :=
    congrArg List.head? h
  exact absurd e (by intro x; cases x)

/-- k = 2, ω = −1: the liar (QZLiar's |−⟩) -/
theorem liar_instance :
    rot (geo (· * ·) (1 : Int) (-1) 0 2) = (geo (· * ·) (1 : Int) (-1) 0 2).map ((-1) * ·) ∧
    geo (· * ·) (1 : Int) (-1) 0 2 = [1, -1] :=
  ⟨loop_rests (· * ·) (1 : Int) (-1) 1 (by decide), by decide⟩

/-- k = 4, ω = i over the Gaussian integers: the carousel -/
theorem carousel_instance :
    rot (geo QZCarousel.gmul QZCarousel.g1 QZCarousel.gi 0 4) =
      (geo QZCarousel.gmul QZCarousel.g1 QZCarousel.gi 0 4).map (QZCarousel.gmul QZCarousel.gi) ∧
    geo QZCarousel.gmul QZCarousel.g1 QZCarousel.gi 0 4 = [(1, 0), (0, 1), (-1, 0), (0, -1)] :=
  ⟨loop_rests QZCarousel.gmul QZCarousel.g1 QZCarousel.gi 3 (by decide), by decide⟩

end QZLoop

#print axioms QZLoop.map_geo
#print axioms QZLoop.geo_snoc
#print axioms QZLoop.loop_rests
#print axioms QZLoop.loop_rests_one
#print axioms QZLoop.classical_moves
#print axioms QZLoop.liar_instance
#print axioms QZLoop.carousel_instance
