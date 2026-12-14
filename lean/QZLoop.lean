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
    phase_is_root     the converse: if a loop of length k rests on v with ANY phase c (rot v = c·v), then
                      c^k·v = v — in an arithmetic with an associative product, a two-sided unit and
                      cancellation, c^k = 1. The period of the loop IS a period of the phase, both ways.
    p4_three_loop     instance on the phases {1, i, −1, −i}: a loop of length 3 can rest there only with phase 1
    classical_moves   (over ℤ) no classical configuration rests: rot moves |c₀⟩ for every length k ≥ 2
    liar_instance     k = 2, ω = −1 over ℤ: QZLiar's |−⟩
    carousel_instance k = 4, ω = i over the Gaussian integers: the carousel's four configurations rest on
                      Σ iʲ |c_j⟩ with the phase i (order 4: `QZCarousel.i_period4`)

    loop3_instance    k = 3, ω over the Eisenstein integers ℤ[ω] (ω² = −1 − ω); loop6_instance: k = 6, 1 + ω;
                      orb6_cycle: the odd negation cycle A := ¬B, B := ¬C, C := ¬A really has a 6-orbit

WHAT IT DOES NOT SAY: that a primitive k-th root exists in our arithmetic for EVERY k (done for k = 2, 3, 4, 6;
k = 5 needs ℤ[ζ₅]); that a quantum resting state makes the paradox TRUE (it is a state, not a truth
value; ZLiar's "never true" stands). `phase_is_root` takes associativity, unit and cancellation as PREMISES:
Lean's own Int lemmas carry `propext`, so the instance is the phase group {1, i, −1, −i}, checked by enumeration.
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

/-! ## The converse: every resting phase is a k-th root of unity (2026-12-14, the curator's "1.") -/

section
variable {α : Type}

def iterL (f : List α → List α) : Nat → List α → List α
  | 0, l     => l
  | n + 1, l => iterL f n (f l)

theorem app_nil : ∀ l : List α, l ++ [] = l
  | []     => rfl
  | a :: l => congrArg (a :: ·) (app_nil l)

theorem app_assoc : ∀ l1 l2 l3 : List α, (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _      => rfl
  | a :: l1, l2, l3 => congrArg (a :: ·) (app_assoc l1 l2 l3)

/-- rotating a prefix of length m all the way round moves it behind the rest -/
theorem rot_shift : ∀ (l1 l2 : List α), iterL rot l1.length (l1 ++ l2) = l2 ++ l1
  | [], l2      => (app_nil l2).symm
  | a :: l1, l2 => by
      show iterL rot l1.length ((l1 ++ l2) ++ [a]) = l2 ++ (a :: l1)
      rw [app_assoc, rot_shift l1 (l2 ++ [a]), app_assoc]; rfl

/-- k steps of a loop of length k are nothing -/
theorem rot_full (l : List α) : iterL rot l.length l = l := by
  have e := rot_shift l []
  rw [app_nil] at e; exact e

theorem map_app (h : α → α) : ∀ l1 l2 : List α, (l1 ++ l2).map h = l1.map h ++ l2.map h
  | [], _       => rfl
  | a :: l1, l2 => congrArg (h a :: ·) (map_app h l1 l2)

theorem map_rot (h : α → α) : ∀ l : List α, rot (l.map h) = (rot l).map h
  | []     => rfl
  | a :: l => (map_app h l [a]).symm

theorem map_congr' {h h' : α → α} (e : ∀ x, h x = h' x) : ∀ l : List α, l.map h = l.map h'
  | []     => rfl
  | a :: l => by show h a :: l.map h = h' a :: l.map h'; rw [e a, map_congr' e l]

theorem map_map' (h h' : α → α) : ∀ l : List α, (l.map h').map h = l.map (fun x => h (h' x))
  | []     => rfl
  | a :: l => congrArg (h (h' a) :: ·) (map_map' h h' l)

/-- two step maps that commute and agree on w agree on all their iterates from w -/
theorem iter_eq (f g : List α → List α) (comm : ∀ w, f (g w) = g (f w)) :
    ∀ n w, f w = g w → iterL f n w = iterL g n w
  | 0, _, _     => rfl
  | n + 1, w, hw => by
      show iterL f n (f w) = iterL g n (g w)
      rw [hw]
      exact iter_eq f g comm n (g w) (by rw [comm, hw])

variable (mul : α → α → α) (one : α)

def pwR (c : α) : Nat → α
  | 0     => one
  | n + 1 => mul (pwR c n) c

theorem iter_scale (hone : ∀ x, mul one x = x) (hassoc : ∀ a b x, mul a (mul b x) = mul (mul a b) x) (c : α) :
    ∀ n (l : List α), iterL (List.map (mul c)) n l = l.map (mul (pwR mul one c n))
  | 0, l     => by show l = l.map (mul one); rw [map_congr' hone l]; exact (map_id' l).symm
  | n + 1, l => by
      show iterL (List.map (mul c)) n (l.map (mul c)) = l.map (mul (mul (pwR mul one c n) c))
      rw [iter_scale hone hassoc c n, map_map']
      exact map_congr' (fun x => hassoc _ _ x) l
where
  map_id' : ∀ l : List α, l.map (fun x => x) = l
    | []     => rfl
    | a :: l => congrArg (a :: ·) (map_id' l)

/-- **every resting phase of a loop of length k satisfies c^k·v = v** -/
theorem phase_is_root (hone : ∀ x, mul one x = x) (hassoc : ∀ a b x, mul a (mul b x) = mul (mul a b) x)
    (c : α) (v : List α) (h : rot v = v.map (mul c)) : v.map (mul (pwR mul one c v.length)) = v := by
  have e := iter_eq rot (List.map (mul c)) (fun w => map_rot (mul c) w) v.length v h
  rw [rot_full, iter_scale mul one hone hassoc] at e
  exact e.symm

/-- with cancellation on a nonzero entry: c^k = 1 -/
theorem phase_is_root_cancel (hone : ∀ x, mul one x = x) (hassoc : ∀ a b x, mul a (mul b x) = mul (mul a b) x)
    (c x : α) (rest : List α) (hcancel : ∀ p, mul p x = x → p = one)
    (h : rot (x :: rest) = (x :: rest).map (mul c)) : pwR mul one c (rest.length + 1) = one := by
  have e := phase_is_root mul one hone hassoc c (x :: rest) h
  exact hcancel _ (congrArg (fun l => l.headD x) e)
end

/-- the four phases 1, i, −1, −i -/
inductive P4 where
  | one | i | m | mi
deriving DecidableEq

def p4mul : P4 → P4 → P4
  | .one, b => b
  | .i, .one => .i
  | .i, .i => .m
  | .i, .m => .mi
  | .i, .mi => .one
  | .m, .one => .m
  | .m, .i => .mi
  | .m, .m => .one
  | .m, .mi => .i
  | .mi, .one => .mi
  | .mi, .i => .one
  | .mi, .m => .i
  | .mi, .mi => .m

instance : (p : P4 → Prop) → [DecidablePred p] → Decidable (∀ x : P4, p x) := fun p _ =>
  decidable_of_iff (p .one ∧ p .i ∧ p .m ∧ p .mi)
    ⟨fun ⟨a, b, c, d⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _, h _⟩⟩

theorem p4_one : ∀ x, p4mul .one x = x := by decide
theorem p4_assoc : ∀ a b x, p4mul a (p4mul b x) = p4mul (p4mul a b) x := by decide
theorem p4_cancel : ∀ x p, p4mul p x = x → p = .one := by decide

theorem cube_root_one : ∀ c : P4, pwR p4mul P4.one c (2 + 1) = P4.one → c = P4.one := by decide

/-- **a loop of length 3 rests on these phases only with the phase 1** (i, −1, −i are not cube roots of 1) -/
theorem p4_three_loop (c x : P4) (rest : List P4) (hl : rest.length = 2)
    (h : rot (x :: rest) = (x :: rest).map (p4mul c)) : c = .one := by
  have e := phase_is_root_cancel p4mul P4.one p4_one p4_assoc c x rest (fun p hp => p4_cancel x p hp) h
  rw [hl] at e
  exact cube_root_one c e

/-! ## k = 3 and k = 6 over the Eisenstein integers a + bω, ω² = −1 − ω (2026-12-14, the curator's "2.")
The odd cycle of negations A := ¬B, B := ¬C, C := ¬A has no fixed point; its 8 configurations split into an
orbit of length 2 (000 ↔ 111) and an orbit of length 6; the double step turns the 6-orbit into two loops of
length 3. The Eisenstein integers carry a primitive cube root ω (ℤ and the Gaussian integers do not; not proved here). -/

abbrev E := Int × Int
/-- (a + bω)(c + dω) = (ac − bd) + (ad + bc − bd)ω -/
def emul (z w : E) : E := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eone : E := (1, 0)
def ew : E := (0, 1)
/-- 1 + ω = −ω², a primitive 6th root of 1 -/
def ez6 : E := (1, 1)

theorem w_primitive3 : pw emul eone ew 3 = eone ∧ pw emul eone ew 1 ≠ eone ∧ pw emul eone ew 2 ≠ eone := by decide
theorem z6_primitive6 : pw emul eone ez6 6 = eone ∧ pw emul eone ez6 1 ≠ eone ∧ pw emul eone ez6 2 ≠ eone ∧
    pw emul eone ez6 3 ≠ eone := by decide

/-- **a loop of length 3 rests on 1·|c₀⟩ + ω|c₁⟩ + ω²|c₂⟩ with the phase ω** -/
theorem loop3_instance :
    rot (geo emul eone ew 0 3) = (geo emul eone ew 0 3).map (emul ew) ∧
    geo emul eone ew 0 3 = [(1, 0), (0, 1), (-1, -1)] :=
  ⟨loop_rests emul eone ew 2 (by decide), by decide⟩

/-- a loop of length 6 rests with the phase 1 + ω -/
theorem loop6_instance :
    rot (geo emul eone ez6 0 6) = (geo emul eone ez6 0 6).map (emul ez6) :=
  loop_rests emul eone ez6 5 (by decide)

/-- the odd cycle of negations -/
def step3 (p : Bool × Bool × Bool) : Bool × Bool × Bool := (!p.2.1, !p.2.2, !p.1)

theorem odd_no_fixed : ∀ a b c : Bool, step3 (a, b, c) ≠ (a, b, c) := by decide

/-- its orbit of length 6: the step moves each configuration to the next, cyclically -/
def orb6 : List (Bool × Bool × Bool) :=
  [(false, false, true), (true, false, true), (true, false, false),
   (true, true, false), (false, true, false), (false, true, true)]
theorem orb6_cycle : orb6.map step3 = rot orb6 := by decide
/-- the double step: two loops of length 3 -/
theorem orb6_double : (orb6.map step3).map step3 = rot (rot orb6) := by decide
theorem orb6_no_shorter : rot orb6 ≠ orb6 ∧ rot (rot orb6) ≠ orb6 ∧ rot (rot (rot orb6)) ≠ orb6 := by decide

end QZLoop

#print axioms QZLoop.map_geo
#print axioms QZLoop.geo_snoc
#print axioms QZLoop.loop_rests
#print axioms QZLoop.loop_rests_one
#print axioms QZLoop.classical_moves
#print axioms QZLoop.liar_instance
#print axioms QZLoop.carousel_instance
#print axioms QZLoop.app_nil
#print axioms QZLoop.app_assoc
#print axioms QZLoop.rot_shift
#print axioms QZLoop.rot_full
#print axioms QZLoop.map_app
#print axioms QZLoop.map_rot
#print axioms QZLoop.map_congr'
#print axioms QZLoop.map_map'
#print axioms QZLoop.iter_eq
#print axioms QZLoop.iter_scale
#print axioms QZLoop.phase_is_root
#print axioms QZLoop.phase_is_root_cancel
#print axioms QZLoop.p4_one
#print axioms QZLoop.p4_assoc
#print axioms QZLoop.p4_cancel
#print axioms QZLoop.cube_root_one
#print axioms QZLoop.p4_three_loop
#print axioms QZLoop.w_primitive3
#print axioms QZLoop.z6_primitive6
#print axioms QZLoop.loop3_instance
#print axioms QZLoop.loop6_instance
#print axioms QZLoop.odd_no_fixed
#print axioms QZLoop.orb6_cycle
#print axioms QZLoop.orb6_double
#print axioms QZLoop.orb6_no_shorter
