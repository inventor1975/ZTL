/-!
# ZCards — Wason's four cards: no reading of the rule asks for an odd number of cards

Four cards show A, K, 4, 7; a letter on one side, a number on the other; the rule: "a vowel on one side, an even number
on the other". Let ANY two-valued connective `c v e` be the meaning of the rule (v: a vowel, e: even). A card has to be
turned exactly when its hidden side can change the value of `c`. The four cards are the four sides of a square whose
corners are the four worlds, and going round a square a two-valued function changes an even number of times.

1. `parity` — the number of cards to turn is 0, 2 or 4, whatever `c` is. So "A alone" (42 of 128 people in the classical
   data) and "A, 4 and 7" (9 of 128) are the answer to no truth-functional reading of the rule.
2. `textbook` — for "if": A and 7. `example`-reading, converse, "exactly when": `other_readings`.
3. `every_even_set` — every even-sized set is asked for by some connective; `negation_same`: and by its negation;
   `only_two`: and by no third one.
4. `closed_walk` — the general form: along any closed walk, of any length, a two-valued function changes an even number
   of times.

An elementary fact; not claimed as new. The stand: `dilemmas/wason.py`; the prediction, frozen first:
`dilemmas/wason.PREDICTION.md` (031bce7). Nothing here says why people answer as they do.
-/

namespace ZCards

/-- Do two values differ? -/
def differ : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

/-- Must the card be turned? A shows a vowel, K does not, 4 is even, 7 is not. -/
def turnA (c : Bool → Bool → Bool) : Bool := differ (c true true) (c true false)
def turnK (c : Bool → Bool → Bool) : Bool := differ (c false true) (c false false)
def turn4 (c : Bool → Bool → Bool) : Bool := differ (c true true) (c false true)
def turn7 (c : Bool → Bool → Bool) : Bool := differ (c true false) (c false false)

def one : Bool → Nat
  | true => 1
  | false => 0

/-- The number of cards to turn. -/
def count (c : Bool → Bool → Bool) : Nat := one (turnA c) + one (turnK c) + one (turn4 c) + one (turn7 c)

/-- The count, from the four values of the connective. -/
def count4 (a b d e : Bool) : Nat := one (differ a b) + one (differ d e) + one (differ a d) + one (differ b e)

theorem count4_even : ∀ a b d e : Bool, count4 a b d e = 0 ∨ count4 a b d e = 2 ∨ count4 a b d e = 4
  | true, true, true, true => Or.inl rfl
  | true, true, true, false => Or.inr (Or.inl rfl)
  | true, true, false, true => Or.inr (Or.inl rfl)
  | true, true, false, false => Or.inr (Or.inl rfl)
  | true, false, true, true => Or.inr (Or.inl rfl)
  | true, false, true, false => Or.inr (Or.inl rfl)
  | true, false, false, true => Or.inr (Or.inr rfl)
  | true, false, false, false => Or.inr (Or.inl rfl)
  | false, true, true, true => Or.inr (Or.inl rfl)
  | false, true, true, false => Or.inr (Or.inr rfl)
  | false, true, false, true => Or.inr (Or.inl rfl)
  | false, true, false, false => Or.inr (Or.inl rfl)
  | false, false, true, true => Or.inr (Or.inl rfl)
  | false, false, true, false => Or.inr (Or.inl rfl)
  | false, false, false, true => Or.inr (Or.inl rfl)
  | false, false, false, false => Or.inl rfl

/-- **Parity.** Whatever two-valued connective the rule is taken for, 0, 2 or 4 cards have to be turned. -/
theorem parity (c : Bool → Bool → Bool) : count c = 0 ∨ count c = 2 ∨ count c = 4 :=
  count4_even (c true true) (c true false) (c false true) (c false false)

/-! ## The readings -/

def ifThen (v e : Bool) : Bool := !v || e
def converse (v e : Bool) : Bool := !e || v
def exactly (v e : Bool) : Bool := !(differ v e)
def both (v e : Bool) : Bool := v && e

/-- "If": A and 7. -/
theorem textbook : turnA ifThen = true ∧ turnK ifThen = false ∧ turn4 ifThen = false ∧ turn7 ifThen = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The converse: K and 4. "Exactly when": all four. Looking for an example: A and 4, the commonest answer. -/
theorem other_readings :
    (turnA converse = false ∧ turnK converse = true ∧ turn4 converse = true ∧ turn7 converse = false) ∧
    (turnA exactly = true ∧ turnK exactly = true ∧ turn4 exactly = true ∧ turn7 exactly = true) ∧
    (turnA both = true ∧ turnK both = false ∧ turn4 both = true ∧ turn7 both = false) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## Every even set, by exactly two connectives -/

/-- The connective with value `s` at (T,T) that asks for A as `a`, for 4 as `f`, for K as `k`. -/
def build (s a k f : Bool) : Bool → Bool → Bool
  | true, true => s
  | true, false => differ s a
  | false, true => differ s f
  | false, false => differ (differ s f) k

theorem differ_back : ∀ x y : Bool, differ x (differ x y) = y
  | true, true => rfl | true, false => rfl | false, true => rfl | false, false => rfl

theorem last_side : ∀ s a k f : Bool, differ (differ s a) (differ (differ s f) k) = differ (differ a k) f
  | true, true, true, true => rfl | true, true, true, false => rfl
  | true, true, false, true => rfl | true, true, false, false => rfl
  | true, false, true, true => rfl | true, false, true, false => rfl
  | true, false, false, true => rfl | true, false, false, false => rfl
  | false, true, true, true => rfl | false, true, true, false => rfl
  | false, true, false, true => rfl | false, true, false, false => rfl
  | false, false, true, true => rfl | false, false, true, false => rfl
  | false, false, false, true => rfl | false, false, false, false => rfl

/-- **Every even set.** Any wish for A, K and 4 is met, and 7 is then the one that makes the number even. -/
theorem every_even_set (s a k f : Bool) :
    turnA (build s a k f) = a ∧ turnK (build s a k f) = k ∧ turn4 (build s a k f) = f ∧
      turn7 (build s a k f) = differ (differ a k) f :=
  ⟨differ_back s a, differ_back (differ s f) k, differ_back s f, last_side s a k f⟩

theorem differ_not : ∀ x y : Bool, differ (!x) (!y) = differ x y
  | true, true => rfl | true, false => rfl | false, true => rfl | false, false => rfl

/-- A rule and its negation ask for the same cards. -/
theorem negation_same (c : Bool → Bool → Bool) :
    turnA (fun v e => !(c v e)) = turnA c ∧ turnK (fun v e => !(c v e)) = turnK c ∧
      turn4 (fun v e => !(c v e)) = turn4 c ∧ turn7 (fun v e => !(c v e)) = turn7 c :=
  ⟨differ_not _ _, differ_not _ _, differ_not _ _, differ_not _ _⟩

/-- **Only two.** The value at (T,T) and the wishes for A, K, 4 fix the connective. -/
theorem only_two (c : Bool → Bool → Bool) :
    ∀ v e, c v e = build (c true true) (turnA c) (turnK c) (turn4 c) v e
  | true, true => rfl
  | true, false => (differ_back (c true true) (c true false)).symm
  | false, true => (differ_back (c true true) (c false true)).symm
  | false, false => by
      show c false false = differ (differ (c true true) (differ (c true true) (c false true)))
        (differ (c false true) (c false false))
      rw [differ_back, differ_back]

/-! ## The general form -/

/-- Along a walk from `x` through the rest: is the number of changes odd? -/
def oddChanges (f : Nat → Bool) (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => differ (differ (f x) (f y)) (oddChanges f y ys)

/-- Where the walk ends. -/
def lastOf (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => lastOf y ys

theorem differ_self : ∀ x : Bool, differ x x = false
  | true => rfl | false => rfl

theorem differ_chain : ∀ x y z : Bool, differ (differ x y) (differ y z) = differ x z
  | true, true, true => rfl | true, true, false => rfl | true, false, true => rfl | true, false, false => rfl
  | false, true, true => rfl | false, true, false => rfl | false, false, true => rfl | false, false, false => rfl

theorem walk (f : Nat → Bool) : ∀ (ys : List Nat) (x : Nat), oddChanges f x ys = differ (f x) (f (lastOf x ys))
  | [], x => (differ_self (f x)).symm
  | y :: ys, x => by
      show differ (differ (f x) (f y)) (oddChanges f y ys) = differ (f x) (f (lastOf y ys))
      rw [walk f ys y, differ_chain]

/-- **A closed walk.** A two-valued function changes an even number of times, whatever the walk. -/
theorem closed_walk (f : Nat → Bool) (x : Nat) (ys : List Nat) (h : lastOf x ys = x) : oddChanges f x ys = false := by
  rw [walk f ys x, h]; exact differ_self (f x)

end ZCards

#print axioms ZCards.parity
#print axioms ZCards.textbook
#print axioms ZCards.other_readings
#print axioms ZCards.every_even_set
#print axioms ZCards.negation_same
#print axioms ZCards.only_two
#print axioms ZCards.closed_walk
