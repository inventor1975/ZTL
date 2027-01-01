-- SPDX-License-Identifier: Apache-2.0 OR MIT
import ZTL
/-!
# ZSettle - what an act can settle among sentences that speak of one another, and what none can. Zero axioms.

Written 2027-01-01, after an adversarial review of the passport office (`zpassport.py`). The office says PERMANENT of a sentence. What
does that mean? An ACT cleans a dirty input, or stipulates a sentence, by a value its own definition agrees with. So: give values to
SOME of the sentences; the rest may turn out either way. The values AGREE if each of those sentences is given by its definition the
very value it has, whatever the rest turns out to be. A sentence is settleable if it has a value in some such assignment; PERMANENT
means that it has none (`Never`). A dirty input is the sentence u := u: any value agrees.

PROVED HERE.
1. `liar_never` - the liar is never settled, whatever stands beside him and whatever the others say.
   `beside_the_liar` - what reads him may be: x := L ∨ u is settled by u. So a paradox above does not condemn what hangs from it
   (the office said so for some hours, and called `L | u` beyond redemption).
2. `agree_join` - two agreements that do not contradict each other are one agreement: settling here does not undo settling there.
3. `dropping_loses_nothing`, `largest` - how the office finds what can be settled for given values: drop a sentence whose definition does
   not give its value, and again, until nothing is dropped. No agreement inside is lost on the way, and what is left is one: the
   largest.
4. `odd_ring_has_none`, `even_ring_has_two` - THE PARITY LAW, for a ring of any length: sentences each saying of the next that it is true
   or that it is false. With an odd number of denials there is no classical assignment; with an even number there are two, one for either
   value of the first sentence. (`Facts.lean` had lengths 2 and 3.)

NOT CLAIMED. That the program is this definition: that is measured (`test_passport_worlds.py`, against an oracle written from it). Elementary;
the parity law is well known.
-/

namespace V
namespace Settle

/-- w is a way things may turn out: every sentence true or false, those with a value as they are -/
def Turns (p w : Nat → V) : Prop := ∀ n, w n ≠ Z ∧ (p n ≠ Z → w n = p n)

/-- the values agree with the definitions, whatever the rest turns out to be -/
def Agrees (D : Nat → Fm) (p : Nat → V) : Prop := ∀ n, p n ≠ Z → ∀ w, Turns p w → evalF w (D n) = p n

/-- some act settles the sentence n -/
def Settleable (D : Nat → Fm) (n : Nat) : Prop := ∃ p, Agrees D p ∧ p n ≠ Z

/-- no act ever does: the refusal is permanent -/
def Never (D : Nat → Fm) (n : Nat) : Prop := ¬ Settleable D n

/-- q has only values that p has too -/
def Inside (q p : Nat → V) : Prop := ∀ n, q n ≠ Z → p n = q n

/-- the open ones read as true: there is always a way things may turn out -/
def asTrue (p : Nat → V) : Nat → V := fun n =>
  match p n with
  | T => T
  | F => F
  | Z => T

theorem turns_asTrue (p : Nat → V) : Turns p (asTrue p) := by
  intro n
  show (match p n with | T => T | F => F | Z => T) ≠ Z ∧ (p n ≠ Z → (match p n with | T => T | F => F | Z => T) = p n)
  cases p n with
  | T => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
  | F => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
  | Z => exact ⟨(fun h => nomatch h), fun h => absurd rfl h⟩

theorem turns_inside {q p w : Nat → V} (i : Inside q p) (h : Turns p w) : Turns q w := fun n =>
  ⟨(h n).1, fun hq => ((h n).2 (fun e => hq ((i n hq).symm.trans e))).trans (i n hq)⟩

/-! ## 1. The liar, and what reads him -/

theorem not_own_denial (x : V) (hx : x ≠ Z) : znot x ≠ x :=
  match x, hx with
  | T, _ => fun h => nomatch h
  | F, _ => fun h => nomatch h
  | Z, h => absurd rfl h

/-- **the liar is never settled**, whatever the other definitions are -/
theorem liar_never (D : Nat → Fm) (l : Nat) (h : D l = .neg (.atom l)) : Never D l := by
  intro ⟨p, a, hp⟩
  have t := turns_asTrue p
  have e : evalF (asTrue p) (D l) = p l := a l hp _ t
  rw [h] at e
  have v : asTrue p l = p l := (t l).2 hp
  have e' : znot (asTrue p l) = p l := e
  rw [v] at e'
  exact not_own_denial (p l) hp e'

/-- u and x are true, the rest is open -/
def two (u x : Nat) : Nat → V := fun n => if n = u then T else if n = x then T else Z

theorem two_at {u x n : Nat} (h : two u x n ≠ Z) : n = u ∨ n = x := by
  by_cases a : n = u
  · exact .inl a
  · by_cases b : n = x
    · exact .inr b
    · exact absurd (by show (if n = u then T else if n = x then T else Z) = Z; rw [if_neg a, if_neg b]) h

theorem two_u (u x : Nat) : two u x u = T := if_pos rfl
theorem two_x (u x : Nat) : two u x x = T := by
  show (if x = u then T else if x = x then T else Z) = T
  by_cases a : x = u
  · rw [if_pos a]
  · rw [if_neg a, if_pos rfl]

theorem zor_T (y : V) : zor y T = T := match y with | T => rfl | F => rfl | Z => rfl

/-- **what reads the liar may be settled**: x := l ∨ u, u a dirty input. Let u be true. -/
theorem beside_the_liar (D : Nat → Fm) (l u x : Nat) (hu : D u = .atom u) (hx : D x = .disj (.atom l) (.atom u)) : Settleable D x := by
  refine ⟨two u x, ?_, fun h => ?_⟩
  · intro n hn w hw
    have wu : w u = T := ((hw u).2 (fun h => by rw [two_u] at h; exact nomatch h)).trans (two_u u x)
    rcases two_at hn with rfl | rfl
    · rw [hu, two_u]; exact wu
    · rw [hx, two_x]
      show zor (w l) (w u) = T
      rw [wu]; exact zor_T _
  · rw [two_x] at h; exact nomatch h

/-! ## 2. Settling here does not undo settling there -/

/-- both assignments together -/
def join (p q : Nat → V) : Nat → V := fun n =>
  match p n with
  | T => T
  | F => F
  | Z => q n

theorem inside_left (p q : Nat → V) : Inside p (join p q) := by
  intro n
  show p n ≠ Z → (match p n with | T => T | F => F | Z => q n) = p n
  cases p n with
  | T => exact fun _ => rfl
  | F => exact fun _ => rfl
  | Z => exact fun h => absurd rfl h

theorem inside_right {p q : Nat → V} (c : ∀ n, p n ≠ Z → q n ≠ Z → p n = q n) : Inside q (join p q) := by
  intro n hq
  have c' := c n
  show (match p n with | T => T | F => F | Z => q n) = q n
  cases e : p n with
  | T => rw [e] at c'; exact c' (fun h => nomatch h) hq
  | F => rw [e] at c'; exact c' (fun h => nomatch h) hq
  | Z => rfl

theorem join_from (p q : Nat → V) (n : Nat) (h : join p q n ≠ Z) : p n ≠ Z ∨ (p n = Z ∧ join p q n = q n) := by
  have h' : (match p n with | T => T | F => F | Z => q n) ≠ Z := h
  cases e : p n with
  | T => exact .inl (fun h => nomatch h)
  | F => exact .inl (fun h => nomatch h)
  | Z => exact .inr ⟨rfl, by show (match p n with | T => T | F => F | Z => q n) = q n; rw [e]⟩

/-- **two agreements that do not contradict each other are one agreement** -/
theorem agree_join {D : Nat → Fm} {p q : Nat → V} (hp : Agrees D p) (hq : Agrees D q) (c : ∀ n, p n ≠ Z → q n ≠ Z → p n = q n) :
    Agrees D (join p q) := by
  intro n hn w hw
  rcases join_from p q n hn with a | ⟨_, b⟩
  · exact (hp n a w (turns_inside (inside_left p q) hw)).trans (inside_left p q n a).symm
  · have a : q n ≠ Z := fun e => hn (b.trans e)
    exact (hq n a w (turns_inside (inside_right c) hw)).trans b.symm

/-! ## 3. Dropping what does not agree -/

/-- p' is p without some sentences whose definition does not give their value -/
def Dropped (D : Nat → Fm) (p p' : Nat → V) : Prop :=
  ∀ n, p' n = p n ∨ (p' n = Z ∧ ¬ ∀ w, Turns p w → evalF w (D n) = p n)

/-- **no agreement inside is lost by dropping** -/
theorem dropping_loses_nothing {D : Nat → Fm} {p p' q : Nat → V} (d : Dropped D p p') (a : Agrees D q) (i : Inside q p) : Inside q p' := by
  intro n hq
  rcases d n with e | ⟨_, bad⟩
  · exact e.trans (i n hq)
  · exact absurd (fun w hw => (a n hq w (turns_inside i hw)).trans (i n hq).symm) bad

/-- a run of droppings -/
inductive Run (D : Nat → Fm) : (Nat → V) → (Nat → V) → Prop
  | stop (p : Nat → V) : Run D p p
  | drop {p p' r : Nat → V} : Dropped D p p' → Run D p' r → Run D p r

theorem run_loses_nothing {D : Nat → Fm} {p r q : Nat → V} (h : Run D p r) (a : Agrees D q) : Inside q p → Inside q r := by
  induction h with
  | stop _ => exact id
  | drop d _ ih => exact fun i => ih (dropping_loses_nothing d a i)

/-- **what is left when nothing more is dropped is the largest agreement inside p** -/
theorem largest {D : Nat → Fm} {p r : Nat → V} (h : Run D p r) (done : Agrees D r) :
    Agrees D r ∧ ∀ q, Agrees D q → Inside q p → Inside q r := ⟨done, fun _ a i => run_loses_nothing h a i⟩

/-! ## 4. The parity law -/

/-- what a sentence says of the next one: true (as it is), or false (denied) -/
def says (b : Bool) (x : V) : V := cond b (znot x) x

/-- the number of denials is odd -/
def odd : List Bool → Bool
  | [] => false
  | b :: l => cond b (!odd l) (odd l)

/-- the value of the first sentence, if after the last comes x -/
def run : List Bool → V → V
  | [], x => x
  | b :: l, x => says b (run l x)

theorem says_clean (b : Bool) (x : V) (h : x ≠ Z) : says b x ≠ Z :=
  match b, x, h with
  | true, T, _ => fun e => nomatch e
  | true, F, _ => fun e => nomatch e
  | false, _, h => h
  | true, Z, h => absurd rfl h

theorem says_twice (x : V) (h : x ≠ Z) : znot (znot x) = x :=
  match x, h with
  | T, _ => rfl
  | F, _ => rfl
  | Z, h => absurd rfl h

theorem run_eq (x : V) (h : x ≠ Z) : ∀ l, run l x = says (odd l) x
  | [] => rfl
  | false :: l => run_eq x h l
  | true :: l => by
    show znot (run l x) = says (!odd l) x
    rw [run_eq x h l]
    cases odd l with
    | true => exact says_twice x h
    | false => rfl

/-- drop the first k -/
def after : Nat → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, _ :: l => after k l

/-- w fits the ring l: every sentence has the value it says, and after the last comes the first -/
def Fits (l : List Bool) (w : Nat → V) : Prop :=
  (∀ k b r, after k l = b :: r → w k = says b (w (k + 1))) ∧ w l.length = w 0 ∧ ∀ k, w k ≠ Z

theorem fits_run : ∀ (l : List Bool) (w : Nat → V), (∀ k b r, after k l = b :: r → w k = says b (w (k + 1))) → w 0 = run l (w l.length)
  | [], _, _ => rfl
  | b :: l, w, h => by
    have h0 : w 0 = says b (w 1) := h 0 b l rfl
    have ih : w 1 = run l (w (l.length + 1)) := fits_run l (fun k => w (k + 1)) fun k b' r e => h (k + 1) b' r e
    rw [h0, ih]; rfl

/-- **an odd number of denials: no classical assignment fits the ring** -/
theorem odd_ring_has_none (l : List Bool) (h : odd l = true) : ¬ ∃ w, Fits l w := by
  intro ⟨w, step, back, clean⟩
  have e : w 0 = run l (w l.length) := fits_run l w step
  rw [back, run_eq (w 0) (clean 0) l, h] at e
  exact not_own_denial (w 0) (clean 0) e.symm

theorem after_step : ∀ (k : Nat) (l : List Bool) (b : Bool) (r : List Bool), after k l = b :: r → after (k + 1) l = r
  | 0, _ :: _, _, _, e => by injection e
  | _ + 1, [], _, _, e => nomatch e
  | k + 1, _ :: l, b, r, e => after_step k l b r e

theorem after_all : ∀ l : List Bool, after l.length l = []
  | [] => rfl
  | _ :: l => after_all l

theorem run_clean (x : V) (h : x ≠ Z) (l : List Bool) : run l x ≠ Z := by
  rw [run_eq x h l]; exact says_clean _ x h

/-- **an even number: for either value of the first sentence there is an assignment that fits** -/
theorem even_ring_has_two (l : List Bool) (h : odd l = false) (x : V) (hx : x ≠ Z) : ∃ w, Fits l w ∧ w 0 = x := by
  have first : run l x = x := by rw [run_eq x hx l, h]; rfl
  refine ⟨fun k => run (after k l) x, ⟨fun k b r e => ?_, ?_, fun k => run_clean x hx _⟩, first⟩
  · show run (after k l) x = says b (run (after (k + 1) l) x)
    rw [after_step k l b r e, e]; rfl
  · show run (after l.length l) x = run l x
    rw [after_all, first]; rfl

/-- and it is the only one with that value: the ring has exactly two -/
theorem ring_from_first (l : List Bool) (w w' : Nat → V) (h : Fits l w) (h' : Fits l w') (e : w 0 = w' 0) :
    ∀ k, k ≤ l.length → w k = w' k := by
  have back : ∀ (m : List Bool) (v v' : Nat → V), (∀ k b r, after k m = b :: r → v k = says b (v (k + 1))) →
      (∀ k b r, after k m = b :: r → v' k = says b (v' (k + 1))) → v m.length = v' m.length → ∀ k, k ≤ m.length → v k = v' k := by
    intro m
    induction m with
    | nil => intro v v' _ _ q k hk; cases k with
      | zero => exact q
      | succ k => exact absurd hk (Nat.not_succ_le_zero k)
    | cons b m ih =>
      intro v v' s s' q k hk
      have tail := ih (fun j => v (j + 1)) (fun j => v' (j + 1)) (fun j b' r e => s (j + 1) b' r e) (fun j b' r e => s' (j + 1) b' r e) q
      cases k with
      | zero => rw [s 0 b m rfl, s' 0 b m rfl]; exact congrArg (says b) (tail 0 (Nat.zero_le _))
      | succ k => exact tail k (Nat.le_of_succ_le_succ hk)
  exact back l w w' h.1 h'.1 (h.2.1.trans (e.trans h'.2.1.symm))

/-- the liar is the ring of one denial, Jourdain's card the ring of two sentences and one denial -/
theorem liar_ring : ¬ ∃ w, Fits [true] w := odd_ring_has_none [true] rfl
theorem jourdain_ring : ¬ ∃ w, Fits [false, true] w := odd_ring_has_none [false, true] rfl

end Settle
end V

#print axioms V.Settle.liar_never
#print axioms V.Settle.beside_the_liar
#print axioms V.Settle.agree_join
#print axioms V.Settle.dropping_loses_nothing
#print axioms V.Settle.largest
#print axioms V.Settle.odd_ring_has_none
#print axioms V.Settle.even_ring_has_two
#print axioms V.Settle.ring_from_first
