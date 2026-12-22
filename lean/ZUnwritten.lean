/-!
# ZUnwritten — how many answers were not written beforehand. Zero axioms.

The curator, 2026-12-22: "randomness is defined only by an infinite possibility; anything finite is an enumeration of all the variants
and, as a fact, determinism". Prediction frozen first: `dilemmas/chance.PREDICTION.md`.

1. RECORDS. One list of rules meets every finite beginning and misses some endless sequence (`finite_has_a_rule_endless_may_not`).
   But no record, endless ones included, excludes answers written beforehand (`envelopes_fit_every_record`).
2. GAMES. A game with `m + 1` questions of which an envelope (answers written beforehand) wins at most `m`. In a mixture of rounds
   the weight of the written ones is at most the total of the losses (`written_le_losses`), so the unwritten weight is at least
   `score - m * weight` (`share`); the bound is reached (`share_sharp`); no losses, no written round (`no_losses_no_envelope`).
3. WHICH GAMES. The ring of `m + 1` questions, for every `m` (`ring_le`, `ring_reached`; `m = 3` is CHSH), and the three-particle
   game of Greenberger, Horne, Zeilinger, four questions (`ghz_le`, `ghz_reached`).

WHAT IS ASSUMED, not proved: a round is one line of the mixture for all the questions at once. That is the freedom of the question
and the separation of the sides. "Not written beforehand" is not "without a cause".

NOT CLAIMED: new physics. The share is known (Elitzur, Popescu, Rohrlich 1992; Barrett, Kent, Pironio 2006).
-/

namespace ZUnwritten

/-! ## 1. Records -/

/-- A finite beginning, then zeros. -/
def rule : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, n + 1 => rule l n

def start (a : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => a 0 :: start (fun n => a (n + 1)) k

theorem rule_start : ∀ (k : Nat) (a : Nat → Bool) (i : Nat), i < k → rule (start a k) i = a i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, a, i + 1, h => rule_start k (fun n => a (n + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem not_self : ∀ b : Bool, b ≠ !b
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

/-- The next list of digits, and all of them in one row. -/
def next : List Bool → List Bool
  | [] => [false]
  | false :: l => true :: l
  | true :: l => false :: next l

def row : Nat → List Bool
  | 0 => []
  | n + 1 => next (row n)

theorem row_twice : ∀ n, row (n + n + 1) = false :: row n
  | 0 => rfl
  | n + 1 => by
      have e : n + 1 + (n + 1) + 1 = (n + n + 1) + 1 + 1 := congrArg (· + 1) (congrArg (· + 1) (Nat.succ_add n n))
      rw [e]
      show next (next (row (n + n + 1))) = false :: next (row n)
      rw [row_twice n]
      rfl

/-- Every finite beginning stands somewhere in the row. -/
theorem row_all : ∀ l, ∃ n, row n = l
  | [] => ⟨0, rfl⟩
  | false :: l => match row_all l with
    | ⟨n, h⟩ => ⟨n + n + 1, by rw [row_twice, h]⟩
  | true :: l => match row_all l with
    | ⟨n, h⟩ => ⟨n + n + 1 + 1, by show next (row (n + n + 1)) = true :: l; rw [row_twice, h]; rfl⟩

/-- **A finite record always has a rule; an endless one may have none.** `e` is any list of rules that has all the "finite beginning, then
zeros" on it: every finite beginning is met by some rule of the list, and some endless sequence by none, each rule failing at a known place. -/
theorem finite_has_a_rule_endless_may_not (e : Nat → Nat → Bool) (h : ∀ l, ∃ n, ∀ i, e n i = rule l i) :
    (∀ (a : Nat → Bool) (k : Nat), ∃ n, ∀ i, i < k → e n i = a i) ∧ ∃ a : Nat → Bool, ∀ n, e n n ≠ a n :=
  ⟨fun a k => match h (start a k) with
    | ⟨n, hn⟩ => ⟨n, fun i hi => (hn i).trans (rule_start k a i hi)⟩,
   fun n => !(e n n), fun n => not_self (e n n)⟩

/-- Such a list of rules exists: the row of all finite beginnings. -/
theorem finite_ruled_endless_not : ∃ e : Nat → Nat → Bool, (∀ (a : Nat → Bool) (k : Nat), ∃ n, ∀ i, i < k → e n i = a i) ∧
    ∃ a : Nat → Bool, ∀ n, e n n ≠ a n :=
  ⟨fun n => rule (row n), finite_has_a_rule_endless_may_not _ fun l => match row_all l with
    | ⟨n, h⟩ => ⟨n, fun i => congrArg (fun x => rule x i) h⟩⟩

def eqN : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => eqN m n

theorem eqN_self : ∀ n, eqN n n = true
  | 0 => rfl
  | n + 1 => eqN_self n

theorem eqN_eq : ∀ m n, eqN m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => congrArg (· + 1) (eqN_eq m n h)

/-- An envelope: the answer at every place, written beforehand. -/
abbrev Envelope := Nat → Bool

/-- **No record excludes envelopes.** Each round asks at two different places and gets two answers; envelopes written beforehand give
exactly this record, finite or endless. -/
theorem envelopes_fit_every_record (p q : Nat → Nat) (hpq : ∀ n, p n ≠ q n) (a b : Nat → Bool) :
    ∃ env : Nat → Envelope, ∀ n, env n (p n) = a n ∧ env n (q n) = b n :=
  ⟨fun n i => cond (eqN i (p n)) (a n) (b n), fun n =>
    ⟨by show cond (eqN (p n) (p n)) (a n) (b n) = a n
        rw [eqN_self]; rfl,
     by show cond (eqN (q n) (p n)) (a n) (b n) = b n
        cases h : eqN (q n) (p n) with
        | false => rfl
        | true => exact absurd (eqN_eq _ _ h).symm (hpq n)⟩⟩

/-! ## 2. The share -/

/-- A kind of round with its weight: how many of the `m + 1` questions it wins, and whether its answers were written beforehand. -/
structure Round where
  weight : Nat
  wins : Nat
  written : Bool

/-- An envelope wins at most `m`; any round at most all `m + 1`. -/
def Fair (m : Nat) (r : Round) : Prop := r.wins ≤ cond r.written m (m + 1)

def total : List Round → Nat
  | [] => 0
  | r :: l => r.weight + total l

def score : List Round → Nat
  | [] => 0
  | r :: l => r.weight * r.wins + score l

def unwritten : List Round → Nat
  | [] => 0
  | r :: l => cond r.written 0 r.weight + unwritten l

def writtenW : List Round → Nat
  | [] => 0
  | r :: l => cond r.written r.weight 0 + writtenW l

def AllFair (m : Nat) : List Round → Prop
  | [] => True
  | r :: l => Fair m r ∧ AllFair m l

theorem swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d]

theorem one_round (m : Nat) : ∀ r : Round, Fair m r → r.weight * r.wins ≤ m * r.weight + cond r.written 0 r.weight
  | ⟨w, k, true⟩, h => Nat.mul_comm m w ▸ Nat.mul_le_mul_left w h
  | ⟨w, k, false⟩, h => by
      show w * k ≤ m * w + w
      rw [Nat.mul_comm m w]
      exact Nat.mul_le_mul_left w h

/-- **The share.** The score is at most `m` for every round, plus one for each round that was not written beforehand. -/
theorem share (m : Nat) : ∀ l : List Round, AllFair m l → score l ≤ m * total l + unwritten l
  | [], _ => Nat.zero_le _
  | r :: l, h => by
      show r.weight * r.wins + score l ≤ m * (r.weight + total l) + (cond r.written 0 r.weight + unwritten l)
      rw [Nat.left_distrib, swap4]
      exact Nat.add_le_add (one_round m r h.1) (share m l h.2)

theorem cancel (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => cancel a b c (Nat.le_of_succ_le_succ h)

theorem split : ∀ l : List Round, writtenW l + unwritten l = total l
  | [] => rfl
  | ⟨w, k, true⟩ :: l => by
      show (w + writtenW l) + (0 + unwritten l) = w + total l
      rw [Nat.zero_add, Nat.add_assoc, split l]
  | ⟨w, k, false⟩ :: l => by
      show (0 + writtenW l) + (w + unwritten l) = w + total l
      rw [swap4, Nat.zero_add, split l]

/-- **Written ≤ losses.** Each round written beforehand loses at least one question. -/
theorem written_le_losses (m : Nat) (l : List Round) (h : AllFair m l) (losses : Nat) (hl : score l + losses = (m + 1) * total l) :
    writtenW l ≤ losses := by
  have a : writtenW l + (m * total l + unwritten l) = score l + losses := by
    rw [hl, Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (writtenW l), Nat.add_assoc, split l]
  have b : writtenW l + (m * total l + unwritten l) ≤ losses + (m * total l + unwritten l) := by
    rw [a, Nat.add_comm (score l)]
    exact Nat.add_le_add_left (share m l h) losses
  exact cancel _ _ _ b

/-- **No losses, no envelope.** -/
theorem no_losses_no_envelope (m : Nat) (l : List Round) (h : AllFair m l) (hl : score l = (m + 1) * total l) : writtenW l = 0 :=
  Nat.eq_zero_of_le_zero (written_le_losses m l h 0 hl)

/-- **Sharp.** For every split there is a mixture that reaches the bound. -/
theorem share_sharp (m w u : Nat) : ∃ l : List Round, AllFair m l ∧ writtenW l = w ∧ unwritten l = u ∧
    score l = m * total l + unwritten l :=
  ⟨[⟨w, m, true⟩, ⟨u, m + 1, false⟩], ⟨Nat.le_refl _, Nat.le_refl _, trivial⟩,
    rfl, by show 0 + (u + 0) = u; rw [Nat.zero_add]; rfl, by
      show w * m + (u * m + u) = m * (w + u) + (0 + u)
      rw [Nat.zero_add, Nat.left_distrib, Nat.mul_comm w m, Nat.mul_comm u m, Nat.add_assoc]⟩

/-- **Fewer losses, fewer envelopes.** If the losses are at most one in `k` rounds, so are the written rounds. -/
theorem share_vanishes (m k : Nat) (l : List Round) (h : AllFair m l) (losses : Nat) (hl : score l + losses = (m + 1) * total l)
    (hk : losses * k ≤ total l) : writtenW l * k ≤ total l :=
  Nat.le_trans (Nat.mul_le_mul_right k (written_le_losses m l h losses hl)) hk

/-! ## 3. The games -/

def one : Bool → Nat
  | true => 1
  | false => 0

def same : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

theorem same_trans : ∀ a b c : Bool, same a b = true → same b c = true → same a c = true
  | true, true, _, _, h => h
  | false, false, _, _, h => h
  | true, false, _, h, _ => Bool.noConfusion h
  | false, true, _, h, _ => Bool.noConfusion h

theorem same_self : ∀ a : Bool, same a a = true
  | true => rfl
  | false => rfl

/-- How many of the first `m` neighbours agree. -/
def agree (f : Envelope) : Nat → Nat
  | 0 => 0
  | m + 1 => one (same (f m) (f (m + 1))) + agree f m

theorem one_le : ∀ b : Bool, one b ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem agree_le (f : Envelope) : ∀ m, agree f m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
      show one (same (f m) (f (m + 1))) + agree f m ≤ m + 1
      rw [Nat.add_comm m 1]
      exact Nat.add_le_add (one_le _) (agree_le f m)

/-- Either some neighbours disagree, or the two ends agree. -/
theorem lose_or_same (f : Envelope) : ∀ m, agree f m + 1 ≤ m ∨ same (f 0) (f m) = true
  | 0 => .inr (same_self _)
  | m + 1 => by
      cases e : same (f m) (f (m + 1)) with
      | false =>
        refine .inl ?_
        show one (same (f m) (f (m + 1))) + agree f m + 1 ≤ m + 1
        rw [e]
        show 0 + agree f m + 1 ≤ m + 1
        rw [Nat.zero_add]
        exact Nat.succ_le_succ (agree_le f m)
      | true =>
        cases lose_or_same f m with
        | inl h =>
          refine .inl ?_
          show one (same (f m) (f (m + 1))) + agree f m + 1 ≤ m + 1
          rw [e]
          show 1 + agree f m + 1 ≤ m + 1
          rw [Nat.add_comm 1]
          exact Nat.succ_le_succ h
        | inr h => exact .inr (same_trans _ _ _ h e)

/-- The ring: `m` questions "do the neighbours agree?", and one "do the ends differ?". -/
def ringWins (m : Nat) (f : Envelope) : Nat := one (!(same (f 0) (f m))) + agree f m

/-- **An envelope loses at least one question of the ring**, however long the ring. -/
theorem ring_le (m : Nat) (f : Envelope) : ringWins m f ≤ m := by
  cases lose_or_same f m with
  | inl h =>
    exact Nat.le_trans (Nat.add_le_add_right (one_le _) _) (Nat.add_comm 1 (agree f m) ▸ h)
  | inr h =>
    show one (!(same (f 0) (f m))) + agree f m ≤ m
    rw [h]
    show 0 + agree f m ≤ m
    rw [Nat.zero_add]
    exact agree_le f m

/-- And no more than one: the envelope with one answer everywhere. -/
theorem ring_reached : ∀ m : Nat, ringWins m (fun _ => true) = m
  | 0 => rfl
  | m + 1 => by
      have h := ring_reached m
      show 0 + (1 + agree (fun _ => true) m) = m + 1
      rw [Nat.zero_add, Nat.add_comm]
      exact congrArg (· + 1) (by have h' : 0 + agree (fun _ => true) m = m := h; rwa [Nat.zero_add] at h')

/-- Three particles, two places each; asked 000: an even number of ones; asked 011, 101, 110: an odd number. -/
def odd3 : Bool → Bool → Bool → Bool
  | a, b, c => !(same (!(same a b)) c)

def ghzWins (a0 a1 b0 b1 c0 c1 : Bool) : Nat :=
  one (!(odd3 a0 b0 c0)) + one (odd3 a0 b1 c1) + one (odd3 a1 b0 c1) + one (odd3 a1 b1 c0)

theorem ghz_le : ∀ a0 a1 b0 b1 c0 c1 : Bool, ghzWins a0 a1 b0 b1 c0 c1 ≤ 3 := by decide

theorem ghz_reached : ghzWins true true true true true true = 3 := rfl

end ZUnwritten

#print axioms ZUnwritten.finite_has_a_rule_endless_may_not
#print axioms ZUnwritten.finite_ruled_endless_not
#print axioms ZUnwritten.envelopes_fit_every_record
#print axioms ZUnwritten.share
#print axioms ZUnwritten.written_le_losses
#print axioms ZUnwritten.no_losses_no_envelope
#print axioms ZUnwritten.share_sharp
#print axioms ZUnwritten.share_vanishes
#print axioms ZUnwritten.ring_le
#print axioms ZUnwritten.ring_reached
#print axioms ZUnwritten.ghz_le
#print axioms ZUnwritten.ghz_reached
