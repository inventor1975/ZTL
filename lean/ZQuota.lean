/-!
# ZQuota — when the word of a majority can be trusted on several sentences at once

The doctrinal paradox and Condorcet's cycle are one shape: `k` sentences that cannot all hold, and every voter
rejects one of them. Each sentence keeps its majority; together they are nobody's opinion.

Proved here, for any number of voters and sentences, on the empty axiom list:

1. `quota_witness` — if the rejections of the `k` sentences add up to LESS than the number of voters, some ONE voter
   holds all `k`. The accepted set then has a named witness. `quota_uniform`: enough that each sentence is rejected by
   at most `r` voters and `k * r < n`, i.e. each is held by more than `(k-1)/k` of them.
2. `quota_sharp` — that is the exact line: `k` voters, each rejecting a different sentence. Every sentence is rejected
   once, and no voter holds them all. `at_most_fails`: with "at most" for "less than" the statement is false.
   `court`, `cycle`: the two paradoxes are this profile at `k = 3`.
3. `logical_bell` — if the sentences cannot all hold in one world, the voters who hold them, counted sentence by
   sentence, number at most `(k-1) n` (written `accepted + n ≤ k * n`). With "world" for "voter" this is the logical
   Bell inequality of Abramsky and Hardy: an electorate IS a joint table, so no electorate passes that bound; a Bell
   pair does (QZ `calib/voting_qz.py`: 2 + √2 against 3).
4. `coalition` — a rule on ballots that preserves "and", keeps the all-yes ballot and refuses the all-no one is
   "yes iff everyone in C says yes", for a non-empty coalition C. `issue_by_issue`: the same from three separate rules
   for `p`, `q` and "both" that never contradict one another; that the rules coincide is derived.

ASSUMED, in the types: a sentence is ONE sentence for every voter and wherever it is used (`hold v i` is one Boolean). In
ZTL's words the sentences are stable. Whether "contract" means the same where it is voted on and where the law is applied is
not a matter of counting; the judge keeps it apart (`dilemmas/voting.py`, V1++).

Not new mathematics: List and Pettit 2002, Dietrich and List 2007 (quota rules), Abramsky and Hardy 2012; item 4 is the
finite case of "a filter is principal". Prediction frozen first: `dilemmas/voting.PREDICTION.md` (2dc32e4).
Ballots are lists, so no equality of functions is used. The clauses of `meet` and `covers` do not overlap: with a
catch-all clause both carried `propext` (MEASURED 2026-12-22).
-/

namespace ZQuota

/-! ## Votes -/

/-- One vote against counts one. -/
def cost : Bool → Nat
  | true => 0
  | false => 1

/-- One vote for counts one. -/
def gain : Bool → Nat
  | true => 1
  | false => 0

variable {W : Type}

/-- How many of the voters reject sentence `i`. -/
def rejected (hold : W → Nat → Bool) (i : Nat) : List W → Nat
  | [] => 0
  | v :: vs => cost (hold v i) + rejected hold i vs

/-- How many of the voters hold sentence `i`. -/
def accepted (hold : W → Nat → Bool) (i : Nat) : List W → Nat
  | [] => 0
  | v :: vs => gain (hold v i) + accepted hold i vs

/-- The number of voters. -/
def size : List W → Nat
  | [] => 0
  | _ :: vs => size vs + 1

/-- Sum over the sentences `0 .. k-1`. -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sum f k + f k

theorem swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d]

theorem sum_add (f g : Nat → Nat) : ∀ k, sum (fun i => f i + g i) k = sum f k + sum g k
  | 0 => rfl
  | k + 1 => by
      show sum (fun i => f i + g i) k + (f k + g k) = (sum f k + f k) + (sum g k + g k)
      rw [sum_add f g k]; exact swap4 _ _ _ _

/-- Either the voter holds all `k` sentences, or that voter alone adds at least one rejection. -/
theorem holds_or_costs (h : Nat → Bool) :
    ∀ k, (∀ i, i < k → h i = true) ∨ 1 ≤ sum (fun i => cost (h i)) k
  | 0 => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1 => by
      cases holds_or_costs h k with
      | inr p => exact Or.inr (Nat.le_trans p (Nat.le_add_right _ _))
      | inl p =>
          cases hk : h k with
          | true =>
              refine Or.inl (fun i hi => ?_)
              cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
              | inl e => rw [e]; exact hk
              | inr l => exact p i l
          | false =>
              refine Or.inr ?_
              show 1 ≤ sum (fun i => cost (h i)) k + cost (h k)
              rw [hk]; exact Nat.le_add_left 1 _

/-! ## The witness -/

/-- **Fewer rejections than voters: one voter holds everything.** -/
theorem quota_witness (hold : W → Nat → Bool) (k : Nat) :
    ∀ vs : List W, sum (fun i => rejected hold i vs) k < size vs →
      ∃ v, v ∈ vs ∧ ∀ i, i < k → hold v i = true
  | [], h => absurd h (Nat.not_lt_zero _)
  | v :: vs, h => by
      cases holds_or_costs (hold v) k with
      | inl p => exact ⟨v, List.Mem.head vs, p⟩
      | inr p =>
          have e : sum (fun i => rejected hold i (v :: vs)) k
              = sum (fun i => cost (hold v i)) k + sum (fun i => rejected hold i vs) k :=
            sum_add (fun i => cost (hold v i)) (fun i => rejected hold i vs) k
          rw [e] at h
          have h1 : sum (fun i => rejected hold i vs) k + 1
              ≤ sum (fun i => cost (hold v i)) k + sum (fun i => rejected hold i vs) k := by
            rw [Nat.add_comm _ 1]; exact Nat.add_le_add_right p _
          have h2 := Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt h1 h)
          obtain ⟨w, hw, hall⟩ := quota_witness hold k vs h2
          exact ⟨w, List.Mem.tail v hw, hall⟩

theorem sum_le (f : Nat → Nat) (r : Nat) : ∀ k, (∀ i, i < k → f i ≤ r) → sum f k ≤ k * r
  | 0, _ => Nat.zero_le _
  | k + 1, h => by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (sum_le f r k (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- **The quota.** Each of `k` sentences rejected by at most `r` voters, `k * r < n`: one voter holds them all. -/
theorem quota_uniform (hold : W → Nat → Bool) (k r : Nat) (vs : List W)
    (hr : ∀ i, i < k → rejected hold i vs ≤ r) (hn : k * r < size vs) :
    ∃ v, v ∈ vs ∧ ∀ i, i < k → hold v i = true :=
  quota_witness hold k vs (Nat.lt_of_le_of_lt (sum_le _ r k hr) hn)

/-! ## The line is exact -/

/-- Equality of numbers, computed. -/
def same : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => same a b

theorem same_refl : ∀ a, same a a = true
  | 0 => rfl
  | a + 1 => same_refl a

theorem same_lt : ∀ {a b}, a < b → same a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => same_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

theorem same_gt : ∀ {a b}, b < a → same a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => same_gt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

/-- Voter `v` rejects sentence `v` and holds every other. -/
def doubts (v i : Nat) : Bool := !(same v i)

/-- The voters `k-1, .., 0`. -/
def upto : Nat → List Nat
  | 0 => []
  | k + 1 => k :: upto k

theorem size_upto : ∀ k, size (upto k) = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (size_upto k)

theorem mem_upto : ∀ {k v}, v ∈ upto k → v < k
  | 0, _, h => nomatch h
  | k + 1, _, h => by
      cases h with
      | head => exact Nat.lt_succ_self k
      | tail _ h' => exact Nat.lt_succ_of_lt (mem_upto h')

theorem rejected_above : ∀ k i, k ≤ i → rejected doubts i (upto k) = 0
  | 0, _, _ => rfl
  | k + 1, i, h => by
      show cost (!(same k i)) + rejected doubts i (upto k) = 0
      rw [same_lt h, rejected_above k i (Nat.le_of_succ_le h)]; rfl

theorem rejected_once : ∀ k i, i < k → rejected doubts i (upto k) = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
      show cost (!(same k i)) + rejected doubts i (upto k) = 1
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl e => rw [e, same_refl, rejected_above k k (Nat.le_refl k)]; rfl
      | inr l => rw [same_gt l, rejected_once k i l]; rfl

/-- **The exact line.** `k` voters; every one of the `k` sentences is rejected once; nobody holds them all. -/
theorem quota_sharp (k : Nat) :
    size (upto k) = k ∧ (∀ i, i < k → rejected doubts i (upto k) = 1) ∧
      ∀ v, v ∈ upto k → ∃ i, i < k ∧ doubts v i = false :=
  ⟨size_upto k, rejected_once k, fun v hv => ⟨v, mem_upto hv, congrArg (!·) (same_refl v)⟩⟩

/-- With "at most" in place of "less than" the witness theorem is FALSE (not only unprovable). -/
theorem at_most_fails :
    ¬ ∀ (hold : Nat → Nat → Bool) (k : Nat) (vs : List Nat),
        sum (fun i => rejected hold i vs) k ≤ size vs → ∃ v, v ∈ vs ∧ ∀ i, i < k → hold v i = true := by
  intro h
  obtain ⟨v, hv, hall⟩ := h doubts 3 (upto 3) (Nat.le_refl 3)
  obtain ⟨i, hi, hf⟩ := (quota_sharp 3).2.2 v hv
  exact Bool.noConfusion ((hall i hi).symm.trans hf)

/-! ## The two paradoxes are the exact line at three -/

/-- The court: sentences `p`, `q`, `not (p and q)`; judge 0 is (F,T), judge 1 is (T,F), judge 2 is (T,T). -/
def judgeHolds : Nat → Nat → Bool
  | v, i =>
    let p := !(same v 0)
    let q := !(same v 1)
    match i with
    | 0 => p
    | 1 => q
    | _ => !(p && q)

theorem court : ∀ v, v < 3 → ∀ i, i < 3 → judgeHolds v i = doubts v i
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl
  | _ + 3, h, _, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  | _, _, _ + 3, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))

/-- Places of the candidates a, b, c (0, 1, 2) on voter `v`'s list, 0 the best:
voter 0 has b > c > a, voter 1 has c > a > b, voter 2 has a > b > c. -/
def place : Nat → Nat → Nat
  | 0, 0 => 2 | 0, 1 => 0 | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 0
  | _, c => c

/-- Is `a` strictly less than `b`, computed. -/
def less : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => less a b

/-- Condorcet's three sentences: a over b, b over c, c over a. -/
def ranks : Nat → Nat → Bool
  | v, 0 => less (place v 0) (place v 1)
  | v, 1 => less (place v 1) (place v 2)
  | v, _ => less (place v 2) (place v 0)

theorem cycle : ∀ v, v < 3 → ∀ i, i < 3 → ranks v i = doubts v i
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl
  | _ + 3, h, _, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))
  | _, _, _ + 3, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))

/-! ## The same count is the logical Bell inequality -/

theorem gain_cost (b : Bool) : gain b + cost b = 1 := by cases b <;> rfl

theorem accepted_rejected (hold : W → Nat → Bool) (i : Nat) :
    ∀ vs : List W, accepted hold i vs + rejected hold i vs = size vs
  | [] => rfl
  | v :: vs => by
      show (gain (hold v i) + accepted hold i vs) + (cost (hold v i) + rejected hold i vs) = size vs + 1
      rw [swap4, gain_cost, accepted_rejected hold i vs, Nat.add_comm]

theorem sum_const (n : Nat) : ∀ k, sum (fun _ => n) k = k * n
  | 0 => (Nat.zero_mul n).symm
  | k + 1 => by
      show sum (fun _ => n) k + n = (k + 1) * n
      rw [sum_const n k, Nat.succ_mul]

theorem sum_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ k, sum f k = sum g k
  | 0 => rfl
  | k + 1 => by
      show sum f k + f k = sum g k + g k
      rw [sum_congr h k, h k]

/-- Sentences that cannot all hold: at least as many rejections as voters. -/
theorem rejections_ge (hold : W → Nat → Bool) (k : Nat) (imp : ∀ w, ∃ i, i < k ∧ hold w i = false) :
    ∀ vs : List W, size vs ≤ sum (fun i => rejected hold i vs) k := by
  intro vs
  cases Nat.lt_or_ge (sum (fun i => rejected hold i vs) k) (size vs) with
  | inr h => exact h
  | inl h =>
      obtain ⟨v, _, hall⟩ := quota_witness hold k vs h
      obtain ⟨i, hi, hf⟩ := imp v
      exact Bool.noConfusion ((hall i hi).symm.trans hf)

/-- **The logical Bell inequality for an electorate**: `k` sentences no world satisfies together. -/
theorem logical_bell (hold : W → Nat → Bool) (k : Nat) (imp : ∀ w, ∃ i, i < k ∧ hold w i = false) (vs : List W) :
    sum (fun i => accepted hold i vs) k + size vs ≤ k * size vs := by
  have e : sum (fun i => accepted hold i vs) k + sum (fun i => rejected hold i vs) k = k * size vs := by
    rw [← sum_add, sum_congr (fun i => accepted_rejected hold i vs) k, sum_const]
  rw [← e]
  exact Nat.add_le_add_left (rejections_ge hold k imp vs) _

/-! ## Issue by issue, always an answer: a coalition -/

/-- Two ballots joined by "and", voter by voter. -/
def meet : List Bool → List Bool → List Bool
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => (a && b) :: meet as bs

def allSay (x : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => x :: allSay x n

/-- Everyone marked in `C` says yes on ballot `b`. -/
def covers : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => true
  | _ :: _, [] => true
  | m :: ms, x :: xs => (!m || x) && covers ms xs

/-- The coalition has a member. -/
def hasMember : List Bool → Bool
  | [] => false
  | m :: ms => m || hasMember ms

theorem size_allSay (x : Bool) : ∀ n, size (allSay x n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (size_allSay x n)

theorem meet_allT : ∀ b : List Bool, meet (allSay true (size b)) b = b
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (meet_allT xs)

/-- Without the all-no condition: a rule that preserves "and" and keeps the all-yes ballot has a mask. -/
theorem mask : ∀ (n : Nat) (f : List Bool → Bool),
    (∀ b c, size b = n → size c = n → f (meet b c) = (f b && f c)) → f (allSay true n) = true →
      ∃ C, size C = n ∧ ∀ b, size b = n → f b = covers C b
  | 0, _, _, ht => ⟨[], rfl, fun b hb => by
      cases b with
      | nil => exact ht
      | cons _ _ => exact Nat.noConfusion hb⟩
  | n + 1, f, hm, ht => by
      obtain ⟨C, hC, hf⟩ := mask n (fun c => f (true :: c))
        (fun b c hb hc => hm (true :: b) (true :: c) (congrArg (· + 1) hb) (congrArg (· + 1) hc)) ht
      refine ⟨(!(f (false :: allSay true n))) :: C, congrArg (· + 1) hC, fun b hb => ?_⟩
      cases b with
      | nil => exact Nat.noConfusion hb
      | cons x xs =>
          have hx : size xs = n := Nat.succ.inj hb
          cases x with
          | true =>
              show f (true :: xs) = ((!(!(f (false :: allSay true n))) || true) && covers C xs)
              rw [← hf xs hx]
              cases f (false :: allSay true n) <;> rfl
          | false =>
              have split : f (false :: xs) = (f (false :: allSay true n) && f (true :: xs)) := by
                have h := hm (false :: allSay true n) (true :: xs) (congrArg (· + 1) (size_allSay true n)) hb
                have e : meet (false :: allSay true n) (true :: xs) = false :: xs := by
                  show false :: meet (allSay true n) xs = false :: xs
                  rw [← hx, meet_allT]
                rw [e] at h; exact h
              show f (false :: xs) = ((!(!(f (false :: allSay true n))) || false) && covers C xs)
              rw [split, ← hf xs hx]
              cases f (false :: allSay true n) <;> rfl

theorem covers_nobody : ∀ C b, hasMember C = false → covers C b = true
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | true :: _, _ :: _, h => Bool.noConfusion h
  | false :: ms, _ :: xs, h => covers_nobody ms xs h

/-- **A coalition.** The rule is "yes iff everyone in `C` says yes", and `C` has a member. -/
theorem coalition (n : Nat) (f : List Bool → Bool)
    (hm : ∀ b c, size b = n → size c = n → f (meet b c) = (f b && f c))
    (ht : f (allSay true n) = true) (hF : f (allSay false n) = false) :
    ∃ C, size C = n ∧ hasMember C = true ∧ ∀ b, size b = n → f b = covers C b := by
  obtain ⟨C, hC, hf⟩ := mask n f hm ht
  refine ⟨C, hC, ?_, hf⟩
  cases h : hasMember C with
  | true => rfl
  | false =>
      have h1 := hf (allSay false n) (size_allSay false n)
      rw [covers_nobody C _ h, hF] at h1
      exact Bool.noConfusion h1

theorem and_true_right (a : Bool) : (a && true) = a := by cases a <;> rfl

theorem meet_allT_right : ∀ b : List Bool, meet b (allSay true (size b)) = b
  | [] => rfl
  | x :: xs => by
      show (x && true) :: meet xs (allSay true (size xs)) = x :: xs
      rw [and_true_right, meet_allT_right xs]

/-- **Issue by issue.** Three rules, one for `p`, one for `q`, one for "both", each reading only its own ballot. If the
answer on "both" is always the "and" of the answers on `p` and on `q`, and a unanimous vote is respected, the three
rules are ONE rule, and it is a coalition. That they coincide is derived, not assumed. -/
theorem issue_by_issue (n : Nat) (fp fq fr : List Bool → Bool)
    (h : ∀ b c, size b = n → size c = n → fr (meet b c) = (fp b && fq c))
    (hp : fp (allSay true n) = true) (hq : fq (allSay true n) = true) (h0 : fp (allSay false n) = false) :
    ∃ C, size C = n ∧ hasMember C = true ∧
      ∀ b, size b = n → fp b = covers C b ∧ fq b = covers C b ∧ fr b = covers C b := by
  have ep : ∀ b, size b = n → fr b = fp b := by
    intro b hb
    have e := h b (allSay true n) hb (size_allSay true n)
    rw [hq, and_true_right, ← hb, meet_allT_right] at e; exact e
  have eq : ∀ b, size b = n → fr b = fq b := by
    intro b hb
    have e := h (allSay true n) b (size_allSay true n) hb
    rw [hp, ← hb, meet_allT] at e; exact e
  obtain ⟨C, hC, hm, hf⟩ := coalition n fr
    (fun b c hb hc => by rw [ep b hb, eq c hc]; exact h b c hb hc)
    ((ep _ (size_allSay true n)).trans hp) ((ep _ (size_allSay false n)).trans h0)
  exact ⟨C, hC, hm, fun b hb => ⟨(ep b hb).symm.trans (hf b hb), (eq b hb).symm.trans (hf b hb), hf b hb⟩⟩

end ZQuota

#print axioms ZQuota.quota_witness
#print axioms ZQuota.quota_uniform
#print axioms ZQuota.quota_sharp
#print axioms ZQuota.at_most_fails
#print axioms ZQuota.court
#print axioms ZQuota.cycle
#print axioms ZQuota.logical_bell
#print axioms ZQuota.coalition
#print axioms ZQuota.issue_by_issue
