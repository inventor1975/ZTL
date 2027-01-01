import ZRead
/-!
# ZWill - W, the will: a dirty name that is somebody's decision. Zero axioms.

The curator, 2027-01-01.  Z is a dirty parameter: a fact nobody has checked.  W is a name somebody DECIDES: it answers T or F, one only does not know when
which, and today's answer does not bind tomorrow's.  He placed it "not in the tables but in the judge": the verdict stays, the advice changes.

* `Says`, `says_iff`          what W can say of a formula, answering anew at every occurrence, is exactly what the dirty reading `rd` computes;
* `mark_moves_nothing`        to call a dirty name a will, or to change its owner, moves no value, no reading and no disposition: the mark cannot help a claim;
* `breaks_every_law`          where every name is a will and no constant is spoken, W can make any formula true and can make it false: no law binds it;
* `fact_binds_or`, `fact_binds_nand`   a fact binds it: an earned side settles "or", a refuted side settles "not both", whatever the other side answers;
* `speaks_as_ztl`             W can always answer exactly as ZTL does;
* `a_promise_settles`, `a_promise_refutes`   a claim that is classically true (false) is EARNED (REFUTED) as soon as the names that occur more than once are
                              answered the same throughout, WHATEVER the answer: this is the judge's `promise`;
* `promise_is_needed`         and not before: p -> p, one name, no promise, is not earned.

NOT CLAIMED: that W keeps its promises, what it ought to answer, or that people are like this.
-/
namespace V

/-! ## 1. What W can say -/

/-- φ may come out b, each occurrence of a dirty name answered on its own -/
inductive Says (v : Nat → V) : Fm → Bool → Prop
  | atom {n b} : (subs (v n)).contains b = true → Says v (.atom n) b
  | top : Says v .top true
  | bot : Says v .bot false
  | neg {φ b} : Says v φ b → Says v (.neg φ) (!b)
  | conj {φ ψ a b} : Says v φ a → Says v ψ b → Says v (.conj φ ψ) (a && b)
  | disj {φ ψ a b} : Says v φ a → Says v ψ b → Says v (.disj φ ψ) (a || b)
  | imp {φ ψ a b} : Says v φ a → Says v ψ b → Says v (.imp φ ψ) (!a || b)
  | xor {φ ψ a b} : Says v φ a → Says v ψ b → Says v (.xor φ ψ) (a != b)
  | xnor {φ ψ a b} : Says v φ a → Says v ψ b → Says v (.xnor φ ψ) (a == b)

theorem comb_table : ∀ (w1 w2 w3 w4 t f t' f' r : Bool),
    ok r ([true, false].any (fun a => [true, false].any (fun c => ok a (t, f) && ok c (t', f') &&
        (if a then (if c then w1 else w2) else (if c then w3 else w4)))),
      [true, false].any (fun a => [true, false].any (fun c => ok a (t, f) && ok c (t', f') &&
        !(if a then (if c then w1 else w2) else (if c then w3 else w4))))) = true →
    (t && t' && (w1 == r)) = true ∨ (t && f' && (w2 == r)) = true ∨ (f && t' && (w3 == r)) = true ∨ (f && f' && (w4 == r)) = true := by
  decide

theorem both3 : ∀ a b c d : Bool, (a && b && (c == d)) = true → a = true ∧ b = true ∧ c = d := by decide

/-- what a connective can show comes from what its two sides can show -/
theorem comb_back (g : Bool → Bool → Bool) (r : Bool) (p q : Bool × Bool) (h : ok r (comb g p q) = true) :
    ∃ a c, ok a p = true ∧ ok c q = true ∧ g a c = r := by
  obtain ⟨t, f⟩ := p; obtain ⟨t', f'⟩ := q
  have k := comb_table (g true true) (g true false) (g false true) (g false false) t f t' f' r h
  cases k with
  | inl k => have ⟨x, y, z⟩ := both3 _ _ _ _ k; exact ⟨true, true, x, y, z⟩
  | inr k => cases k with
    | inl k => have ⟨x, y, z⟩ := both3 _ _ _ _ k; exact ⟨true, false, x, y, z⟩
    | inr k => cases k with
      | inl k => have ⟨x, y, z⟩ := both3 _ _ _ _ k; exact ⟨false, true, x, y, z⟩
      | inr k => have ⟨x, y, z⟩ := both3 _ _ _ _ k; exact ⟨false, false, x, y, z⟩

theorem atom_back (x : V) (b : Bool) (h : ok b ((subs x).contains true, (subs x).contains false) = true) : (subs x).contains b = true := by
  revert h; cases x <;> cases b <;> decide

theorem not_back (r : Bool) (p : Bool × Bool) (h : ok r (p.2, p.1) = true) : ok (!r) p = true := by
  obtain ⟨t, f⟩ := p; revert h; cases r <;> cases t <;> cases f <;> decide

theorem not_not_bool : ∀ b : Bool, (!(!b)) = b := by decide

/-- **W's answers are the dirty reading**: the one-pass count of ZRead and "each occurrence answered on its own" are the same thing -/
theorem says_iff (v : Nat → V) (φ : Fm) (b : Bool) : Says v φ b ↔ ok b (rd v φ) = true := by
  constructor
  · intro h
    induction h with
    | atom h => exact ok_atom _ _ h
    | top => rfl
    | bot => rfl
    | neg _ ih => exact ok_neg _ _ ih
    | conj _ _ i j => exact ok_comb (fun a b => a && b) _ _ _ _ i j
    | disj _ _ i j => exact ok_comb (fun a b => a || b) _ _ _ _ i j
    | imp _ _ i j => exact ok_comb (fun a b => !a || b) _ _ _ _ i j
    | xor _ _ i j => exact ok_comb (fun a b => a != b) _ _ _ _ i j
    | xnor _ _ i j => exact ok_comb (fun a b => a == b) _ _ _ _ i j
  · induction φ generalizing b with
    | atom n => intro h; exact .atom (atom_back _ _ h)
    | top => intro h; cases b with
      | true => exact .top
      | false => exact Bool.noConfusion (h : false = true)
    | bot => intro h; cases b with
      | false => exact .bot
      | true => exact Bool.noConfusion (h : false = true)
    | neg φ ih => intro h; have k := Says.neg (ih (!b) (not_back b _ h)); rw [not_not_bool] at k; exact k
    | conj φ ψ i j => intro h; have ⟨a, c, x, y, z⟩ := comb_back _ b _ _ h; rw [← z]; exact .conj (i a x) (j c y)
    | disj φ ψ i j => intro h; have ⟨a, c, x, y, z⟩ := comb_back _ b _ _ h; rw [← z]; exact .disj (i a x) (j c y)
    | imp φ ψ i j => intro h; have ⟨a, c, x, y, z⟩ := comb_back _ b _ _ h; rw [← z]; exact .imp (i a x) (j c y)
    | xor φ ψ i j => intro h; have ⟨a, c, x, y, z⟩ := comb_back _ b _ _ h; rw [← z]; exact .xor (i a x) (j c y)
    | xnor φ ψ i j => intro h; have ⟨a, c, x, y, z⟩ := comb_back _ b _ _ h; rw [← z]; exact .xnor (i a x) (j c y)

/-! ## 2. The mark moves nothing -/

/-- how a name stands: a checked fact, a fact nobody has checked, or the decision of its owner -/
inductive Stand where
  | fact : Bool → Stand
  | dirty : Stand
  | will : Nat → Stand

def Stand.val : Stand → V
  | .fact true => T
  | .fact false => F
  | .dirty => Z
  | .will _ => Z

theorem evalF_same {v w : Nat → V} (h : ∀ n, v n = w n) : ∀ φ : Fm, evalF v φ = evalF w φ
  | .atom n => h n
  | .top => rfl
  | .bot => rfl
  | .neg φ => congrArg znot (evalF_same h φ)
  | .conj φ ψ => by show zand _ _ = zand _ _; rw [evalF_same h φ, evalF_same h ψ]
  | .disj φ ψ => by show zor _ _ = zor _ _; rw [evalF_same h φ, evalF_same h ψ]
  | .imp φ ψ => by show zimp _ _ = zimp _ _; rw [evalF_same h φ, evalF_same h ψ]
  | .xor φ ψ => by show zxor _ _ = zxor _ _; rw [evalF_same h φ, evalF_same h ψ]
  | .xnor φ ψ => by show zxnor _ _ = zxnor _ _; rw [evalF_same h φ, evalF_same h ψ]

theorem rd_same {v w : Nat → V} (h : ∀ n, v n = w n) : ∀ φ : Fm, rd v φ = rd w φ
  | .atom n => by show ((subs (v n)).contains true, (subs (v n)).contains false) = _; rw [h n]; rfl
  | .top => rfl
  | .bot => rfl
  | .neg φ => by show ((rd v φ).2, (rd v φ).1) = ((rd w φ).2, (rd w φ).1); rw [rd_same h φ]
  | .conj φ ψ => by show comb _ _ _ = comb _ _ _; rw [rd_same h φ, rd_same h ψ]
  | .disj φ ψ => by show comb _ _ _ = comb _ _ _; rw [rd_same h φ, rd_same h ψ]
  | .imp φ ψ => by show comb _ _ _ = comb _ _ _; rw [rd_same h φ, rd_same h ψ]
  | .xor φ ψ => by show comb _ _ _ = comb _ _ _; rw [rd_same h φ, rd_same h ψ]
  | .xnor φ ψ => by show comb _ _ _ = comb _ _ _; rw [rd_same h φ, rd_same h ψ]

/-- the same name called dirty instead of a will -/
def Stand.unname : Stand → Stand
  | .will _ => .dirty
  | .fact b => .fact b
  | .dirty => .dirty

theorem unname_val : ∀ s : Stand, s.unname.val = s.val
  | .fact true => rfl
  | .fact false => rfl
  | .dirty => rfl
  | .will _ => rfl

/-- **the mark moves nothing**: verdict, EARNED, REFUTED and the classical reading are those of the plain dirty names.  To call an unchecked
fact a will silences the request to check it, and does not get the claim through. -/
theorem mark_moves_nothing (m : Nat → Stand) (φ : Fm) :
    evalF (fun n => (m n).val) φ = evalF (fun n => (m n).unname.val) φ ∧
    (earnedR (fun n => (m n).val) φ ↔ earnedR (fun n => (m n).unname.val) φ) ∧
    (refutedR (fun n => (m n).val) φ ↔ refutedR (fun n => (m n).unname.val) φ) ∧
    (stableT (fun n => (m n).val) φ ↔ stableT (fun n => (m n).unname.val) φ) := by
  have h : ∀ n, (fun n => (m n).val) n = (fun n => (m n).unname.val) n := fun n => (unname_val (m n)).symm
  have r := rd_same h φ
  have s := congrArg Prod.snd r; have f := congrArg Prod.fst r
  exact ⟨evalF_same h φ, ⟨fun k => s.symm.trans k, fun k => s.trans k⟩, ⟨fun k => f.symm.trans k, fun k => f.trans k⟩,
    fun k c hc => k c fun n => (congrArg (fun x => (subs x).contains (c n)) (h n)).trans (hc n),
    fun k c hc => k c fun n => (congrArg (fun x => (subs x).contains (c n)) (h n)).symm.trans (hc n)⟩

/-! ## 3. What does not bind it, and what does -/

/-- no constant is spoken: every leaf is a name -/
def OnlyNames : Fm → Prop
  | .atom _ => True
  | .top => False
  | .bot => False
  | .neg φ => OnlyNames φ
  | .conj φ ψ => OnlyNames φ ∧ OnlyNames ψ
  | .disj φ ψ => OnlyNames φ ∧ OnlyNames ψ
  | .imp φ ψ => OnlyNames φ ∧ OnlyNames ψ
  | .xor φ ψ => OnlyNames φ ∧ OnlyNames ψ
  | .xnor φ ψ => OnlyNames φ ∧ OnlyNames ψ

theorem wide {v : Nat → V} (allZ : ∀ n, v n = Z) : ∀ φ : Fm, OnlyNames φ → rd v φ = (true, true)
  | .atom n, _ => by show ((subs (v n)).contains true, (subs (v n)).contains false) = _; rw [allZ n]; rfl
  | .top, h => h.elim
  | .bot, h => h.elim
  | .neg φ, h => by show ((rd v φ).2, (rd v φ).1) = _; rw [wide allZ φ h]
  | .conj φ ψ, h => by show comb _ _ _ = _; rw [wide allZ φ h.1, wide allZ ψ h.2]; rfl
  | .disj φ ψ, h => by show comb _ _ _ = _; rw [wide allZ φ h.1, wide allZ ψ h.2]; rfl
  | .imp φ ψ, h => by show comb _ _ _ = _; rw [wide allZ φ h.1, wide allZ ψ h.2]; rfl
  | .xor φ ψ, h => by show comb _ _ _ = _; rw [wide allZ φ h.1, wide allZ ψ h.2]; rfl
  | .xnor φ ψ, h => by show comb _ _ _ = _; rw [wide allZ φ h.1, wide allZ ψ h.2]; rfl

/-- **no law of logic binds a will that has nothing but its own words**: any formula without constants, a law or not, can come out true and can come out false -/
theorem breaks_every_law {v : Nat → V} (allZ : ∀ n, v n = Z) (φ : Fm) (h : OnlyNames φ) : Says v φ true ∧ Says v φ false :=
  ⟨(says_iff v φ true).2 (by rw [wide allZ φ h]; rfl), (says_iff v φ false).2 (by rw [wide allZ φ h]; rfl)⟩

theorem or_table : ∀ t t' f' : Bool, (comb (fun a b => a || b) (t, false) (t', f')).2 = false := by decide
theorem and_table : ∀ f t' f' : Bool, (comb (fun a b => a && b) (false, f) (t', f')).1 = false := by decide

/-- **a fact binds it, in "or"**: one side earned, and the other side may say what it likes -/
theorem fact_binds_or {v : Nat → V} {φ : Fm} (ψ : Fm) (h : earnedR v φ) : earnedR v (.disj φ ψ) := by
  unfold earnedR at h ⊢
  show (comb (fun a b => a || b) (rd v φ) (rd v ψ)).2 = false
  have e : rd v φ = ((rd v φ).1, false) := by rw [← h]
  rw [e]; exact or_table _ _ _

/-- **a fact binds it, in "not both"**: one side refuted, and the other side may say what it likes -/
theorem fact_binds_nand {v : Nat → V} {φ : Fm} (ψ : Fm) (h : refutedR v φ) : earnedR v (.neg (.conj φ ψ)) := by
  unfold refutedR at h; unfold earnedR
  show (comb (fun a b => a && b) (rd v φ) (rd v ψ)).1 = false
  have e : rd v φ = (false, (rd v φ).2) := by rw [← h]
  rw [e]; exact and_table _ _ _

/-- **W can speak as ZTL does**: whatever verdict ZTL gives, there are answers that give it -/
theorem speaks_as_ztl (v : Nat → V) (φ : Fm) : (evalF v φ = T → Says v φ true) ∧ (evalF v φ = F → Says v φ false) := by
  have c := covers_rd v φ
  constructor <;> intro h <;> refine (says_iff v φ _).2 ?_ <;> rw [h] at c <;> revert c <;> generalize rd v φ = p <;>
    obtain ⟨t, f⟩ := p <;> cases t <;> cases f <;> decide

/-! ## 4. The promise -/

/-- does the name occur in the formula -/
def inside (n : Nat) : Fm → Bool
  | .atom m => Nat.beq m n
  | .top => false
  | .bot => false
  | .neg φ => inside n φ
  | .conj φ ψ => inside n φ || inside n ψ
  | .disj φ ψ => inside n φ || inside n ψ
  | .imp φ ψ => inside n φ || inside n ψ
  | .xor φ ψ => inside n φ || inside n ψ
  | .xnor φ ψ => inside n φ || inside n ψ

/-- a name still dirty stands on one side only -/
def Apart (v : Nat → V) (φ ψ : Fm) : Prop := ∀ n, v n = Z → inside n φ = true → inside n ψ = false

/-- every name still dirty occurs at most once -/
def Once (v : Nat → V) : Fm → Prop
  | .atom _ => True
  | .top => True
  | .bot => True
  | .neg φ => Once v φ
  | .conj φ ψ => Once v φ ∧ Once v ψ ∧ Apart v φ ψ
  | .disj φ ψ => Once v φ ∧ Once v ψ ∧ Apart v φ ψ
  | .imp φ ψ => Once v φ ∧ Once v ψ ∧ Apart v φ ψ
  | .xor φ ψ => Once v φ ∧ Once v ψ ∧ Apart v φ ψ
  | .xnor φ ψ => Once v φ ∧ Once v ψ ∧ Apart v φ ψ

theorem orl : ∀ a b : Bool, a = true → (a || b) = true := by decide
theorem orr : ∀ a b : Bool, b = true → (a || b) = true := by decide
theorem beq_self_nat : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self_nat n

/-- the classical value looks only at the names inside -/
theorem clEval_inside {c d : Nat → Bool} : ∀ φ : Fm, (∀ n, inside n φ = true → c n = d n) → clEval c φ = clEval d φ
  | .atom n, h => h n (beq_self_nat n)
  | .top, _ => rfl
  | .bot, _ => rfl
  | .neg φ, h => congrArg not (clEval_inside φ h)
  | .conj φ ψ, h => by
    show (_ && _) = (_ && _); rw [clEval_inside φ fun n k => h n (orl _ _ k), clEval_inside ψ fun n k => h n (orr _ _ k)]
  | .disj φ ψ, h => by
    show (_ || _) = (_ || _); rw [clEval_inside φ fun n k => h n (orl _ _ k), clEval_inside ψ fun n k => h n (orr _ _ k)]
  | .imp φ ψ, h => by
    show (!_ || _) = (!_ || _); rw [clEval_inside φ fun n k => h n (orl _ _ k), clEval_inside ψ fun n k => h n (orr _ _ k)]
  | .xor φ ψ, h => by
    show (_ != _) = (_ != _); rw [clEval_inside φ fun n k => h n (orl _ _ k), clEval_inside ψ fun n k => h n (orr _ _ k)]
  | .xnor φ ψ, h => by
    show (_ == _) = (_ == _); rw [clEval_inside φ fun n k => h n (orl _ _ k), clEval_inside ψ fun n k => h n (orr _ _ k)]

/-- a name that is not dirty has one cleaning -/
theorem one_value : ∀ (x : V) (a b : Bool), x ≠ Z → (subs x).contains a = true → (subs x).contains b = true → a = b := by decide

/-- two cleanings, one for each side, are one cleaning for both -/
theorem join {v : Nat → V} {φ ψ : Fm} (ap : Apart v φ ψ) {c d : Nat → Bool} (hc : cleans v c) (hd : cleans v d) :
    ∃ e, cleans v e ∧ clEval e φ = clEval c φ ∧ clEval e ψ = clEval d ψ := by
  refine ⟨fun n => if inside n φ then c n else d n, fun n => ?_, clEval_inside φ fun n h => ?_, clEval_inside ψ fun n h => ?_⟩
  · show (subs (v n)).contains (if inside n φ then c n else d n) = true
    cases inside n φ with
    | true => exact hc n
    | false => exact hd n
  · show (if inside n φ then c n else d n) = c n
    rw [h]; rfl
  · show (if inside n φ then c n else d n) = d n
    cases k : inside n φ with
    | false => rfl
    | true =>
      refine one_value (v n) _ _ (fun z => ?_) (hc n) (hd n)
      have := ap n z k; rw [h] at this; exact Bool.noConfusion this

/-- where every dirty name occurs once, answering anew is no more than having one value -/
theorem once_exact {v : Nat → V} : ∀ {φ : Fm} {b : Bool}, Once v φ → Says v φ b → ∃ c, cleans v c ∧ clEval c φ = b := by
  have any : ∀ b : Bool, ∃ c, cleans v c ∧ ∀ n, (subs (v n)).contains b = true → c n = b := fun b =>
    ⟨fun n => match v n with | T => true | F => false | Z => b, fun n => by
      show (subs (v n)).contains (match v n with | T => true | F => false | Z => b) = true
      cases v n <;> cases b <;> rfl, fun n h => by
      revert h; show _ → (match v n with | T => true | F => false | Z => b) = b
      cases v n <;> cases b <;> decide⟩
  intro φ b o s
  induction s with
  | @atom n b h => have ⟨c, hc, k⟩ := any b; exact ⟨c, hc, k n h⟩
  | top => have ⟨c, hc, _⟩ := any true; exact ⟨c, hc, rfl⟩
  | bot => have ⟨c, hc, _⟩ := any true; exact ⟨c, hc, rfl⟩
  | neg _ ih => have ⟨c, hc, e⟩ := ih o; exact ⟨c, hc, congrArg not e⟩
  | conj _ _ i j =>
    have ⟨c, hc, x⟩ := i o.1; have ⟨d, hd, y⟩ := j o.2.1; have ⟨e, he, p, q⟩ := join o.2.2 hc hd
    exact ⟨e, he, by show (_ && _) = _; rw [p, q, x, y]⟩
  | disj _ _ i j =>
    have ⟨c, hc, x⟩ := i o.1; have ⟨d, hd, y⟩ := j o.2.1; have ⟨e, he, p, q⟩ := join o.2.2 hc hd
    exact ⟨e, he, by show (_ || _) = _; rw [p, q, x, y]⟩
  | imp _ _ i j =>
    have ⟨c, hc, x⟩ := i o.1; have ⟨d, hd, y⟩ := j o.2.1; have ⟨e, he, p, q⟩ := join o.2.2 hc hd
    exact ⟨e, he, by show (!_ || _) = _; rw [p, q, x, y]⟩
  | xor _ _ i j =>
    have ⟨c, hc, x⟩ := i o.1; have ⟨d, hd, y⟩ := j o.2.1; have ⟨e, he, p, q⟩ := join o.2.2 hc hd
    exact ⟨e, he, by show (_ != _) = _; rw [p, q, x, y]⟩
  | xnor _ _ i j =>
    have ⟨c, hc, x⟩ := i o.1; have ⟨d, hd, y⟩ := j o.2.1; have ⟨e, he, p, q⟩ := join o.2.2 hc hd
    exact ⟨e, he, by show (_ == _) = _; rw [p, q, x, y]⟩

/-- the names in S answer c, the same every time; the others stand as before -/
def hold (v : Nat → V) (S : Nat → Bool) (c : Nat → Bool) : Nat → V := fun n => if S n then (if c n then T else F) else v n

theorem hold_cleans {v : Nat → V} {S c : Nat → Bool} (may : ∀ n, S n = true → (subs (v n)).contains (c n) = true)
    {d : Nat → Bool} (h : cleans (hold v S c) d) : cleans v d := by
  intro n
  have k := h n; have m := may n
  revert k m; show (subs (if S n then (if c n then T else F) else v n)).contains (d n) = true → _
  cases S n with
  | false => exact fun k _ => k
  | true =>
    cases c n <;> cases d n
    · exact fun _ m => m rfl
    · exact fun k _ => Bool.noConfusion (k : false = true)
    · exact fun k _ => Bool.noConfusion (k : false = true)
    · exact fun _ m => m rfl

/-- **a promise settles it.**  The claim is classically true; the names of S answer the same every time, c, whatever c is; every other dirty name occurs at
most once.  Then the claim is EARNED, before anybody knows what was answered. -/
theorem a_promise_settles {v : Nat → V} {φ : Fm} (S c : Nat → Bool) (may : ∀ n, S n = true → (subs (v n)).contains (c n) = true)
    (once : Once (hold v S c) φ) (h : stableT v φ) : earnedR (hold v S c) φ := by
  unfold earnedR
  cases e : (rd (hold v S c) φ).2 with
  | false => rfl
  | true =>
    have ⟨d, hd, k⟩ := once_exact once ((says_iff _ φ false).2 e)
    rw [h d (hold_cleans may hd)] at k; exact Bool.noConfusion k

theorem a_promise_refutes {v : Nat → V} {φ : Fm} (S c : Nat → Bool) (may : ∀ n, S n = true → (subs (v n)).contains (c n) = true)
    (once : Once (hold v S c) φ) (h : stableF v φ) : refutedR (hold v S c) φ := by
  unfold refutedR
  cases e : (rd (hold v S c) φ).1 with
  | false => rfl
  | true =>
    have ⟨d, hd, k⟩ := once_exact once ((says_iff _ φ true).2 e)
    rw [h d (hold_cleans may hd)] at k; exact Bool.noConfusion k

/-- p -> p, one name, decided by somebody -/
def same : Fm := .imp (.atom 0) (.atom 0)

/-- **and not before the promise**: classically true, not earned; with the promise earned, whatever the answer -/
theorem promise_is_needed : stableT (fun _ => Z) same ∧ ¬ earnedR (fun _ => Z) same ∧
    ∀ b : Bool, earnedR (hold (fun _ => Z) (fun _ => true) (fun _ => b)) same := by
  refine ⟨fun c _ => ?_, fun h => Bool.noConfusion ((show (rd (fun _ => Z) same).2 = true from rfl).symm.trans h), fun b => by unfold earnedR; cases b <;> decide⟩
  show (!(c 0) || c 0) = true
  cases c 0 <;> rfl

/-- the crocodile who promised to give the child back exactly if the mother says rightly what he will do; she says: you will not.  gives <-> not gives -/
def crocodile : Fm := .xnor (.atom 0) (.neg (.atom 0))

/-- **whatever the crocodile does, his word is broken**; the deed itself is free -/
theorem crocodile_breaks_his_word (b : Bool) : refutedR (hold (fun _ => Z) (fun _ => true) (fun _ => b)) crocodile := by
  unfold refutedR; cases b <;> decide

end V

#print axioms V.says_iff
#print axioms V.mark_moves_nothing
#print axioms V.breaks_every_law
#print axioms V.fact_binds_or
#print axioms V.fact_binds_nand
#print axioms V.speaks_as_ztl
#print axioms V.a_promise_settles
#print axioms V.a_promise_refutes
#print axioms V.promise_is_needed
#print axioms V.crocodile_breaks_his_word
