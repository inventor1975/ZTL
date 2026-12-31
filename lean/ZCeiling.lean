import ZRead
/-! # ZCeiling — EARNED is the ceiling of every verdict that gives no credit. Zero axioms. (2026-12-13)

The curator's question (2026-12-13): is the judge's EARNED something we added, or does it follow from the
principle? This module answers the part of it that can be proved.

A VERDICT here is any function `J : (Nat → V) → Fm → Bool` — "does J say true of φ under the marks v".
Nothing is assumed about how it computes: not compositional, not a table, not monotone. Two conditions:

  * `NoCreditT J` — J never says true when some cleaning of the dirty atoms makes φ false
    (no credit on a VALUE: whatever the owner of a Z later reports, the true stands);
  * `Blind J` — J sees an atom only through its mark, never through its name: merging two names
    that carry the same mark does not change what J says (no credit on IDENTITY: J may not count on
    two occurrences of one dirty atom agreeing — the owner of a Z may change it between two reads).

    earned_ceiling       a blind verdict with no credit says true only of what is EARNED
    refuted_ceiling      the same, dually, for false and REFUTED
    earned_attains       EARNED itself is blind and gives no credit — so the ceiling is reached
    stable_takes_credit  CLASSICALLY TRUE (true in every cleaning) is not blind: it says true of p ∨ ¬p and
                         not of p ∨ ¬q with p, q both dirty — the credit it takes is the credit on identity

Proof idea: give every occurrence of an atom its own fresh name with the same mark (`ap`, `back`).
A blind verdict cannot tell the difference; on the renamed formula a cleaning is the same thing as a
reading of the occurrences; so a verdict with no credit there is true on every reading — EARNED.

WHAT THIS DOES NOT SAY. `Blind` is a premise, not a theorem: it is the reading of "the owner may change
Z between two reads" (ZRead's header) as a condition on verdicts. Someone who allows a verdict to count
on two occurrences agreeing gets CLASSICALLY TRUE instead, and this module does not refute that choice — it
names it. Nor does this module derive CLASSICALLY TRUE / FALSE, OPEN or ON CREDIT; only the top (and the bottom) of
the scale. Related known facts (not checked as theorems here): Kleene's observation that the strong
Kleene scheme is the strongest regular three-valued scheme (Fitting, "Kleene's three-valued logics and
their children"), and EARNED's agreement in result with strong-Kleene forcing.
-/

namespace ZCeiling
open V

/-! ## Renaming atoms -/

theorem cg2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') : f a b = f a' b' := by
  rw [h1, h2]

def rn (σ : Nat → Nat) : Fm → Fm
  | .atom n    => .atom (σ n)
  | .top       => .top
  | .bot       => .bot
  | .neg φ     => .neg (rn σ φ)
  | .conj φ ψ  => .conj (rn σ φ) (rn σ ψ)
  | .disj φ ψ  => .disj (rn σ φ) (rn σ ψ)
  | .imp φ ψ   => .imp (rn σ φ) (rn σ ψ)
  | .xor φ ψ   => .xor (rn σ φ) (rn σ ψ)
  | .xnor φ ψ  => .xnor (rn σ φ) (rn σ ψ)

/-- the readings see a name only through its mark -/
theorem rd_rn (v : Nat → V) (σ : Nat → Nat) : ∀ φ, rd v (rn σ φ) = rd (fun n => v (σ n)) φ
  | .atom _    => rfl
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => by show ((rd v (rn σ φ)).2, (rd v (rn σ φ)).1) = _; rw [rd_rn v σ φ]; rfl
  | .conj φ ψ  => by show comb _ (rd v (rn σ φ)) (rd v (rn σ ψ)) = _; rw [rd_rn v σ φ, rd_rn v σ ψ]; rfl
  | .disj φ ψ  => by show comb _ (rd v (rn σ φ)) (rd v (rn σ ψ)) = _; rw [rd_rn v σ φ, rd_rn v σ ψ]; rfl
  | .imp φ ψ   => by show comb _ (rd v (rn σ φ)) (rd v (rn σ ψ)) = _; rw [rd_rn v σ φ, rd_rn v σ ψ]; rfl
  | .xor φ ψ   => by show comb _ (rd v (rn σ φ)) (rd v (rn σ ψ)) = _; rw [rd_rn v σ φ, rd_rn v σ ψ]; rfl
  | .xnor φ ψ  => by show comb _ (rd v (rn σ φ)) (rd v (rn σ ψ)) = _; rw [rd_rn v σ φ, rd_rn v σ ψ]; rfl

theorem clEval_rn (c : Nat → Bool) (σ : Nat → Nat) : ∀ φ, clEval c (rn σ φ) = clEval (fun n => c (σ n)) φ
  | .atom _    => rfl
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => by show (!(clEval c (rn σ φ))) = _; rw [clEval_rn c σ φ]; rfl
  | .conj φ ψ  => by show (clEval c (rn σ φ) && clEval c (rn σ ψ)) = _; rw [clEval_rn c σ φ, clEval_rn c σ ψ]; rfl
  | .disj φ ψ  => by show (clEval c (rn σ φ) || clEval c (rn σ ψ)) = _; rw [clEval_rn c σ φ, clEval_rn c σ ψ]; rfl
  | .imp φ ψ   => by show (!(clEval c (rn σ φ)) || clEval c (rn σ ψ)) = _; rw [clEval_rn c σ φ, clEval_rn c σ ψ]; rfl
  | .xor φ ψ   => by show (clEval c (rn σ φ) != clEval c (rn σ ψ)) = _; rw [clEval_rn c σ φ, clEval_rn c σ ψ]; rfl
  | .xnor φ ψ  => by show (clEval c (rn σ φ) == clEval c (rn σ ψ)) = _; rw [clEval_rn c σ φ, clEval_rn c σ ψ]; rfl

theorem clEval_congr {c d : Nat → Bool} (h : ∀ n, c n = d n) : ∀ φ, clEval c φ = clEval d φ
  | .atom n    => h n
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => by show (!(clEval c φ)) = !(clEval d φ); rw [clEval_congr h φ]
  | .conj φ ψ  => by show (clEval c φ && clEval c ψ) = (clEval d φ && clEval d ψ); rw [clEval_congr h φ, clEval_congr h ψ]
  | .disj φ ψ  => by show (clEval c φ || clEval c ψ) = (clEval d φ || clEval d ψ); rw [clEval_congr h φ, clEval_congr h ψ]
  | .imp φ ψ   => by show (!(clEval c φ) || clEval c ψ) = (!(clEval d φ) || clEval d ψ); rw [clEval_congr h φ, clEval_congr h ψ]
  | .xor φ ψ   => by show (clEval c φ != clEval c ψ) = (clEval d φ != clEval d ψ); rw [clEval_congr h φ, clEval_congr h ψ]
  | .xnor φ ψ  => by show (clEval c φ == clEval c ψ) = (clEval d φ == clEval d ψ); rw [clEval_congr h φ, clEval_congr h ψ]

theorem rn_congr {σ τ : Nat → Nat} (h : ∀ n, σ n = τ n) : ∀ φ, rn σ φ = rn τ φ
  | .atom n    => congrArg Fm.atom (h n)
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => congrArg Fm.neg (rn_congr h φ)
  | .conj φ ψ  => cg2 Fm.conj (rn_congr h φ) (rn_congr h ψ)
  | .disj φ ψ  => cg2 Fm.disj (rn_congr h φ) (rn_congr h ψ)
  | .imp φ ψ   => cg2 Fm.imp (rn_congr h φ) (rn_congr h ψ)
  | .xor φ ψ   => cg2 Fm.xor (rn_congr h φ) (rn_congr h ψ)
  | .xnor φ ψ  => cg2 Fm.xnor (rn_congr h φ) (rn_congr h ψ)

theorem rn_rn (σ τ : Nat → Nat) : ∀ φ, rn σ (rn τ φ) = rn (fun n => σ (τ n)) φ
  | .atom _    => rfl
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => congrArg Fm.neg (rn_rn σ τ φ)
  | .conj φ ψ  => cg2 Fm.conj (rn_rn σ τ φ) (rn_rn σ τ ψ)
  | .disj φ ψ  => cg2 Fm.disj (rn_rn σ τ φ) (rn_rn σ τ ψ)
  | .imp φ ψ   => cg2 Fm.imp (rn_rn σ τ φ) (rn_rn σ τ ψ)
  | .xor φ ψ   => cg2 Fm.xor (rn_rn σ τ φ) (rn_rn σ τ ψ)
  | .xnor φ ψ  => cg2 Fm.xnor (rn_rn σ τ φ) (rn_rn σ τ ψ)

/-! ## Two disjoint name spaces: even names for the left, odd for the right (structural, no division) -/

def dbl : Nat → Nat
  | 0     => 0
  | k + 1 => dbl k + 2
def dbl1 (k : Nat) : Nat := dbl k + 1
def half : Nat → Nat
  | 0     => 0
  | 1     => 0
  | k + 2 => half k + 1
def par : Nat → Bool
  | 0     => false
  | 1     => true
  | k + 2 => par k

theorem half_dbl : ∀ k, half (dbl k) = k
  | 0     => rfl
  | k + 1 => by show half (dbl k) + 1 = k + 1; rw [half_dbl k]
theorem half_dbl1 : ∀ k, half (dbl1 k) = k
  | 0     => rfl
  | k + 1 => by show half (dbl1 k) + 1 = k + 1; rw [half_dbl1 k]
theorem par_dbl : ∀ k, par (dbl k) = false
  | 0     => rfl
  | k + 1 => par_dbl k
theorem par_dbl1 : ∀ k, par (dbl1 k) = true
  | 0     => rfl
  | k + 1 => par_dbl1 k

/-- left part on even names, right part on odd names -/
def mix {α : Type} (f g : Nat → α) (k : Nat) : α := bif par k then g (half k) else f (half k)

theorem mix_l {α : Type} (f g : Nat → α) (k : Nat) : mix f g (dbl k) = f k := by
  show (bif par (dbl k) then g (half (dbl k)) else f (half (dbl k))) = f k
  rw [par_dbl, half_dbl]; rfl
theorem mix_r {α : Type} (f g : Nat → α) (k : Nat) : mix f g (dbl1 k) = g k := by
  show (bif par (dbl1 k) then g (half (dbl1 k)) else f (half (dbl1 k))) = g k
  rw [par_dbl1, half_dbl1]; rfl

/-! ## Every occurrence apart: `ap φ` has each atom once; `back φ` maps its names back to φ's -/

def ap : Fm → Fm
  | .atom _    => .atom 0
  | .top       => .top
  | .bot       => .bot
  | .neg φ     => .neg (ap φ)
  | .conj φ ψ  => .conj (rn dbl (ap φ)) (rn dbl1 (ap ψ))
  | .disj φ ψ  => .disj (rn dbl (ap φ)) (rn dbl1 (ap ψ))
  | .imp φ ψ   => .imp (rn dbl (ap φ)) (rn dbl1 (ap ψ))
  | .xor φ ψ   => .xor (rn dbl (ap φ)) (rn dbl1 (ap ψ))
  | .xnor φ ψ  => .xnor (rn dbl (ap φ)) (rn dbl1 (ap ψ))

def back : Fm → Nat → Nat
  | .atom n    => fun _ => n
  | .top       => fun _ => 0
  | .bot       => fun _ => 0
  | .neg φ     => back φ
  | .conj φ ψ  => mix (back φ) (back ψ)
  | .disj φ ψ  => mix (back φ) (back ψ)
  | .imp φ ψ   => mix (back φ) (back ψ)
  | .xor φ ψ   => mix (back φ) (back ψ)
  | .xnor φ ψ  => mix (back φ) (back ψ)

theorem back_l (f g : Nat → Nat) (x : Fm) (ih : rn f x = y) : rn (mix f g) (rn dbl x) = y := by
  rw [rn_rn]; exact (rn_congr (fun n => mix_l f g n) x).trans ih
theorem back_r (f g : Nat → Nat) (x : Fm) (ih : rn g x = y) : rn (mix f g) (rn dbl1 x) = y := by
  rw [rn_rn]; exact (rn_congr (fun n => mix_r f g n) x).trans ih

/-- merging the fresh names back gives the formula itself -/
theorem rn_ap : ∀ φ, rn (back φ) (ap φ) = φ
  | .atom _    => rfl
  | .top       => rfl
  | .bot       => rfl
  | .neg φ     => congrArg Fm.neg (rn_ap φ)
  | .conj φ ψ  => cg2 Fm.conj (back_l _ _ _ (rn_ap φ)) (back_r _ _ _ (rn_ap ψ))
  | .disj φ ψ  => cg2 Fm.disj (back_l _ _ _ (rn_ap φ)) (back_r _ _ _ (rn_ap ψ))
  | .imp φ ψ   => cg2 Fm.imp (back_l _ _ _ (rn_ap φ)) (back_r _ _ _ (rn_ap ψ))
  | .xor φ ψ   => cg2 Fm.xor (back_l _ _ _ (rn_ap φ)) (back_r _ _ _ (rn_ap ψ))
  | .xnor φ ψ  => cg2 Fm.xnor (back_l _ _ _ (rn_ap φ)) (back_r _ _ _ (rn_ap ψ))

/-! ## On the renamed formula, every reading is a cleaning -/

theorem any2 (f : Bool → Bool) : [true, false].any f = true → f true = true ∨ f false = true := by
  show (f true || (f false || false)) = true → _
  generalize f true = x; generalize f false = y
  cases x <;> cases y <;> decide

theorem and3 {x y z : Bool} : (x && y && z) = true → x = true ∧ y = true ∧ z = true := by
  cases x <;> cases y <;> cases z <;> decide

theorem not_t {x : Bool} : (!x) = true → x = false := by cases x <;> decide

/-- a reading of a combination comes from readings of its parts -/
theorem comb_ok (g : Bool → Bool → Bool) (p q : Bool × Bool) :
    ∀ b, ok b (comb g p q) = true → ∃ a e, ok a p = true ∧ ok e q = true ∧ g a e = b
  | true, h => by
      have h' : [true, false].any (fun a => [true, false].any (fun c => ok a p && ok c q && g a c)) = true := h
      rcases any2 _ h' with h1 | h1
      · rcases any2 _ h1 with h2 | h2
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨true, true, x, y, z⟩
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨true, false, x, y, z⟩
      · rcases any2 _ h1 with h2 | h2
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨false, true, x, y, z⟩
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨false, false, x, y, z⟩
  | false, h => by
      have h' : [true, false].any (fun a => [true, false].any (fun c => ok a p && ok c q && !(g a c))) = true := h
      rcases any2 _ h' with h1 | h1
      · rcases any2 _ h1 with h2 | h2
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨true, true, x, y, not_t z⟩
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨true, false, x, y, not_t z⟩
      · rcases any2 _ h1 with h2 | h2
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨false, true, x, y, not_t z⟩
        · obtain ⟨x, y, z⟩ := and3 h2; exact ⟨false, false, x, y, not_t z⟩

def pick : V → Bool
  | T => true
  | F => false
  | Z => true
theorem pick_ok : ∀ x : V, (subs x).contains (pick x) = true
  | T => rfl
  | F => rfl
  | Z => rfl

theorem atom_ok (x : V) : ∀ b, ok b ((subs x).contains true, (subs x).contains false) = true →
    (subs x).contains b = true := by
  intro b; cases x <;> cases b <;> decide

/-- the binary step: two cleanings on disjoint name spaces join into one -/
theorem realize_bin (v : Nat → V) (g : Bool → Bool → Bool) (φ ψ : Fm) (b : Bool)
    (ih1 : ∀ b, ok b (rd v φ) = true → ∃ c, cleans (fun k => v (back φ k)) c ∧ clEval c (ap φ) = b)
    (ih2 : ∀ b, ok b (rd v ψ) = true → ∃ c, cleans (fun k => v (back ψ k)) c ∧ clEval c (ap ψ) = b)
    (h : ok b (comb g (rd v φ) (rd v ψ)) = true) :
    ∃ c, cleans (fun k => v (mix (back φ) (back ψ) k)) c ∧
      g (clEval c (rn dbl (ap φ))) (clEval c (rn dbl1 (ap ψ))) = b := by
  obtain ⟨a, e, ha, he, hg⟩ := comb_ok g _ _ b h
  obtain ⟨c1, hc1, hv1⟩ := ih1 a ha
  obtain ⟨c2, hc2, hv2⟩ := ih2 e he
  refine ⟨mix c1 c2, ?_, ?_⟩
  · intro k
    show (subs (v (bif par k then back ψ (half k) else back φ (half k)))).contains
      (bif par k then c2 (half k) else c1 (half k)) = true
    generalize par k = t
    cases t
    · exact hc1 (half k)
    · exact hc2 (half k)
  · rw [clEval_rn, clEval_rn, clEval_congr (fun n => mix_l c1 c2 n), clEval_congr (fun n => mix_r c1 c2 n),
      hv1, hv2]
    exact hg

/-- every reading of the occurrences of φ is a cleaning of the occurrences-apart formula -/
theorem realize (v : Nat → V) : ∀ φ b, ok b (rd v φ) = true →
    ∃ c, cleans (fun k => v (back φ k)) c ∧ clEval c (ap φ) = b
  | .atom n, b, h => ⟨fun _ => b, fun _ => atom_ok (v n) b h, rfl⟩
  | .top, b, h => by
      have h' : ok b (true, false) = true := h
      have hb : b = true := by revert h'; cases b <;> decide
      exact ⟨fun k => pick (v (back .top k)), fun k => pick_ok _, hb.symm⟩
  | .bot, b, h => by
      have h' : ok b (false, true) = true := h
      have hb : b = false := by revert h'; cases b <;> decide
      exact ⟨fun k => pick (v (back .bot k)), fun k => pick_ok _, hb.symm⟩
  | .neg φ, b, h => by
      have h' : ok (!b) (rd v φ) = true := ok_neg b ((rd v φ).2, (rd v φ).1) h
      obtain ⟨c, hc, hv⟩ := realize v φ (!b) h'
      refine ⟨c, hc, ?_⟩
      show (!(clEval c (ap φ))) = b
      rw [hv]; cases b <;> rfl
  | .conj φ ψ, b, h => realize_bin v _ φ ψ b (realize v φ) (realize v ψ) h
  | .disj φ ψ, b, h => realize_bin v _ φ ψ b (realize v φ) (realize v ψ) h
  | .imp φ ψ, b, h  => realize_bin v _ φ ψ b (realize v φ) (realize v ψ) h
  | .xor φ ψ, b, h  => realize_bin v _ φ ψ b (realize v φ) (realize v ψ) h
  | .xnor φ ψ, b, h => realize_bin v _ φ ψ b (realize v φ) (realize v ψ) h

/-! ## The ceiling -/

/-- J sees an atom only through its mark: merging names that carry one mark changes nothing -/
def Blind (J : (Nat → V) → Fm → Bool) : Prop := ∀ v σ ψ, J v (rn σ ψ) = J (fun n => v (σ n)) ψ
/-- J says true only of what no cleaning makes false -/
def NoCreditT (J : (Nat → V) → Fm → Bool) : Prop := ∀ v φ, J v φ = true → stableT v φ
/-- J says true (of "φ is false") only when no cleaning makes φ true -/
def NoCreditF (J : (Nat → V) → Fm → Bool) : Prop := ∀ v φ, J v φ = true → stableF v φ

theorem to_apart {J : (Nat → V) → Fm → Bool} (hb : Blind J) {v : Nat → V} {φ : Fm} (h : J v φ = true) :
    J (fun k => v (back φ k)) (ap φ) = true := by
  have e := hb v (back φ) (ap φ)
  rw [rn_ap] at e
  rw [← e]; exact h

/-- **a blind verdict that gives no credit says true only of what is EARNED** -/
theorem earned_ceiling (J : (Nat → V) → Fm → Bool) (hb : Blind J) (hs : NoCreditT J)
    (v : Nat → V) (φ : Fm) (h : J v φ = true) : earnedR v φ := by
  have hst := hs _ _ (to_apart hb h)
  show (rd v φ).2 = false
  cases e : (rd v φ).2
  · rfl
  · obtain ⟨c, hc, hv⟩ := realize v φ false e
    have k := hst c hc
    rw [hv] at k
    exact absurd k (by decide)

/-- dually: such a verdict for "false" says it only of what is REFUTED -/
theorem refuted_ceiling (J : (Nat → V) → Fm → Bool) (hb : Blind J) (hs : NoCreditF J)
    (v : Nat → V) (φ : Fm) (h : J v φ = true) : refutedR v φ := by
  have hst := hs _ _ (to_apart hb h)
  show (rd v φ).1 = false
  cases e : (rd v φ).1
  · rfl
  · obtain ⟨c, hc, hv⟩ := realize v φ true e
    have k := hst c hc
    rw [hv] at k
    exact absurd k (by decide)

/-- EARNED as a verdict -/
def earnedJ (v : Nat → V) (φ : Fm) : Bool := !(rd v φ).2

/-- **the ceiling is reached**: EARNED is blind and gives no credit -/
theorem earned_attains : Blind earnedJ ∧ NoCreditT earnedJ := by
  refine ⟨fun v σ ψ => by show (!(rd v (rn σ ψ)).2) = !(rd _ ψ).2; rw [rd_rn], ?_⟩
  intro v φ h
  apply earnedR_stable
  show (rd v φ).2 = false
  exact not_t h

def c01 : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- **CLASSICALLY TRUE takes the credit on identity**: p ∨ ¬p with p dirty is true in every cleaning,
    p ∨ ¬q with p, q dirty is not — and the second merges into the first (σ = all names to 0). -/
theorem stable_takes_credit :
    stableT (fun _ => Z) (.disj (.atom 0) (.neg (.atom 0))) ∧
    ¬ stableT (fun _ => Z) (.disj (.atom 0) (.neg (.atom 1))) ∧
    rn (fun _ => 0) (.disj (.atom 0) (.neg (.atom 1))) = .disj (.atom 0) (.neg (.atom 0)) := by
  refine ⟨?_, ?_, rfl⟩
  · intro c _
    show (c 0 || !c 0) = true
    generalize c 0 = x; cases x <;> rfl
  · intro h
    have k := h c01 (fun n => by cases n <;> rfl)
    exact absurd k (by decide)

end ZCeiling


#print axioms ZCeiling.cg2
#print axioms ZCeiling.rd_rn
#print axioms ZCeiling.clEval_rn
#print axioms ZCeiling.clEval_congr
#print axioms ZCeiling.rn_congr
#print axioms ZCeiling.rn_rn
#print axioms ZCeiling.half_dbl
#print axioms ZCeiling.half_dbl1
#print axioms ZCeiling.par_dbl
#print axioms ZCeiling.par_dbl1
#print axioms ZCeiling.mix_l
#print axioms ZCeiling.mix_r
#print axioms ZCeiling.back_l
#print axioms ZCeiling.back_r
#print axioms ZCeiling.rn_ap
#print axioms ZCeiling.any2
#print axioms ZCeiling.and3
#print axioms ZCeiling.not_t
#print axioms ZCeiling.comb_ok
#print axioms ZCeiling.pick_ok
#print axioms ZCeiling.atom_ok
#print axioms ZCeiling.realize_bin
#print axioms ZCeiling.realize
#print axioms ZCeiling.to_apart
#print axioms ZCeiling.earned_ceiling
#print axioms ZCeiling.refuted_ceiling
#print axioms ZCeiling.earned_attains
#print axioms ZCeiling.stable_takes_credit
