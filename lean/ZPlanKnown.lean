-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Formalised in Lean by Claude (Anthropic, an AI model) under the curation of Vitaly Reznik, 2027-01-01.
import ZPlan
import NoGift
/-!
# ZPlanKnown — the cheapest plan of checks when a result is known. Zero axioms.

The curator, 2027-01-01: with the detective (`zdetective.py`) part of what was to be checked need not be checked, it can be computed.
`zdetective_plan.py` puts the two together; this file is its theorem.

`ZPlan` proves the optimum for ONE test of when to stop: the judge says EARNED or REFUTED. Nothing in that proof needs the judge.
Here the test is any `done`, a Boolean on markings, that holds once every ground is clean:
* `optimal`                    the recursion `opt` is the least worst-case cost over all plans that end where `done` holds;
* `knowing_never_costs_more`   if one test is satisfied wherever another is, its optimum is no dearer. Knowing a result can only
                               satisfy the test earlier: so it never makes the checking dearer.
The test with a known result: `known fits goals ds v` - every goal has one value over all the fillings of v that fit what is known.
* `known_done_clean`           it holds once everything is clean, so the two theorems above are about it;
* `known_done_means`           and it is right: when it holds, every two fillings that fit give each goal the same value - the
                               goal is computed;
* `less_known_done`            what is done knowing nothing is done knowing something.

NOT CLAIMED: that the known result is right (the premise of it all), nor that a ground keeps one value for all its reads - a filling
gives it one. A computed value is not a checked one. Elementary; not claimed as new.
-/

namespace V
namespace PlanKnown
open ZPlan (upd upd_same upd_other In rem in_rem rem_in rem_len_lt least least_le least_attained mx le_mx_l le_mx_r mx_le mx_mono)

/-- a plan of checks: stop, or check a ground and go on by its answer -/
abbrev Tree := ZPlan.Plan

/-- the plan asks only dirty grounds and stops only where `done` holds -/
def Valid (done : (Nat → V) → Bool) : Tree → (Nat → V) → Prop
  | .done, v => done v = true
  | .ask n y no, v => v n = Z ∧ Valid done y (upd v n T) ∧ Valid done no (upd v n F)

variable (cost : Nat → Nat) (done : (Nat → V) → Bool)

/-- the least guaranteed cost of getting to `done`, with `fuel` checks at most -/
def opt : Nat → List Nat → (Nat → V) → Nat
  | 0, _, _ => 0
  | k + 1, ds, v => cond (done v) 0 (least (ZPlan.step cost (opt k) ds v) ds)

theorem opt_done (k : Nat) (ds : List Nat) (v : Nat → V) (h : done v = true) : opt cost done (k + 1) ds v = 0 := by
  show cond (done v) 0 _ = 0
  rw [h]; rfl
theorem opt_open (k : Nat) (ds : List Nat) (v : Nat → V) (h : done v = false) :
    opt cost done (k + 1) ds v = least (ZPlan.step cost (opt cost done k) ds v) ds := by
  show cond (done v) 0 _ = _
  rw [h]; rfl

/-- no valid plan is cheaper in the worst case than `opt` says -/
theorem opt_le : ∀ (p : Tree) (k : Nat) (ds : List Nat) (v : Nat → V), (∀ n, v n = Z → In n ds) → Valid done p v →
    opt cost done k ds v ≤ ZPlan.worst cost p
  | .done, 0, _, _, _, _ => Nat.le_refl 0
  | .done, k + 1, ds, v, _, hv => by rw [opt_done cost done k ds v hv]; exact Nat.le_refl 0
  | .ask _ _ _, 0, _, _, _, _ => Nat.zero_le _
  | .ask n y no, k + 1, ds, v, hd, hv => by
    obtain ⟨hz, vy, vn⟩ := hv
    cases hdec : done v with
    | true => rw [opt_done cost done k ds v hdec]; exact Nat.zero_le _
    | false =>
      have dirty : ∀ (x : V), x ≠ Z → ∀ m, upd v n x m = Z → In m (rem n ds) := by
        intro x hx m hm
        cases Nat.decEq m n with
        | isTrue e => rw [e, upd_same] at hm; exact absurd hm hx
        | isFalse e => rw [upd_other v n x e] at hm; exact in_rem e (hd m hm)
      have hy := opt_le y k (rem n ds) (upd v n T) (dirty T (fun e => V.noConfusion e)) vy
      have hn := opt_le no k (rem n ds) (upd v n F) (dirty F (fun e => V.noConfusion e)) vn
      rw [opt_open cost done k ds v hdec]
      exact Nat.le_trans (least_le _ (hd n hz)) (Nat.add_le_add_left (mx_mono hy hn) _)

/-- and some valid plan costs no more, if `done` holds once everything is clean -/
theorem opt_attained (hc : ∀ v, (∀ n, v n ≠ Z) → done v = true) :
    ∀ (k : Nat) (ds : List Nat) (v : Nat → V), ds.length ≤ k → (∀ n, v n = Z → In n ds) →
    (∀ n, In n ds → v n = Z) → ∃ p, Valid done p v ∧ ZPlan.worst cost p ≤ opt cost done k ds v
  | 0, ds, v, hl, hd, _ => by
    cases ds with
    | nil => exact ⟨.done, hc v (fun n e => hd n e), Nat.le_refl 0⟩
    | cons a r => exact absurd hl (Nat.not_succ_le_zero _)
  | k + 1, ds, v, hl, hd, hz => by
    cases hdec : done v with
    | true => exact ⟨.done, hdec, Nat.zero_le _⟩
    | false =>
      cases ds with
      | nil =>
        have := hc v (fun n e => hd n e)
        rw [hdec] at this; exact Bool.noConfusion this
      | cons a r =>
        obtain ⟨n, hin, he⟩ := least_attained (ZPlan.step cost (opt cost done k) (a :: r) v) a r
        have zn : v n = Z := hz n hin
        have len : (rem n (a :: r)).length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (rem_len_lt hin) hl)
        have dirty : ∀ (x : V), x ≠ Z → ∀ m, upd v n x m = Z → In m (rem n (a :: r)) := by
          intro x hx m hm
          cases Nat.decEq m n with
          | isTrue e => rw [e, upd_same] at hm; exact absurd hm hx
          | isFalse e => rw [upd_other v n x e] at hm; exact in_rem e (hd m hm)
        have listed : ∀ (x : V) m, In m (rem n (a :: r)) → upd v n x m = Z := by
          intro x m hm
          have := rem_in hm
          rw [upd_other v n x this.2]; exact hz m this.1
        obtain ⟨py, vy, wy⟩ := opt_attained hc k (rem n (a :: r)) (upd v n T) len (dirty T (fun e => V.noConfusion e)) (listed T)
        obtain ⟨pn, vn, wn⟩ := opt_attained hc k (rem n (a :: r)) (upd v n F) len (dirty F (fun e => V.noConfusion e)) (listed F)
        refine ⟨.ask n py pn, ⟨zn, vy, vn⟩, ?_⟩
        rw [opt_open cost done k (a :: r) v hdec, he]
        exact Nat.add_le_add_left (mx_mono wy wn) _

/-- **The optimum, for any test of done.** -/
theorem optimal (hc : ∀ v, (∀ n, v n ≠ Z) → done v = true) (k : Nat) (ds : List Nat) (v : Nat → V) (hl : ds.length ≤ k)
    (hd : ∀ n, v n = Z → In n ds) (hz : ∀ n, In n ds → v n = Z) :
    ∃ p, Valid done p v ∧ ZPlan.worst cost p = opt cost done k ds v ∧
      ∀ q, Valid done q v → ZPlan.worst cost p ≤ ZPlan.worst cost q := by
  obtain ⟨p, vp, wp⟩ := opt_attained cost done hc k ds v hl hd hz
  have lo := opt_le cost done p k ds v hd vp
  exact ⟨p, vp, Nat.le_antisymm wp lo, fun q vq => Nat.le_trans wp (opt_le cost done q k ds v hd vq)⟩

/-- a plan that ends where one test holds ends where an easier one holds -/
theorem valid_mono {d1 d2 : (Nat → V) → Bool} (h : ∀ v, d1 v = true → d2 v = true) :
    ∀ (p : Tree) (v : Nat → V), Valid d1 p v → Valid d2 p v
  | .done, v, hv => h v hv
  | .ask _ y no, _, hv => ⟨hv.1, valid_mono h y _ hv.2.1, valid_mono h no _ hv.2.2⟩

/-- **Knowing more never costs more.** -/
theorem knowing_never_costs_more {d1 d2 : (Nat → V) → Bool} (h : ∀ v, d1 v = true → d2 v = true)
    (hc : ∀ v, (∀ n, v n ≠ Z) → d1 v = true) (k : Nat) (ds : List Nat) (v : Nat → V) (hl : ds.length ≤ k)
    (hd : ∀ n, v n = Z → In n ds) (hz : ∀ n, In n ds → v n = Z) : opt cost d2 k ds v ≤ opt cost d1 k ds v := by
  obtain ⟨p, vp, wp⟩ := opt_attained cost d1 hc k ds v hl hd hz
  exact Nat.le_trans (opt_le cost d2 p k ds v hd (valid_mono h p v vp)) wp

/-! ### the test when a result is known -/

/-- p holds at every filling of the dirty grounds among ds -/
def every : List Nat → (Nat → V) → ((Nat → V) → Bool) → Bool
  | [], v, p => p v
  | n :: ds, v, p => cond (v n == Z) (every ds (upd v n T) p && every ds (upd v n F) p) (every ds v p)

/-- the goal g has one value over all the fillings that fit -/
def one (fits g : (Nat → V) → Bool) (ds : List Nat) (v : Nat → V) : Bool :=
  every ds v (fun w => !fits w || g w) || every ds v (fun w => !fits w || !g w)

/-- every goal does -/
def known (fits : (Nat → V) → Bool) (ds : List Nat) (v : Nat → V) : List ((Nat → V) → Bool) → Bool
  | [] => true
  | g :: gs => one fits g ds v && known fits ds v gs

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a; exact h; rfl
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a; exact Bool.noConfusion h; exact h
theorem and_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem eqZ {x : V} (h : x ≠ Z) : (x == Z) = false := by
  cases x with
  | T => rfl
  | F => rfl
  | Z => exact absurd rfl h

theorem every_clean (p : (Nat → V) → Bool) : ∀ (ds : List Nat) (v : Nat → V), (∀ n, v n ≠ Z) → every ds v p = p v
  | [], _, _ => rfl
  | n :: ds, v, h => by
    show cond (v n == Z) _ (every ds v p) = p v
    rw [eqZ (h n)]
    exact every_clean p ds v h

/-- the test holds once everything is clean -/
theorem known_done_clean (fits : (Nat → V) → Bool) (ds : List Nat) (v : Nat → V) (h : ∀ n, v n ≠ Z) :
    ∀ gs, known fits ds v gs = true
  | [] => rfl
  | g :: gs => by
    refine and_i ?_ (known_done_clean fits ds v h gs)
    show (every ds v (fun w => !fits w || g w) || every ds v (fun w => !fits w || !g w)) = true
    rw [every_clean _ ds v h, every_clean _ ds v h]
    cases fits v <;> cases g v <;> rfl

theorem every_mono {p q : (Nat → V) → Bool} (h : ∀ w, p w = true → q w = true) :
    ∀ (ds : List Nat) (v : Nat → V), every ds v p = true → every ds v q = true
  | [], v, hp => h v hp
  | n :: ds, v, hp => by
    show cond (v n == Z) (every ds (upd v n T) q && every ds (upd v n F) q) (every ds v q) = true
    have hp' : cond (v n == Z) (every ds (upd v n T) p && every ds (upd v n F) p) (every ds v p) = true := hp
    cases hz : (v n == Z) with
    | true => rw [hz] at hp'; exact and_i (every_mono h ds _ (and_l hp')) (every_mono h ds _ (and_r hp'))
    | false => rw [hz] at hp'; exact every_mono h ds _ hp'

theorem or_inv {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl
theorem weaken {a b : Bool} (f : Bool) (h : (!a || b) = true) (ha : f = true → a = true) : (!f || b) = true := by
  cases f
  · rfl
  · rw [ha rfl] at h; exact h

/-- **what is done knowing less is done knowing more** -/
theorem less_known_done {f1 f2 : (Nat → V) → Bool} (h : ∀ w, f2 w = true → f1 w = true) (ds : List Nat) (v : Nat → V) :
    ∀ gs, known f1 ds v gs = true → known f2 ds v gs = true
  | [], _ => rfl
  | g :: gs, hk => by
    refine and_i ?_ (less_known_done h ds v gs (and_r hk))
    show (every ds v (fun w => !f2 w || g w) || every ds v (fun w => !f2 w || !g w)) = true
    cases or_inv (and_l hk) with
    | inl a => rw [every_mono (fun w hw => weaken (f2 w) hw (h w)) ds v a]; rfl
    | inr b =>
      rw [every_mono (fun w hw => weaken (f2 w) hw (h w)) ds v b]
      cases every ds v (fun w => !f2 w || g w) <;> rfl

/-- u is a filling of v: it keeps what is clean and has no Z -/
def Filling (v u : Nat → V) : Prop := (∀ n, v n ≠ Z → u n = v n) ∧ ∀ n, u n ≠ Z

/-- p reads an assignment only through its values -/
def Reads (p : (Nat → V) → Bool) : Prop := ∀ u w, (∀ n, u n = w n) → p u = p w

theorem every_sound {p : (Nat → V) → Bool} (hp : Reads p) : ∀ (ds : List Nat) (v : Nat → V), (∀ n, v n = Z → In n ds) →
    every ds v p = true → ∀ u, Filling v u → p u = true
  | [], v, hd, h, u, hu => by rw [hp u v (fun n => hu.1 n (fun e => hd n e))]; exact h
  | n :: ds, v, hd, h, u, hu => by
    have h' : cond (v n == Z) (every ds (upd v n T) p && every ds (upd v n F) p) (every ds v p) = true := h
    have next : ∀ x, x ≠ Z → u n = x → v n = Z → every ds (upd v n x) p = true → p u = true := by
      intro x hx e hz hx'
      refine every_sound hp ds (upd v n x) ?_ hx' u ⟨?_, hu.2⟩
      · intro m hm
        cases Nat.decEq m n with
        | isTrue em => rw [em, upd_same] at hm; exact absurd hm hx
        | isFalse em =>
          rw [upd_other v n x em] at hm
          cases hd m hm with
          | inl k => exact absurd k em
          | inr k => exact k
      · intro m hm
        cases Nat.decEq m n with
        | isTrue em => rw [em, upd_same]; exact e
        | isFalse em => rw [upd_other v n x em] at hm ⊢; exact hu.1 m hm
    cases hv : v n with
    | Z =>
      rw [hv] at h'
      have h2 : (every ds (upd v n T) p && every ds (upd v n F) p) = true := h'
      cases hun : u n with
      | T => exact next T (fun k => nomatch k) hun hv (and_l h2)
      | F => exact next F (fun k => nomatch k) hun hv (and_r h2)
      | Z => exact absurd hun (hu.2 n)
    | T =>
      rw [hv] at h'
      refine every_sound hp ds v ?_ h' u hu
      intro m hm
      cases hd m hm with
      | inl k => rw [k, hv] at hm; exact nomatch hm
      | inr k => exact k
    | F =>
      rw [hv] at h'
      refine every_sound hp ds v ?_ h' u hu
      intro m hm
      cases hd m hm with
      | inl k => rw [k, hv] at hm; exact nomatch hm
      | inr k => exact k

/-- g is one of the goals -/
def Goal (g : (Nat → V) → Bool) : List ((Nat → V) → Bool) → Prop
  | [] => False
  | k :: gs => g = k ∨ Goal g gs

/-- **when the test holds, every goal is computed**: two fillings that fit what is known give it the same value -/
theorem known_done_means {fits : (Nat → V) → Bool} (hf : Reads fits) (ds : List Nat) (v : Nat → V) (hd : ∀ n, v n = Z → In n ds) :
    ∀ gs, known fits ds v gs = true → ∀ g, Goal g gs → Reads g →
      ∀ u w, Filling v u → Filling v w → fits u = true → fits w = true → g u = g w
  | [], _, _, hg, _, _, _, _, _, _, _ => hg.elim
  | k :: gs, h, g, hg, hr, u, w, hu, hw, fu, fw => by
    cases hg with
    | inr hg' => exact known_done_means hf ds v hd gs (and_r h) g hg' hr u w hu hw fu fw
    | inl e =>
      have h1 : one fits g ds v = true := by rw [e]; exact and_l h
      have rd : ∀ b : Bool, Reads (fun z => !fits z || (b != g z)) := fun b x y exy => by
        show (!fits x || (b != g x)) = (!fits y || (b != g y)); rw [hf x y exy, hr x y exy]
      have yes : ∀ z, Filling v z → fits z = true → every ds v (fun w => !fits w || g w) = true → g z = true := by
        intro z hz fz ha
        have := every_sound (p := fun w => !fits w || g w)
          (fun x y exy => by show (!fits x || g x) = (!fits y || g y); rw [hf x y exy, hr x y exy]) ds v hd ha z hz
        have t : (!fits z || g z) = true := this
        rw [fz] at t; exact t
      have no : ∀ z, Filling v z → fits z = true → every ds v (fun w => !fits w || !g w) = true → g z = false := by
        intro z hz fz ha
        have := every_sound (p := fun w => !fits w || !g w)
          (fun x y exy => by show (!fits x || !g x) = (!fits y || !g y); rw [hf x y exy, hr x y exy]) ds v hd ha z hz
        have t : (!fits z || !g z) = true := this
        rw [fz] at t
        cases hgz : g z with
        | false => rfl
        | true => rw [hgz] at t; exact nomatch t
      cases or_inv h1 with
      | inl a => rw [yes u hu fu a, yes w hw fw a]
      | inr b => rw [no u hu fu b, no w hw fw b]

/-! ### for formulas: the known results and the goals are claims of ZTL -/

/-- does φ come out as r? -/
def comes (φ : Fm) (r : V) (w : Nat → V) : Bool := decide (evalF w φ = r)

theorem comes_reads (φ : Fm) (r : V) : Reads (comes φ r) := by
  intro u w h
  show decide (evalF u φ = r) = decide (evalF w φ = r)
  rw [evalF_congr u w φ (fun n _ => h n)]

/-- **exactly one of three took the key**: knowing it, two checks in the worst case; not knowing it, three -/
def key : Fm := .disj (.conj (.atom 0) (.conj (.neg (.atom 1)) (.neg (.atom 2))))
  (.disj (.conj (.neg (.atom 0)) (.conj (.atom 1) (.neg (.atom 2)))) (.conj (.neg (.atom 0)) (.conj (.neg (.atom 1)) (.atom 2))))
def who : List ((Nat → V) → Bool) := [comes (.atom 0) T, comes (.atom 1) T, comes (.atom 2) T]
theorem key_two_not_three :
    opt ZPlan.unit (fun v => known (comes key T) [0, 1, 2] v who) 3 [0, 1, 2] ZPlan.blank = 2 ∧
    opt ZPlan.unit (fun v => known (fun _ => true) [0, 1, 2] v who) 3 [0, 1, 2] ZPlan.blank = 3 := by decide

end PlanKnown
end V

#print axioms V.PlanKnown.optimal
#print axioms V.PlanKnown.knowing_never_costs_more
#print axioms V.PlanKnown.known_done_clean
#print axioms V.PlanKnown.known_done_means
#print axioms V.PlanKnown.less_known_done
#print axioms V.PlanKnown.comes_reads
#print axioms V.PlanKnown.key_two_not_three
