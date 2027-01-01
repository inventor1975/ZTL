-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Formalised in Lean by Claude (Anthropic, an AI model) under the curation of Vitaly Reznik, 2027-01-01.
import ZReach
import ZSpeaks
/-!
# ZDetective — the result is known, what were the dirty inputs? Zero axioms.

The curator's question of 2027-01-01, `zdetective.py`: a formula, a result known from outside, some inputs dirty. Read the tables
the other way and say what each dirty input must have been. (`ZBackward` looks ahead: what to CHECK.)

THE SETTING. `L n x` says that atom n may have the value x. A clean atom has one value; a dirty one T and F when the result
is a fact of the world, T, F and Z when it is a verdict over marks one does not see; `hold L n x` holds atom n at x - at the
mark Z too, which `ZReach` could not say. `Allowed L w`: the assignment w keeps to L. `pass` is the walk up the tree that
`zdetective.py` makes (through `zreach.py`): the values the formula can take.

PROVED HERE.
1. `excluded_right`, `recovered_right`, `tie_right` - what the pass strikes out is rightly struck out. If the result comes out
   and every value of an input but x is struck out, the input WAS x, whatever else was the case. Two values struck out
   together did not occur together.
2. `forced_says_nothing`, `earned_says_nothing` - a result that comes out whatever the dirty inputs are tells nothing about
   them: each value of each input still fits. In particular a claim ZTL grants over its dirty inputs.
3. `common_result_pins_nothing` - a result that comes out in MORE THAN HALF of the fillings pins no SINGLE input. So one can know
   in advance when it is useless to ask for one; a pair of values may still be struck out (`common_result_may_strike_a_pair`). (Seen first as a zero in a table: 8,909 rules, 31,911 inputs, none returned.)
4. `someone_moved` - if no single value per input gives the result, and the reads gave it all the same, then two reads
   of ONE input had different values: such a pair is found among the reads of the formula.
And `mark_recovered`: a verdict can give away the mark Z itself.

NOT CLAIMED. That the result is right: `recovered_right` takes it as a premise, and a wrong result gives wrong inputs. That a
value the pass leaves standing can occur: `zdetective.py` shows a filling for it, re-evaluated. Nothing here moves a mark.
Elementary; not claimed as new.
-/

namespace V
namespace Detective
open Reach (EFm erase upd anyV anyV_of img1 img2 img1_of img2_of beq_refl)

/-- atom n held at the value x, the others as they were -/
def hold (L : Nat → V → Bool) (n : Nat) (x : V) : Nat → V → Bool :=
  fun m y => if m = n then y == x else L m y

/-- the assignment w keeps to the values allowed by L -/
def Allowed (L : Nat → V → Bool) (w : Nat → V) : Prop := ∀ n, L n (w n) = true

/-- THE PASS: does the walk up the tree report the value r? An enumeration point reads its formula once per allowed value. -/
def pass : (Nat → V → Bool) → EFm → V → Bool
  | L, .atom n,   r => L n r
  | _, .top,      r => r == T
  | _, .bot,      r => r == F
  | L, .neg a,    r => img1 znot (pass L a) r
  | L, .conj a b, r => img2 zand (pass L a) (pass L b) r
  | L, .disj a b, r => img2 zor (pass L a) (pass L b) r
  | L, .imp a b,  r => img2 zimp (pass L a) (pass L b) r
  | L, .xor a b,  r => img2 zxor (pass L a) (pass L b) r
  | L, .xnor a b, r => img2 zxnor (pass L a) (pass L b) r
  | L, .enum n a, r => anyV (fun x => L n x && pass (hold L n x) a r)

theorem hold_allowed (L : Nat → V → Bool) (w : Nat → V) (h : Allowed L w) (n : Nat) (x : V) (e : w n = x) :
    Allowed (hold L n x) w := by
  intro m
  show (if m = n then w m == x else L m (w m)) = true
  by_cases hm : m = n
  · rw [if_pos hm, hm, e]; exact beq_refl x
  · rw [if_neg hm]; exact h m

/-- the pass never misses a value -/
theorem pass_sound (φ : EFm) : ∀ (L : Nat → V → Bool) (w : Nat → V), Allowed L w → pass L φ (evalF w (erase φ)) = true := by
  induction φ with
  | atom n => intro L w h; exact h n
  | top => intro L w _; rfl
  | bot => intro L w _; rfl
  | neg a ih => intro L w h; exact img1_of znot _ _ (ih L w h)
  | conj a b iha ihb => intro L w h; exact img2_of zand _ _ _ _ (iha L w h) (ihb L w h)
  | disj a b iha ihb => intro L w h; exact img2_of zor _ _ _ _ (iha L w h) (ihb L w h)
  | imp a b iha ihb => intro L w h; exact img2_of zimp _ _ _ _ (iha L w h) (ihb L w h)
  | xor a b iha ihb => intro L w h; exact img2_of zxor _ _ _ _ (iha L w h) (ihb L w h)
  | xnor a b iha ihb => intro L w h; exact img2_of zxnor _ _ _ _ (iha L w h) (ihb L w h)
  | enum n a ih =>
    intro L w h
    refine anyV_of _ (w n) ?_
    show (L n (w n) && pass (hold L n (w n)) a (evalF w (erase a))) = true
    rw [h n, ih _ w (hold_allowed L w h n (w n) rfl)]; rfl

/-! ## 1. What is struck out is rightly struck out -/

/-- **a value struck out was not there** -/
theorem excluded_right (φ : EFm) (L : Nat → V → Bool) (r : V) (n : Nat) (x : V) (hx : pass (hold L n x) φ r = false)
    (w : Nat → V) (hw : Allowed L w) (hr : evalF w (erase φ) = r) : w n ≠ x := by
  intro e
  have h := pass_sound φ _ w (hold_allowed L w hw n x e)
  rw [hr, hx] at h
  exact Bool.false_ne_true h

/-- **a recovered value is right**: the result came out, every allowed value but x is struck out, so the input was x -/
theorem recovered_right (φ : EFm) (L : Nat → V → Bool) (r : V) (n : Nat) (x : V)
    (hx : ∀ y, y ≠ x → L n y = true → pass (hold L n y) φ r = false)
    (w : Nat → V) (hw : Allowed L w) (hr : evalF w (erase φ) = r) : w n = x :=
  match decEq (w n) x with
  | isTrue e => e
  | isFalse ne => absurd rfl (excluded_right φ L r n (w n) (hx (w n) ne (hw n)) w hw hr)

/-- **two values struck out together did not occur together** -/
theorem tie_right (φ : EFm) (L : Nat → V → Bool) (r : V) (n m : Nat) (x y : V)
    (hx : pass (hold (hold L n x) m y) φ r = false)
    (w : Nat → V) (hw : Allowed L w) (hr : evalF w (erase φ) = r) : ¬ (w n = x ∧ w m = y) :=
  fun e => excluded_right φ (hold L n x) r m y hx w (hold_allowed L w hw n x e.1) hr e.2

/-! ## 2. A forced result says nothing -/

theorem upd_same (w : Nat → V) (n : Nat) (x : V) : upd w n x n = x := by
  show (if n = n then x else w n) = x
  rw [if_pos rfl]

theorem upd_other (w : Nat → V) (n m : Nat) (x : V) (h : m ≠ n) : upd w n x m = w m := by
  show (if m = n then x else w m) = w m
  rw [if_neg h]

theorem upd_allowed (L : Nat → V → Bool) (w : Nat → V) (h : Allowed L w) (n : Nat) (x : V) (hx : L n x = true) :
    Allowed L (upd w n x) := by
  intro m
  by_cases hm : m = n
  · rw [hm, upd_same]; exact hx
  · rw [upd_other w n m x hm]; exact h m

/-- **where the result is forced, every allowed value of every input still fits it** -/
theorem forced_says_nothing (φ : Fm) (L : Nat → V → Bool) (r : V) (hf : ∀ w, Allowed L w → evalF w φ = r)
    (w : Nat → V) (hw : Allowed L w) (n : Nat) (x : V) (hx : L n x = true) :
    ∃ u, Allowed L u ∧ evalF u φ = r ∧ u n = x :=
  ⟨upd w n x, upd_allowed L w hw n x hx, hf _ (upd_allowed L w hw n x hx), upd_same w n x⟩

/-- **a claim ZTL itself grants (EARNED, or UNEARNED, CLASSICALLY TRUE) says nothing about its dirty inputs** -/
theorem earned_says_nothing (v : Nat → V) (φ : Fm) (h : earnedR v φ ∨ Speak.EarnedIfStable v φ) (n : Nat) (hn : v n = Z)
    (x : V) (hx : x ≠ Z) : ∃ w, refines v w ∧ total w ∧ evalF w φ = T ∧ w n = x := by
  have hr : refines v (upd (subst v T) n x) := by
    intro m hm
    have hmn : m ≠ n := fun e => hm (e ▸ hn)
    rw [upd_other _ n m x hmn]
    exact subst_refines v T m hm
  have ht : total (upd (subst v T) n x) := by
    intro m
    by_cases hmn : m = n
    · rw [hmn, upd_same]; exact hx
    · rw [upd_other _ n m x hmn]
      show (if v m = Z then T else v m) ≠ Z
      by_cases hz : v m = Z
      · rw [if_pos hz]; exact fun k => nomatch k
      · rw [if_neg hz]; exact hz
  exact ⟨_, hr, ht, (Speak.grant_iff_enum v φ).mp h _ hr ht, upd_same _ n x⟩

/-! ## 3. A common result pins nothing -/

/-- is atom n in the list? -/
def has (n : Nat) : List Nat → Bool
  | [] => false
  | m :: ds => if m = n then true else has n ds

/-- u fills the dirty atoms ds of w with T and F, and leaves the others alone -/
def Fill (ds : List Nat) (w u : Nat → V) : Prop :=
  (∀ m, has m ds = false → u m = w m) ∧ (∀ m, has m ds = true → u m ≠ Z)

/-- in how many fillings of ds does p hold? -/
def count : List Nat → ((Nat → V) → Bool) → (Nat → V) → Nat
  | [], p, w => if p w = true then 1 else 0
  | n :: ds, p, w => count ds p (upd w n T) + count ds p (upd w n F)

/-- the number of all fillings: 2 to the number of atoms -/
def size : List Nat → Nat
  | [] => 1
  | _ :: ds => size ds + size ds

theorem count_le (ds : List Nat) (p : (Nat → V) → Bool) : ∀ w, count ds p w ≤ size ds := by
  induction ds with
  | nil =>
    intro w
    show (if p w = true then 1 else 0) ≤ 1
    by_cases h : p w = true
    · rw [if_pos h]; exact Nat.le_refl 1
    · rw [if_neg h]; exact Nat.zero_le 1
  | cons n ds ih => intro w; exact Nat.add_le_add (ih _) (ih _)

theorem fill_cons (n : Nat) (ds : List Nat) (w u : Nat → V) (x : V) (hx : x ≠ Z) (h : Fill ds (upd w n x) u) :
    Fill (n :: ds) w u := by
  constructor
  · intro m hm
    by_cases e : n = m
    · rw [show has m (n :: ds) = (if n = m then true else has m ds) from rfl, if_pos e] at hm
      exact absurd hm (fun k => nomatch k)
    · rw [show has m (n :: ds) = (if n = m then true else has m ds) from rfl, if_neg e] at hm
      rw [h.1 m hm, upd_other w n m x (fun k => e k.symm)]
  · intro m hm
    cases hd : has m ds with
    | true => exact h.2 m hd
    | false =>
      by_cases e : n = m
      · rw [h.1 m hd, ← e, upd_same]; exact hx
      · rw [show has m (n :: ds) = (if n = m then true else has m ds) from rfl, if_neg e, hd] at hm
        exact absurd hm (fun k => nomatch k)

/-- where p fails at every filling, its failures are all the fillings -/
theorem count_never (ds : List Nat) (p : (Nat → V) → Bool) :
    ∀ w, (∀ u, Fill ds w u → p u = false) → count ds (fun u => !p u) w = size ds := by
  induction ds with
  | nil =>
    intro w h
    have hp := h w ⟨fun _ _ => rfl, fun _ k => nomatch k⟩
    show (if (!p w) = true then 1 else 0) = 1
    rw [hp]; rfl
  | cons n ds ih =>
    intro w h
    show count ds _ (upd w n T) + count ds _ (upd w n F) = size ds + size ds
    rw [ih _ (fun u hu => h u (fill_cons n ds w u T (fun k => nomatch k) hu)),
        ih _ (fun u hu => h u (fill_cons n ds w u F (fun k => nomatch k) hu))]

theorem count_none (ds : List Nat) (p : (Nat → V) → Bool) :
    ∀ w, (∀ u, Fill ds w u → p u = false) → count ds p w = 0 := by
  induction ds with
  | nil =>
    intro w h
    have hp := h w ⟨fun _ _ => rfl, fun _ k => nomatch k⟩
    show (if p w = true then 1 else 0) = 0
    rw [hp]; rfl
  | cons n ds ih =>
    intro w h
    show count ds p (upd w n T) + count ds p (upd w n F) = 0
    rw [ih _ (fun u hu => h u (fill_cons n ds w u T (fun k => nomatch k) hu)),
        ih _ (fun u hu => h u (fill_cons n ds w u F (fun k => nomatch k) hu))]

/-- **if p pins an atom, p holds in at most half of the fillings**: no oftener than it fails -/
theorem pinned_at_most_half (n : Nat) (x : V) (p : (Nat → V) → Bool) (ds : List Nat) :
    ∀ w, has n ds = true → (∀ u, Fill ds w u → p u = true → u n = x) → count ds p w ≤ count ds (fun u => !p u) w := by
  induction ds with
  | nil => intro w h; exact nomatch h
  | cons m ds ih =>
    intro w hn hp
    have hT := fun u hu => hp u (fill_cons m ds w u T (fun k => nomatch k) hu)
    have hF := fun u hu => hp u (fill_cons m ds w u F (fun k => nomatch k) hu)
    show count ds p (upd w m T) + count ds p (upd w m F) ≤ count ds _ (upd w m T) + count ds _ (upd w m F)
    cases hd : has n ds with
    | true => exact Nat.add_le_add (ih _ hd hT) (ih _ hd hF)
    | false =>
      have e : m = n := by
        by_cases e : m = n
        · exact e
        · rw [show has n (m :: ds) = (if m = n then true else has n ds) from rfl, if_neg e, hd] at hn
          exact nomatch hn
      -- on the branch where the atom is y ≠ x, p never holds
      have dead : ∀ y, y ≠ x → (∀ u, Fill ds (upd w m y) u → p u = true → u n = x) →
          ∀ u, Fill ds (upd w m y) u → p u = false := by
        intro y hy h u hu
        cases hpu : p u with
        | false => rfl
        | true =>
          have h1 := h u hu hpu
          rw [hu.1 n hd, ← e, upd_same] at h1
          exact absurd h1 hy
      cases decEq T x with
      | isFalse hx =>
        rw [count_none ds p _ (dead T hx hT), count_never ds p _ (dead T hx hT), Nat.zero_add]
        exact Nat.le_trans (count_le ds p _) (Nat.le_add_right _ _)
      | isTrue hx =>
        have hx' : F ≠ x := fun k => nomatch (k.trans hx.symm)
        rw [count_none ds p _ (dead F hx' hF), count_never ds p _ (dead F hx' hF), Nat.add_zero]
        exact Nat.le_trans (count_le ds p _) (Nat.le_add_left _ _)

/-- does the formula come out as r? -/
def gives (φ : Fm) (r : V) (w : Nat → V) : Bool := decide (evalF w φ = r)

/-- **a result that comes out in more than half of the fillings pins no input** -/
theorem common_result_pins_nothing (φ : Fm) (r : V) (ds : List Nat) (w : Nat → V)
    (h : count ds (fun u => !gives φ r u) w < count ds (gives φ r) w) (n : Nat) (hn : has n ds = true) (x : V) :
    ¬ ∀ u, Fill ds w u → evalF u φ = r → u n = x :=
  fun hp => absurd (pinned_at_most_half n x (gives φ r) ds w hn (fun u hu hg => hp u hu (of_decide_eq_true hg)))
    (Nat.not_le_of_gt h)

/-! ## 4. Someone moved -/

/-- the formula over the reads: atom i of ψ is the i-th read, and it reads the input ρ i -/
def ren (ρ : Nat → Nat) : Fm → Fm
  | .atom i => .atom (ρ i)
  | .top => .top
  | .bot => .bot
  | .neg a => .neg (ren ρ a)
  | .conj a b => .conj (ren ρ a) (ren ρ b)
  | .disj a b => .disj (ren ρ a) (ren ρ b)
  | .imp a b => .imp (ren ρ a) (ren ρ b)
  | .xor a b => .xor (ren ρ a) (ren ρ b)
  | .xnor a b => .xnor (ren ρ a) (ren ρ b)

/-- the read i occurs in ψ -/
def Occ (i : Nat) : Fm → Prop
  | .atom j => j = i
  | .top => False
  | .bot => False
  | .neg a => Occ i a
  | .conj a b => Occ i a ∨ Occ i b
  | .disj a b => Occ i a ∨ Occ i b
  | .imp a b => Occ i a ∨ Occ i b
  | .xor a b => Occ i a ∨ Occ i b
  | .xnor a b => Occ i a ∨ Occ i b

def orElse : Option V → Option V → Option V
  | some x, _ => some x
  | none, o => o

/-- the value some read of the input n had -/
def pick (ρ : Nat → Nat) (s : Nat → V) (n : Nat) : Fm → Option V
  | .atom i => if ρ i = n then some (s i) else none
  | .top => none
  | .bot => none
  | .neg a => pick ρ s n a
  | .conj a b => orElse (pick ρ s n a) (pick ρ s n b)
  | .disj a b => orElse (pick ρ s n a) (pick ρ s n b)
  | .imp a b => orElse (pick ρ s n a) (pick ρ s n b)
  | .xor a b => orElse (pick ρ s n a) (pick ρ s n b)
  | .xnor a b => orElse (pick ρ s n a) (pick ρ s n b)

/-- what `pick` says: a value some read of n had, or nothing, and then no read of n occurs -/
def Says (ρ : Nat → Nat) (s : Nat → V) (n : Nat) (P : Nat → Prop) : Option V → Prop
  | some x => ∃ j, P j ∧ ρ j = n ∧ s j = x
  | none => ∀ i, P i → ρ i ≠ n

theorem says_or (ρ : Nat → Nat) (s : Nat → V) (n : Nat) (P Q : Nat → Prop) (o o' : Option V)
    (h : Says ρ s n P o) (h' : Says ρ s n Q o') : Says ρ s n (fun i => P i ∨ Q i) (orElse o o') := by
  cases o with
  | some x => obtain ⟨j, p, e⟩ := h; exact ⟨j, .inl p, e⟩
  | none =>
    cases o' with
    | some y => obtain ⟨j, p, e⟩ := h'; exact ⟨j, .inr p, e⟩
    | none => exact fun i hi => hi.elim (h i) (h' i)

theorem pick_says (ρ : Nat → Nat) (s : Nat → V) (n : Nat) (ψ : Fm) :
    Says ρ s n (fun i => Occ i ψ) (pick ρ s n ψ) := by
  induction ψ with
  | atom i =>
    show Says ρ s n (fun k => i = k) (if ρ i = n then some (s i) else none)
    by_cases h : ρ i = n
    · rw [if_pos h]; exact ⟨i, rfl, h, rfl⟩
    · rw [if_neg h]; exact fun k hk => hk ▸ h
  | top => exact fun _ h => h.elim
  | bot => exact fun _ h => h.elim
  | neg a ih => exact ih
  | conj a b iha ihb => exact says_or ρ s n _ _ _ _ iha ihb
  | disj a b iha ihb => exact says_or ρ s n _ _ _ _ iha ihb
  | imp a b iha ihb => exact says_or ρ s n _ _ _ _ iha ihb
  | xor a b iha ihb => exact says_or ρ s n _ _ _ _ iha ihb
  | xnor a b iha ihb => exact says_or ρ s n _ _ _ _ iha ihb

theorem two (f : V → V → V) {P Q R : Prop} {x y x' y' : V} (ha : x = x' ∨ P) (hb : y = y' ∨ Q) (hp : P → R) (hq : Q → R) :
    f x y = f x' y' ∨ R :=
  match ha, hb with
  | .inl ea, .inl eb => .inl (by rw [ea, eb])
  | .inr p, _ => .inr (hp p)
  | .inl _, .inr q => .inr (hq q)

/-- either the reads give what one value per input gives, or some read differs from that value -/
theorem same_or_differs (ρ : Nat → Nat) (s w : Nat → V) (ψ : Fm) :
    evalF s ψ = evalF w (ren ρ ψ) ∨ ∃ i, Occ i ψ ∧ s i ≠ w (ρ i) := by
  induction ψ with
  | atom i =>
    exact match decEq (s i) (w (ρ i)) with
      | isTrue e => .inl e
      | isFalse ne => .inr ⟨i, rfl, ne⟩
  | top => exact .inl rfl
  | bot => exact .inl rfl
  | neg a ih => exact ih.elim (fun e => .inl (congrArg znot e)) .inr
  | conj a b iha ihb => exact two zand iha ihb (fun ⟨i, o, d⟩ => ⟨i, .inl o, d⟩) (fun ⟨i, o, d⟩ => ⟨i, .inr o, d⟩)
  | disj a b iha ihb => exact two zor iha ihb (fun ⟨i, o, d⟩ => ⟨i, .inl o, d⟩) (fun ⟨i, o, d⟩ => ⟨i, .inr o, d⟩)
  | imp a b iha ihb => exact two zimp iha ihb (fun ⟨i, o, d⟩ => ⟨i, .inl o, d⟩) (fun ⟨i, o, d⟩ => ⟨i, .inr o, d⟩)
  | xor a b iha ihb => exact two zxor iha ihb (fun ⟨i, o, d⟩ => ⟨i, .inl o, d⟩) (fun ⟨i, o, d⟩ => ⟨i, .inr o, d⟩)
  | xnor a b iha ihb => exact two zxnor iha ihb (fun ⟨i, o, d⟩ => ⟨i, .inl o, d⟩) (fun ⟨i, o, d⟩ => ⟨i, .inr o, d⟩)

def getOr : Option V → V → V
  | some x, _ => x
  | none, y => y

/-- **someone moved**: no value per input gives the result r, yet the reads s gave it - so two reads of one input had
different values, and both reads are reads of this formula. (`base` only says that the inputs can have some allowed
values at all.) Since 2027-01-01 `Occ i ψ` and `Occ j ψ` stand in the conclusion; before, the pair could lie outside ψ. -/
theorem someone_moved (ρ : Nat → Nat) (ψ : Fm) (L : Nat → V → Bool) (r : V) (base s : Nat → V)
    (hno : ∀ w, Allowed L w → evalF w (ren ρ ψ) ≠ r) (hb : Allowed L base) (hs : ∀ i, Occ i ψ → L (ρ i) (s i) = true)
    (hr : evalF s ψ = r) : ∃ i j, Occ i ψ ∧ Occ j ψ ∧ ρ i = ρ j ∧ s i ≠ s j := by
  have hw : Allowed L (fun n => getOr (pick ρ s n ψ) (base n)) := by
    intro n
    have h := pick_says ρ s n ψ
    show L n (getOr (pick ρ s n ψ) (base n)) = true
    cases hp : pick ρ s n ψ with
    | none => exact hb n
    | some x =>
      rw [hp] at h
      obtain ⟨j, o, hj, e⟩ := h
      show L n x = true
      rw [← e, ← hj]; exact hs j o
  rcases same_or_differs ρ s (fun n => getOr (pick ρ s n ψ) (base n)) ψ with e | ⟨i, oi, d⟩
  · exact absurd (e.symm.trans hr) (hno _ hw)
  · have h := pick_says ρ s (ρ i) ψ
    cases hp : pick ρ s (ρ i) ψ with
    | none => rw [hp] at h; exact absurd rfl (h i oi)
    | some x =>
      rw [hp] at h
      obtain ⟨j, oj, hj, e⟩ := h
      refine ⟨i, j, oi, oj, hj.symm, fun k => d ?_⟩
      show s i = getOr (pick ρ s (ρ i) ψ) (base (ρ i))
      rw [hp]
      exact k.trans e

/-! ## The mark itself -/

/-- **a verdict can give away the mark Z itself**: ¬¬a ∧ ¬(a ∧ a) comes out T exactly when a was Z -/
theorem mark_recovered (w : Nat → V) :
    evalF w (.conj (.neg (.neg (.atom 0))) (.neg (.conj (.atom 0) (.atom 0)))) = T ↔ w 0 = Z := by
  show zand (znot (znot (w 0))) (znot (zand (w 0) (w 0))) = T ↔ w 0 = Z
  cases w 0 with
  | T => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | F => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | Z => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## The premises can be met: two small cases -/

/-- atom 0 is clean and F, every other atom is dirty: a fact of the world, so T or F -/
def doorL : Nat → V → Bool := fun n x => if n = 0 then x == F else (x == T || x == F)

/-- the door is open by the key (atom 0) or the pick (atom 1); the key was not used; so the pick was -/
theorem door (w : Nat → V) (hw : Allowed doorL w) (h : evalF w (.disj (.atom 0) (.atom 1)) = T) : w 1 = T :=
  recovered_right (.disj (.atom 0) (.atom 1)) doorL T 1 T
    (fun y hy hl => match y, hy, hl with
      | T, hy, _ => absurd rfl hy
      | F, _, _ => rfl
      | Z, _, hl => nomatch hl) w hw h

/-- a ∨ b comes out T in 3 fillings of 4 - so it pins neither -/
theorem or_pins_nothing (w : Nat → V) (n : Nat) (hn : has n [0, 1] = true) (x : V) :
    ¬ ∀ u, Fill [0, 1] w u → evalF u (.disj (.atom 0) (.atom 1)) = T → u n = x :=
  common_result_pins_nothing _ T [0, 1] w (by show 1 < 3; exact Nat.le_succ 2) n hn x

/-- the same common result still strikes out a pair: a and b were not F together. "Pins no single input" is not "says nothing" -/
theorem common_result_may_strike_a_pair (w : Nat → V) (hw : Allowed (fun _ x => x == T || x == F) w)
    (h : evalF w (.disj (.atom 0) (.atom 1)) = T) : ¬ (w 0 = F ∧ w 1 = F) :=
  tie_right (.disj (.atom 0) (.atom 1)) _ T 0 1 F F rfl w hw h

end Detective
end V

#print axioms V.Detective.pass_sound
#print axioms V.Detective.excluded_right
#print axioms V.Detective.recovered_right
#print axioms V.Detective.tie_right
#print axioms V.Detective.forced_says_nothing
#print axioms V.Detective.earned_says_nothing
#print axioms V.Detective.pinned_at_most_half
#print axioms V.Detective.common_result_pins_nothing
#print axioms V.Detective.someone_moved
#print axioms V.Detective.mark_recovered
#print axioms V.Detective.door
#print axioms V.Detective.or_pins_nothing
#print axioms V.Detective.common_result_may_strike_a_pair
