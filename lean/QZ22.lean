import QZ17
import QZ18
import QZ20

/-!
# QZ22 — the classical bound of a functional UNDER A CONSTRAINT, swept by the kernel. Zero axioms.

(2026-11-29. Written with AI.)

QZ20 bounds a functional over EVERY assignment of definite values. Some classical bounds hold only for the
assignments that respect a relation between the questions - "these two are never both true", "exactly one of these
three" (the judge's `functional ... given <formula>`). Here the relation is a formula `BF` of the questions, and the
sweep of QZ20 is taken with it:

  `bound_given`   every assignment that SATISFIES the formula gives the functional at most c
  `floor_given`   ... and at least c
  `none_given`    no assignment satisfies the formula at all (a Kochen-Specker set has no classical side)

An atom of the formula is a question that HOLDS (shows +1); in an assignment `s`, `s k = true` says question k shows −1
(as in `QZ20.fval`), so the atom k is read `!(s k)`.
-/

namespace QZ22
open QZ8 QZ18 QZ20

/-- a relation between the questions' definite values -/
inductive BF where
  | atom : Nat → BF
  | not : BF → BF
  | and : BF → BF → BF
  | or : BF → BF → BF
  | imp : BF → BF → BF
  | xor : BF → BF → BF
  | xnor : BF → BF → BF
  | nand : BF → BF → BF
  | nor : BF → BF → BF

/-- THE VALUE of the relation under an assignment (question k holds iff `s k = false`) -/
def bev (s : Nat → Bool) : BF → Bool
  | .atom k => !(s k)
  | .not f => !(bev s f)
  | .and f g => bev s f && bev s g
  | .or f g => bev s f || bev s g
  | .imp f g => !(bev s f) || bev s g
  | .xor f g => bxor (bev s f) (bev s g)
  | .xnor f g => !(bxor (bev s f) (bev s g))
  | .nand f g => !(bev s f && bev s g)
  | .nor f g => !(bev s f || bev s g)

/-- every question the relation names passes the test p -/
def allV (p : Nat → Bool) : BF → Bool
  | .atom k => p k
  | .not f => allV p f
  | .and f g => allV p f && allV p g
  | .or f g => allV p f && allV p g
  | .imp f g => allV p f && allV p g
  | .xor f g => allV p f && allV p g
  | .xnor f g => allV p f && allV p g
  | .nand f g => allV p f && allV p g
  | .nor f g => allV p f && allV p g

theorem bev_congr {s s' : Nat → Bool} {p : Nat → Bool} (h : ∀ i, p i = true → s i = s' i) :
    ∀ f : BF, allV p f = true → bev s f = bev s' f
  | .atom k, hc => by show (!(s k)) = (!(s' k)); rw [h k hc]
  | .not f, hc => by show (!(bev s f)) = (!(bev s' f)); rw [bev_congr h f hc]
  | .and f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (bev s f && bev s g) = (bev s' f && bev s' g); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .or f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (bev s f || bev s g) = (bev s' f || bev s' g); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .imp f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (!(bev s f) || bev s g) = (!(bev s' f) || bev s' g); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .xor f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show bxor (bev s f) (bev s g) = bxor (bev s' f) (bev s' g); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .xnor f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (!(bxor (bev s f) (bev s g))) = (!(bxor (bev s' f) (bev s' g))); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .nand f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (!(bev s f && bev s g)) = (!(bev s' f && bev s' g)); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]
  | .nor f g, hc => by
      have hc' := QZ17.C2.band _ _ hc
      show (!(bev s f || bev s g)) = (!(bev s' f || bev s' g)); rw [bev_congr h f hc'.1, bev_congr h g hc'.2]

theorem imp_true : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide
theorem not_true : ∀ a : Bool, (!a) = true → a = false := by decide

/-- THE SWEEP UNDER A RELATION: a property of the value checked on every assignment of vs that satisfies f holds of
every assignment that satisfies f -/
theorem sweep_given (q : Z2 → Bool) {ts : List (Z2 × List Nat)} {vs : List Nat} {f : BF} (hc : covB vs ts = true)
    (hf : allV (fun i => memB i vs) f = true)
    (h : allS vs (fun _ => false) (fun s => !(bev s f) || q (fval s ts)) = true) :
    ∀ s : Nat → Bool, bev s f = true → q (fval s ts) = true := fun s hs => by
  cases allS_sound _ vs _ h s with
  | intro t ht =>
    have agree : ∀ i, memB i vs = true → s i = t i := fun i hi => (ht.2.1 i (memB_true vs hi)).symm
    have e : fval s ts = fval t ts := fval_congr (fun i hi => (ht.2.1 i hi).symm) ts hc
    have eb : bev s f = bev t f := bev_congr agree f hf
    rw [e]
    exact imp_true _ _ ht.1 (eb ▸ hs)

/-- under the relation the functional is at most c -/
theorem bound_given {ts : List (Z2 × List Nat)} {vs : List Nat} {f : BF} {c : Z2} (hc : covB vs ts = true)
    (hf : allV (fun i => memB i vs) f = true)
    (h : allS vs (fun _ => false) (fun s => !(bev s f) || zleB (fval s ts) c) = true) :
    ∀ s : Nat → Bool, bev s f = true → zle (fval s ts) c := fun s hs =>
  zleB_sound (sweep_given (fun x => zleB x c) hc hf h s hs)

/-- ... and at least c -/
theorem floor_given {ts : List (Z2 × List Nat)} {vs : List Nat} {f : BF} {c : Z2} (hc : covB vs ts = true)
    (hf : allV (fun i => memB i vs) f = true)
    (h : allS vs (fun _ => false) (fun s => !(bev s f) || zleB c (fval s ts)) = true) :
    ∀ s : Nat → Bool, bev s f = true → zle c (fval s ts) := fun s hs =>
  zleB_sound (sweep_given (fun x => zleB c x) hc hf h s hs)

/-- NO ASSIGNMENT SATISFIES THE RELATION: there are no definite values at all -/
theorem none_given {vs : List Nat} {f : BF} (hf : allV (fun i => memB i vs) f = true)
    (h : allS vs (fun _ => false) (fun s => !(bev s f)) = true) : ∀ s : Nat → Bool, bev s f = false := fun s => by
  cases allS_sound _ vs _ h s with
  | intro t ht =>
    have agree : ∀ i, memB i vs = true → s i = t i := fun i hi => (ht.2.1 i (memB_true vs hi)).symm
    rw [bev_congr agree f hf]
    exact not_true _ ht.1

end QZ22

#print axioms QZ22.bev_congr
#print axioms QZ22.sweep_given
#print axioms QZ22.bound_given
#print axioms QZ22.floor_given
#print axioms QZ22.none_given
