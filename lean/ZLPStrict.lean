import ZLP

/-!
# ZLPStrict — the strict case of "no point exists" (Farkas with a strict sign). Zero axioms.

DRAFT 2026-12-17 (Logic1; written with AI) for `znumjoint.py`: comparisons that share quantities are read
together, and a way they cannot fall is struck out by multipliers `y ≥ 0` that add the comparisons and the box's
bounds into a contradiction. Each row is written as a remainder `h ≥ 0` (a non-strict sign) or `h > 0` (a strict
one); the quantities cancel, so `Σ y·h` is one number `M` at every point.

* `M < 0`: `ZLP.infeasible_sound` already says no point meets every row.
* `M = 0` (more generally `M ≤ 0`) with a strict row among those used: THIS file. A point meeting every row would
  make the strict row's product `y·h` positive and every other product non-negative, so the sum would be
  positive - above `M`. `(a < b) ∧ (b < a)` is the smallest case: the two remainders add to 0, and 0 < 0 is the
  contradiction.

"Positive" is written `¬ le p zero`, so no new law and no decidability is needed; the conclusion is a negation.
The premise, said rather than hidden, is the same as in ZLP: that the rows' sum IS `M` at the point (`max_sound`) -
in `znumjoint.check` it is the cancellation of every quantity, checked in exact fractions.
-/

namespace ZLP

variable {α : Type}

/-- Non-negative products, one of them positive: the sum is positive (not ≤ 0). -/
theorem wsum_pos (R : ORing α) :
    ∀ (l : List (α × α)),
      (∀ yh, List.Mem yh l → R.le R.zero (R.mul yh.1 yh.2)) →
      (s : α × α) → List.Mem s l → ¬ R.le (R.mul s.1 s.2) R.zero →
      ¬ R.le (wsum R l) R.zero := by
  intro l
  induction l with
  | nil => intro _ s hs _; cases hs
  | cons yh rest ih =>
      intro hall s hs hpos hle
      cases hs with
      | head =>
          -- p + 0 ≤ p + r ≤ 0, so p ≤ 0
          have hr : R.le R.zero (wsum R rest) := by
            have : ∀ (r : List (α × α)), (∀ z, List.Mem z r → R.le R.zero (R.mul z.1 z.2)) → R.le R.zero (wsum R r) := by
              intro r
              induction r with
              | nil => intro _; exact R.le_refl _
              | cons z zs ihz =>
                  intro hz
                  have hp := hz z (List.Mem.head zs)
                  have hrest := ihz (fun w hw => hz w (List.Mem.tail z hw))
                  have s1 : R.le (R.add R.zero R.zero) (R.add (R.mul z.1 z.2) R.zero) := by
                    rw [R.add_comm R.zero R.zero, R.add_comm (R.mul z.1 z.2) R.zero]
                    exact R.add_le_add_left R.zero hp
                  have s2 : R.le (R.add (R.mul z.1 z.2) R.zero) (R.add (R.mul z.1 z.2) (wsum R zs)) :=
                    R.add_le_add_left _ hrest
                  rw [R.zero_add_zero] at s1
                  exact R.le_trans s1 s2
            exact this rest (fun z hz => hall z (List.Mem.tail _ hz))
          have h1 : R.le (R.add (R.mul yh.1 yh.2) R.zero) (R.add (R.mul yh.1 yh.2) (wsum R rest)) :=
            R.add_le_add_left _ hr
          rw [R.add_zero] at h1
          exact hpos (R.le_trans h1 hle)
      | tail _ hmem =>
          -- r = r + 0 ≤ r + q = q + r ≤ 0, so r ≤ 0 - against the induction hypothesis
          have hq : R.le R.zero (R.mul yh.1 yh.2) := hall yh (List.Mem.head rest)
          have h1 : R.le (R.add (wsum R rest) R.zero) (R.add (wsum R rest) (R.mul yh.1 yh.2)) :=
            R.add_le_add_left _ hq
          rw [R.add_zero, R.add_comm] at h1
          exact ih (fun z hz => hall z (List.Mem.tail _ hz)) s hmem hpos (R.le_trans h1 hle)

/-- NO POINT EXISTS, THE STRICT CASE. The rows' sum is at most `M` at the point (`max_sound`), `M ≤ 0`, and a row
`s` used is strict: at a point meeting every row its product is positive. Then the point does not meet every row.
Written with the products themselves: `good` says every product is non-negative and the strict one positive -
what "the point meets every row, with multipliers ≥ 0 and a positive one on the strict row" gives. -/
theorem infeasible_strict_sound (R : ORing α) (M : α) (l : List (α × α)) (s : α × α) (hs : List.Mem s l)
    (max_sound : R.le (wsum R l) M) (hM : R.le M R.zero) :
    ¬ ((∀ yh, List.Mem yh l → R.le R.zero (R.mul yh.1 yh.2)) ∧ ¬ R.le (R.mul s.1 s.2) R.zero) :=
  fun good => wsum_pos R l good.1 s hs good.2 (R.le_trans max_sound hM)

end ZLP

#print axioms ZLP.wsum_pos
#print axioms ZLP.infeasible_strict_sound
