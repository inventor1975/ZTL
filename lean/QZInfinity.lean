/-!
# QZInfinity — what the quantum model says about infinity. Zero axioms.

Written 2026-12-15 at the curator's request («Да и а и б»): ZTL reads infinity as potential only; can the quantum
model say more? It cannot show that a completed infinity exists. What it can show is sharper: some quantum laws
have NO finite model, and every finite cut breaks them at one place only, its edge. Both halves are statements about
every finite n, so they stay inside potential infinity.

PART A — Heisenberg has no finite model (the trace argument).
* `trace_swap`: tr(AB) = tr(BA) for n×n matrices.
* `no_finite_commutator`: if a sum of products ΣAₖBₖ equals the swapped sum ΣBₖAₖ plus c on every diagonal entry
  of an n×n matrix (n ≥ 1), then c = 0.
* `heisenberg_int`: no n×n integer matrices X, P with XP − PX = c·1, c ≠ 0 — only the diagonal is even used.
* `heisenberg_no_finite`: no n×n Gaussian-integer matrices X, P with XP − PX = iħ·1, ħ ≠ 0 — only the diagonal of
  the imaginary part is used; X and P need not be Hermitian.
PART A′ — where a finite cut breaks (the Weyl pair x, d/dx, i.e. X = x, P = −iħ d/dx).
* `weyl_exact`: on coefficient sequences, D(Xv) = X(Dv) + v at every index — the law holds exactly with no edge.
* `weyl_cut_inside`, `weyl_cut_edge`: cut to n levels, the law holds at every index below n − 1; at the last index
  D X gives 0 and X D gives n − 1 times the coefficient. The whole debt the trace forces is paid at the edge.
PART B — Hilbert's hotel (the shift).
* `hotel_back_up`, `hotel_up_back_zero`, `hotel_up_back_pos`: on sequences, moving every guest one room up and then
  back changes nothing (S†S = 1); back then up frees room 0 (SS† ≠ 1).
* `hotel_cut_inside`, `hotel_cut_edge`: cut to n rooms, up then back is the identity except at the last room,
  whose guest is lost.
* `finite_hotel`: in n rooms, a move that sends different guests to different rooms leaves no room free
  (pigeonhole). So the hotel trick needs infinitely many rooms; `infinite_hotel` shows it on ℕ.

HONEST BOUNDARIES.
* Everything is in ℕ. An integer matrix is written as pos − neg, a Gaussian one as re + i·im; the equation
  "XP − PX = c·1" is stated with the negative terms moved across the equals sign (`ZMat`, `GMat`, `comPairsZ`,
  `comPairsG`). That rewriting is algebra done by hand, not checked here: Lean's own `Int` lemmas carry `propext`
  (measured: `Int.add_comm`, `Int.mul_comm`), so this module stays in ℕ.
* The theorems are about every finite n. Whether nature's state space is in fact infinite-dimensional is physics,
  not logic, and stays open.
-/

namespace QZInfinity

/-! ## 0. Finite sums over ℕ -/

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr (n : Nat) (f g : Nat → Nat) : (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g := by
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    show sumTo m f + f m = sumTo m g + g m
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem add4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show sumTo m (fun i => f i + g i) + (f m + g m) = sumTo m f + f m + (sumTo m g + g m)
    rw [ih, add4]

theorem sumTo_zeros (m : Nat) : sumTo m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => show sumTo k (fun _ => 0) + 0 = 0; rw [ih]

theorem sumTo_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumTo n (fun i => sumTo m (fun k => f i k)) = sumTo m (fun k => sumTo n (fun i => f i k)) := by
  induction n with
  | zero => exact (sumTo_zeros m).symm
  | succ n ih =>
    show sumTo n (fun i => sumTo m (fun k => f i k)) + sumTo m (fun k => f n k)
      = sumTo m (fun k => sumTo n (fun i => f i k) + f n k)
    rw [ih]
    exact (sumTo_add m (fun k => sumTo n (fun i => f i k)) (fun k => f n k)).symm

/-! ## A. The trace argument -/

abbrev Mat := Nat → Nat → Nat

/-- the n×n product -/
def mmul (n : Nat) (A B : Mat) : Mat := fun i j => sumTo n (fun k => A i k * B k j)

/-- the n×n trace -/
def tr (n : Nat) (A : Mat) : Nat := sumTo n (fun i => A i i)

theorem trace_swap (n : Nat) (A B : Mat) : tr n (mmul n A B) = tr n (mmul n B A) := by
  show sumTo n (fun i => sumTo n (fun k => A i k * B k i)) = sumTo n (fun i => sumTo n (fun k => B i k * A k i))
  refine (sumTo_swap n n (fun i k => A i k * B k i)).trans ?_
  apply sumTo_congr
  intro k _
  apply sumTo_congr
  intro i _
  exact Nat.mul_comm _ _

/-- Σ AₖBₖ over a list of pairs -/
def comL (n : Nat) : List (Mat × Mat) → Mat
  | [] => fun _ _ => 0
  | p :: ps => fun i j => mmul n p.1 p.2 i j + comL n ps i j

/-- Σ BₖAₖ over the same list -/
def comR (n : Nat) : List (Mat × Mat) → Mat
  | [] => fun _ _ => 0
  | p :: ps => fun i j => mmul n p.2 p.1 i j + comR n ps i j

theorem tr_add (n : Nat) (A B : Mat) : tr n (fun i j => A i j + B i j) = tr n A + tr n B :=
  sumTo_add n (fun i => A i i) (fun i => B i i)

theorem tr_com (n : Nat) (ps : List (Mat × Mat)) : tr n (comL n ps) = tr n (comR n ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show tr n (fun i j => mmul n p.1 p.2 i j + comL n ps i j) = tr n (fun i j => mmul n p.2 p.1 i j + comR n ps i j)
    rw [tr_add n (mmul n p.1 p.2) (comL n ps), tr_add n (mmul n p.2 p.1) (comR n ps), trace_swap n p.1 p.2, ih]

theorem tr_diag (n : Nat) (L R : Mat) (c : Nat) (h : ∀ i, i < n → L i i = R i i + c) :
    tr n L = tr n R + sumTo n (fun _ => c) :=
  (sumTo_congr n (fun i => L i i) (fun i => R i i + c) h).trans (sumTo_add n (fun i => R i i) (fun _ => c))

theorem eq_add_self : ∀ a s : Nat, a = a + s → s = 0
  | 0, s, h => (h.trans (Nat.zero_add s)).symm
  | a + 1, s, h => eq_add_self a s (Nat.succ.inj (h.trans (Nat.succ_add a s)))

theorem const_sum_zero (m c : Nat) (h : sumTo (m + 1) (fun _ => c) = 0) : c = 0 := by
  cases c with
  | zero => rfl
  | succ k => exact Nat.noConfusion h

/-- THE TRACE THEOREM. A sum of products and the same sum with every product swapped cannot differ by c ≠ 0 on the
diagonal of an n×n matrix, n ≥ 1. -/
theorem no_finite_commutator (n : Nat) (hn : 0 < n) (ps : List (Mat × Mat)) (c : Nat)
    (h : ∀ i, i < n → comL n ps i i = comR n ps i i + c) : c = 0 := by
  have h1 := tr_diag n (comL n ps) (comR n ps) c h
  rw [tr_com] at h1
  have h2 := eq_add_self _ _ h1
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => exact const_sum_zero m c h2

/-- an integer matrix as pos − neg -/
structure ZMat where
  pos : Mat
  neg : Mat

/-- XP − PX = (comL of these pairs) − (comR of these pairs): the four products of (X⁺ − X⁻)(P⁺ − P⁻) and of
(P⁺ − P⁻)(X⁺ − X⁻), each placed on the side where its sign is positive. -/
def comPairsZ (X P : ZMat) : List (Mat × Mat) :=
  [(X.pos, P.pos), (X.neg, P.neg), (P.pos, X.neg), (P.neg, X.pos)]

/-- HEISENBERG OVER ℤ HAS NO FINITE MODEL: no n×n integer X, P (n ≥ 1) with XP − PX = c on the diagonal, c ≠ 0.
(A negative c is the same statement with X and P exchanged.) -/
theorem heisenberg_int (n : Nat) (hn : 0 < n) (X P : ZMat) (c : Nat)
    (h : ∀ i, i < n → comL n (comPairsZ X P) i i = comR n (comPairsZ X P) i i + c) : c = 0 :=
  no_finite_commutator n hn _ c h

/-- a Gaussian-integer matrix as re + i·im -/
structure GMat where
  re : ZMat
  im : ZMat

/-- Im(XP − PX) = Xre·Pim + Xim·Pre − Pre·Xim − Pim·Xre, each integer product split into its two signs; the
positive half is comL of these pairs, the negative half is comR of them. -/
def comPairsG (X P : GMat) : List (Mat × Mat) :=
  [(X.re.pos, P.im.pos), (X.re.neg, P.im.neg), (X.im.pos, P.re.pos), (X.im.neg, P.re.neg),
   (P.re.pos, X.im.neg), (P.re.neg, X.im.pos), (P.im.pos, X.re.neg), (P.im.neg, X.re.pos)]

/-- HEISENBERG [X, P] = iħ HAS NO FINITE MODEL: for n ≥ 1 no n×n Gaussian-integer X, P make the diagonal of the
imaginary part of XP − PX equal to ħ ≠ 0. Hermiticity, the real part and the off-diagonal entries are not used. -/
theorem heisenberg_no_finite (n : Nat) (hn : 0 < n) (X P : GMat) (hbar : Nat)
    (h : ∀ i, i < n → comL n (comPairsG X P) i i = comR n (comPairsG X P) i i + hbar) : hbar = 0 :=
  no_finite_commutator n hn _ hbar h

/-- the hypothesis is not empty in shape: with ħ = 0 the zero matrices satisfy it -/
theorem heisenberg_zero_ok (n : Nat) :
    ∀ i, i < n → comL n (comPairsG ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, ⟨fun _ _ => 0, fun _ _ => 0⟩⟩
                                   ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, ⟨fun _ _ => 0, fun _ _ => 0⟩⟩) i i
      = comR n (comPairsG ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, ⟨fun _ _ => 0, fun _ _ => 0⟩⟩
                          ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, ⟨fun _ _ => 0, fun _ _ => 0⟩⟩) i i + 0 :=
  fun _ _ => rfl

/-! ## A′. Where a finite cut breaks: the Weyl pair x and d/dx -/

/-- multiplication by x on coefficient sequences (also: every guest one room up) -/
def up (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => v k

/-- d/dx on coefficient sequences -/
def down (v : Nat → Nat) : Nat → Nat := fun k => (k + 1) * v (k + 1)

/-- THE LAW HOLDS EXACTLY WITHOUT A CUT: (d/dx)(x v) = x (d/dx v) + v at every index. -/
theorem weyl_exact (v : Nat → Nat) (k : Nat) : down (up v) k = up (down v) k + v k := by
  cases k with
  | zero => show (0 + 1) * v 0 = 0 + v 0; rw [Nat.zero_add, Nat.one_mul, Nat.zero_add]
  | succ j =>
    show (j + 1 + 1) * v (j + 1) = (j + 1) * v (j + 1) + v (j + 1)
    exact Nat.succ_mul (j + 1) (v (j + 1))

/-- keep the first n levels -/
def cut (n : Nat) (v : Nat → Nat) : Nat → Nat := fun k => if k < n then v k else 0

def upC (n : Nat) (v : Nat → Nat) : Nat → Nat := cut n (up (cut n v))
def downC (n : Nat) (v : Nat → Nat) : Nat → Nat := cut n (down (cut n v))

theorem cut_lt (n : Nat) (v : Nat → Nat) (k : Nat) (h : k < n) : cut n v k = v k := if_pos h
theorem cut_ge (n : Nat) (v : Nat → Nat) (k : Nat) (h : ¬ k < n) : cut n v k = 0 := if_neg h

/-- INSIDE THE CUT THE LAW HOLDS: below the last level, D X v = X D v + v. -/
theorem weyl_cut_inside (n : Nat) (v : Nat → Nat) (k : Nat) (hk : k + 1 < n) :
    downC n (upC n v) k = upC n (downC n v) k + v k := by
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  have lhs : downC n (upC n v) k = (k + 1) * v k := by
    show cut n (down (cut n (upC n v))) k = _
    rw [cut_lt n _ k hk0]
    show (k + 1) * cut n (upC n v) (k + 1) = _
    rw [cut_lt n _ (k + 1) hk]
    show (k + 1) * cut n (up (cut n v)) (k + 1) = _
    rw [cut_lt n _ (k + 1) hk]
    show (k + 1) * cut n v k = _
    rw [cut_lt n v k hk0]
  have rhs : upC n (downC n v) k = k * v k := by
    show cut n (up (cut n (downC n v))) k = _
    rw [cut_lt n _ k hk0]
    cases k with
    | zero => show 0 = 0 * v 0; rw [Nat.zero_mul]
    | succ j =>
      show cut n (downC n v) j = (j + 1) * v (j + 1)
      have hj : j < n := Nat.lt_of_succ_lt hk0
      rw [cut_lt n _ j hj]
      show cut n (down (cut n v)) j = _
      rw [cut_lt n _ j hj]
      show (j + 1) * cut n v (j + 1) = _
      rw [cut_lt n v (j + 1) hk0]
  rw [lhs, rhs]
  exact Nat.succ_mul k (v k)

/-- AT THE EDGE THE LAW BREAKS, AND THE WHOLE BILL IS THERE: at the last level n of a cut to n + 1 levels,
D X v gives 0 while X D v gives n · v n. (The law asks for D X v = X D v + v; the edge is short by (n + 1) · v n,
which is exactly what the trace theorem forces: n levels with +1 and one with −n sum to zero.) -/
theorem weyl_cut_edge (n : Nat) (v : Nat → Nat) :
    downC (n + 1) (upC (n + 1) v) n = 0 ∧ upC (n + 1) (downC (n + 1) v) n = n * v n := by
  have hn : n < n + 1 := Nat.lt_succ_self n
  constructor
  · show cut (n + 1) (down (cut (n + 1) (upC (n + 1) v))) n = 0
    rw [cut_lt _ _ n hn]
    show (n + 1) * cut (n + 1) (upC (n + 1) v) (n + 1) = 0
    rw [cut_ge _ _ (n + 1) (Nat.lt_irrefl _)]
    exact Nat.mul_zero _
  · show cut (n + 1) (up (cut (n + 1) (downC (n + 1) v))) n = _
    rw [cut_lt _ _ n hn]
    cases n with
    | zero => show 0 = 0 * v 0; rw [Nat.zero_mul]
    | succ j =>
      have hj : j < j + 1 + 1 := Nat.lt_succ_of_lt (Nat.lt_succ_self j)
      show cut (j + 1 + 1) (downC (j + 1 + 1) v) j = (j + 1) * v (j + 1)
      rw [cut_lt _ _ j hj]
      show cut (j + 1 + 1) (down (cut (j + 1 + 1) v)) j = _
      rw [cut_lt _ _ j hj]
      show (j + 1) * cut (j + 1 + 1) v (j + 1) = _
      rw [cut_lt _ v (j + 1) hn]

/-- the cut-off identity in its plain instance: one level, v = 1 everywhere — D X gives 0, X D gives 0, the law asks
for 1 -/
theorem weyl_one_level : downC 1 (upC 1 (fun _ => 1)) 0 = 0 ∧ upC 1 (downC 1 (fun _ => 1)) 0 = 0 := ⟨rfl, rfl⟩

/-! ## B. Hilbert's hotel -/

/-- every guest one room back (the adjoint of `up`) -/
def back (v : Nat → Nat) : Nat → Nat := fun k => v (k + 1)

/-- S†S = 1: up, then back, changes nothing — nobody is evicted. -/
theorem hotel_back_up (v : Nat → Nat) (k : Nat) : back (up v) k = v k := rfl

/-- SS† ≠ 1: back, then up, empties room 0 ... -/
theorem hotel_up_back_zero (v : Nat → Nat) : up (back v) 0 = 0 := rfl

/-- ... and leaves every other room as it was. -/
theorem hotel_up_back_pos (v : Nat → Nat) (k : Nat) : up (back v) (k + 1) = v (k + 1) := rfl

def backC (n : Nat) (v : Nat → Nat) : Nat → Nat := cut n (back (cut n v))

/-- IN n ROOMS, up then back is the identity below the last room ... -/
theorem hotel_cut_inside (n : Nat) (v : Nat → Nat) (k : Nat) (hk : k + 1 < n) :
    backC n (upC n v) k = v k := by
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  show cut n (back (cut n (upC n v))) k = _
  rw [cut_lt _ _ k hk0]
  show cut n (upC n v) (k + 1) = _
  rw [cut_lt _ _ (k + 1) hk]
  show cut n (up (cut n v)) (k + 1) = _
  rw [cut_lt _ _ (k + 1) hk]
  show cut n v k = _
  rw [cut_lt _ v k hk0]

/-- ... and at the last room the guest is lost. -/
theorem hotel_cut_edge (n : Nat) (v : Nat → Nat) : backC (n + 1) (upC (n + 1) v) n = 0 := by
  show cut (n + 1) (back (cut (n + 1) (upC (n + 1) v))) n = 0
  rw [cut_lt _ _ n (Nat.lt_succ_self n)]
  show cut (n + 1) (upC (n + 1) v) (n + 1) = 0
  exact cut_ge _ _ (n + 1) (Nat.lt_irrefl _)

/-- THE INFINITE HOTEL: on ℕ, "one room up" sends different guests to different rooms and leaves room 0 free. -/
theorem infinite_hotel : (∀ i j : Nat, i + 1 = j + 1 → i = j) ∧ (∀ i : Nat, i + 1 ≠ 0) :=
  ⟨fun _ _ h => Nat.succ.inj h, fun _ h => Nat.noConfusion h⟩

/-- THE FINITE HOTEL HAS NO FREE ROOM (pigeonhole): if a move sends the n guests to rooms below n and different
guests to different rooms, every room below n is taken. -/
theorem finite_hotel : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → ∀ r, r < n → ∃ i, i < n ∧ f i = r := by
  intro n
  induction n with
  | zero => intro _ _ _ r hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
    intro f hmap hinj r hr
    have hn : n < n + 1 := Nat.lt_succ_self n
    -- m: the room of the last guest; it is n, or below n
    have hm : f n < n + 1 := hmap n hn
    -- no guest below n is in room n unless the last guest is elsewhere
    have below : ∀ i, i < n → f i = n → f n < n := by
      intro i hi hfi
      refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) ?_
      intro hfn
      exact Nat.lt_irrefl n (hinj i n (Nat.lt_succ_of_lt hi) hn (hfi.trans hfn.symm) ▸ hi)
    -- g: the first n guests, with whoever is in room n moved to the last guest's room
    let g : Nat → Nat := fun i => if f i = n then f n else f i
    have gmap : ∀ i, i < n → g i < n := by
      intro i hi
      cases Nat.decEq (f i) n with
      | isTrue h => show (if f i = n then f n else f i) < n; rw [if_pos h]; exact below i hi h
      | isFalse h =>
        show (if f i = n then f n else f i) < n; rw [if_neg h]
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hmap i (Nat.lt_succ_of_lt hi))) h
    have ginj : ∀ i j, i < n → j < n → g i = g j → i = j := by
      intro i j hi hj hg
      have hi' := Nat.lt_succ_of_lt hi
      have hj' := Nat.lt_succ_of_lt hj
      cases Nat.decEq (f i) n with
      | isTrue h1 =>
        cases Nat.decEq (f j) n with
        | isTrue h2 => exact hinj i j hi' hj' (h1.trans h2.symm)
        | isFalse h2 =>
          have e : f n = f j := by
            have := hg; simp only [g, if_pos h1, if_neg h2] at this; exact this
          exact absurd ((hinj n j hn hj' e) ▸ hj) (Nat.lt_irrefl n)
      | isFalse h1 =>
        cases Nat.decEq (f j) n with
        | isTrue h2 =>
          have e : f i = f n := by
            have := hg; simp only [g, if_neg h1, if_pos h2] at this; exact this
          exact absurd ((hinj i n hi' hn e) ▸ hi) (Nat.lt_irrefl n)
        | isFalse h2 =>
          have e : f i = f j := by
            have := hg; simp only [g, if_neg h1, if_neg h2] at this; exact this
          exact hinj i j hi' hj' e
    have gsurj := ih g gmap ginj
    cases Nat.lt_or_ge r n with
    | inl hrn =>
      obtain ⟨i, hi, hgi⟩ := gsurj r hrn
      cases Nat.decEq (f i) n with
      | isTrue h =>
        refine ⟨n, hn, ?_⟩
        have : g i = f n := if_pos h
        exact this.symm.trans hgi
      | isFalse h =>
        refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
        have : g i = f i := if_neg h
        exact this.symm.trans hgi
    | inr hrn =>
      have hr' : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) hrn
      cases Nat.decEq (f n) n with
      | isTrue h => exact ⟨n, hn, h.trans hr'.symm⟩
      | isFalse h =>
        have hfn : f n < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) h
        obtain ⟨i, hi, hgi⟩ := gsurj (f n) hfn
        cases Nat.decEq (f i) n with
        | isTrue h2 => exact ⟨i, Nat.lt_succ_of_lt hi, h2.trans hr'.symm⟩
        | isFalse h2 =>
          have : g i = f i := if_neg h2
          exact absurd ((hinj i n (Nat.lt_succ_of_lt hi) hn (this.symm.trans hgi)) ▸ hi) (Nat.lt_irrefl n)

/-- THE CONTRAST IN ONE LINE: on n rooms no move keeps every guest and frees a room; on ℕ "one room up" does. -/
theorem hotel_needs_infinity (n : Nat) (f : Nat → Nat) (hmap : ∀ i, i < n → f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) : ¬ ∃ r, r < n ∧ ∀ i, i < n → f i ≠ r := by
  intro ⟨r, hr, hfree⟩
  obtain ⟨i, hi, hfi⟩ := finite_hotel n f hmap hinj r hr
  exact hfree i hi hfi

end QZInfinity

#print axioms QZInfinity.sumTo_congr
#print axioms QZInfinity.add4
#print axioms QZInfinity.sumTo_add
#print axioms QZInfinity.sumTo_zeros
#print axioms QZInfinity.sumTo_swap
#print axioms QZInfinity.trace_swap
#print axioms QZInfinity.tr_add
#print axioms QZInfinity.tr_com
#print axioms QZInfinity.tr_diag
#print axioms QZInfinity.eq_add_self
#print axioms QZInfinity.const_sum_zero
#print axioms QZInfinity.no_finite_commutator
#print axioms QZInfinity.heisenberg_int
#print axioms QZInfinity.heisenberg_no_finite
#print axioms QZInfinity.heisenberg_zero_ok
#print axioms QZInfinity.weyl_exact
#print axioms QZInfinity.cut_lt
#print axioms QZInfinity.cut_ge
#print axioms QZInfinity.weyl_cut_inside
#print axioms QZInfinity.weyl_cut_edge
#print axioms QZInfinity.weyl_one_level
#print axioms QZInfinity.hotel_back_up
#print axioms QZInfinity.hotel_up_back_zero
#print axioms QZInfinity.hotel_up_back_pos
#print axioms QZInfinity.hotel_cut_inside
#print axioms QZInfinity.hotel_cut_edge
#print axioms QZInfinity.infinite_hotel
#print axioms QZInfinity.finite_hotel
#print axioms QZInfinity.hotel_needs_infinity
