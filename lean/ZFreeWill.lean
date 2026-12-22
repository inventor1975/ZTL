/-!
# ZFreeWill — the free will theorem in time: a rule must know who was first. Zero axioms.

The curator, 2026-12-22: when the universe has free will and you have it, "who showed it cannot be decided"; "our QZ judge is temporal".
Prediction frozen first: QZ `calib/free_will.PREDICTION.md`; the run of the QZ judge is `calib/free_will.py` there.

Two sides share a pair. The first is asked a LINE of the Mermin–Peres square (three questions), the second one CELL.
`Spin`: the answers of a line multiply to +1, in the last column to −1 (`true` is the answer −1). `Twin`: on a common cell they agree.

1. `no_rule`: no rule gives each side's answer from the past and its own choice alone, for all the choices.
2. `line_first`, `cell_first`: a rule exists in each order of time, the later side answering with a view of the earlier choice.
3. `rule_knows_who_was_first`: whatever rules are taken for the two orders, some answer differs between them;
   `no_stable_rule`: so no rule gives the same answers whoever was first.
4. `one_freedom_line`, `one_freedom_cell`: if the past fixes either choice, a rule without order exists.

ASSUMED, not proved here: Spin and Twin (quantum theory; the QZ judge checks them exactly); that no choice is fixed by the past.
"No rule" is not "will": nothing here says what the answer comes from.
KNOWN: Conway and Kochen 2006, 2009; the order of time: Gisin 2011. The square in place of their directions is standard too.
-/

namespace ZFreeWill

inductive T3 where
  | x | y | z

inductive Line where
  | row (r : T3)
  | col (c : T3)

structure Cell where
  r : T3
  c : T3

def on : Line → T3 → Cell
  | .row r, j => ⟨r, j⟩
  | .col c, j => ⟨j, c⟩

def xor : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def odd (f : T3 → Bool) : Bool := xor (xor (f .x) (f .y)) (f .z)

/-- The sign of a line: −1 only in the last column. -/
def minus : Line → Bool
  | .row _ => false
  | .col .x => false
  | .col .y => false
  | .col .z => true

/-! ## 1. No rule without a view of the other side -/

theorem count_twice : ∀ a b c d e f g h i : Bool,
    xor (xor (xor (xor a b) c) (xor (xor d e) f)) (xor (xor g h) i) =
    xor (xor (xor (xor a d) g) (xor (xor b e) h)) (xor (xor c f) i) := by decide

/-- No table of nine answers has all six signs. -/
theorem no_table (b : Cell → Bool) (h : ∀ l, odd (fun j => b (on l j)) = minus l) : False := by
  have e := count_twice (b ⟨.x, .x⟩) (b ⟨.x, .y⟩) (b ⟨.x, .z⟩) (b ⟨.y, .x⟩) (b ⟨.y, .y⟩) (b ⟨.y, .z⟩) (b ⟨.z, .x⟩) (b ⟨.z, .y⟩) (b ⟨.z, .z⟩)
  have r1 : xor (xor (b ⟨.x, .x⟩) (b ⟨.x, .y⟩)) (b ⟨.x, .z⟩) = false := h (.row .x)
  have r2 : xor (xor (b ⟨.y, .x⟩) (b ⟨.y, .y⟩)) (b ⟨.y, .z⟩) = false := h (.row .y)
  have r3 : xor (xor (b ⟨.z, .x⟩) (b ⟨.z, .y⟩)) (b ⟨.z, .z⟩) = false := h (.row .z)
  have c1 : xor (xor (b ⟨.x, .x⟩) (b ⟨.y, .x⟩)) (b ⟨.z, .x⟩) = false := h (.col .x)
  have c2 : xor (xor (b ⟨.x, .y⟩) (b ⟨.y, .y⟩)) (b ⟨.z, .y⟩) = false := h (.col .y)
  have c3 : xor (xor (b ⟨.x, .z⟩) (b ⟨.y, .z⟩)) (b ⟨.z, .z⟩) = true := h (.col .z)
  rw [r1, r2, r3, c1, c2, c3] at e
  exact Bool.noConfusion e

theorem odd_congr (f g : T3 → Bool) (h : ∀ j, f j = g j) : odd f = odd g := by
  show xor (xor (f .x) (f .y)) (f .z) = xor (xor (g .x) (g .y)) (g .z)
  rw [h .x, h .y, h .z]

/-- **The free will theorem, on the square.** `w` is a past. If at `w` every pair of choices can be made, no rule gives each side's
answer from the past and its own choice alone. -/
theorem no_rule {Past : Type} (a : Past → Line → T3 → Bool) (b : Past → Cell → Bool) (w : Past)
    (spin : ∀ l, odd (a w l) = minus l) (twin : ∀ l j, a w l j = b w (on l j)) : False :=
  no_table (b w) fun l => (odd_congr _ _ fun j => (twin l j).symm).trans (spin l)

/-! ## 2. A rule in each order of time -/

/-- Answers when both choices are in view: the line's three, the cell's one. -/
structure Rule where
  a : Line → Cell → T3 → Bool
  b : Line → Cell → Bool

def Spin (R : Rule) : Prop := ∀ l c, odd (R.a l c) = minus l
def Twin (R : Rule) : Prop := ∀ l j, R.a l (on l j) j = R.b l (on l j)

/-- The line is asked first: its answers do not see the cell. -/
def LineFirst (R : Rule) : Prop := ∀ l c c' j, R.a l c j = R.a l c' j
/-- The cell is asked first: its answer does not see the line. -/
def CellFirst (R : Rule) : Prop := ∀ l l' c, R.b l c = R.b l' c

def isZ : T3 → Bool
  | .x => false
  | .y => false
  | .z => true

def lineRule : Rule where
  a := fun l _ j => minus l && isZ j
  b := fun l c => minus l && isZ c.r

theorem line_first : LineFirst lineRule ∧ Spin lineRule ∧ Twin lineRule :=
  ⟨fun _ _ _ _ => rfl,
   fun l _ => match l with
    | .row _ => rfl | .col .x => rfl | .col .y => rfl | .col .z => rfl,
   fun l j => match l with
    | .row _ => rfl | .col .x => rfl | .col .y => rfl | .col .z => rfl⟩

/-- A place on the last column other than `r`. -/
def away : T3 → T3 → Bool
  | .x, .x => false
  | .x, .y => true
  | .x, .z => false
  | .y, .x => true
  | .y, .y => false
  | .y, .z => false
  | .z, .x => true
  | .z, .y => false
  | .z, .z => false

def cellRule : Rule where
  a := fun l c j => minus l && away c.r j
  b := fun _ _ => false

theorem cell_first : CellFirst cellRule ∧ Spin cellRule ∧ Twin cellRule :=
  ⟨fun _ _ _ => rfl,
   fun l c => match l, c with
    | .row _, _ => rfl | .col .x, _ => rfl | .col .y, _ => rfl
    | .col .z, ⟨.x, _⟩ => rfl | .col .z, ⟨.y, _⟩ => rfl | .col .z, ⟨.z, _⟩ => rfl,
   fun l j => match l, j with
    | .row _, _ => rfl | .col .x, _ => rfl | .col .y, _ => rfl
    | .col .z, .x => rfl | .col .z, .y => rfl | .col .z, .z => rfl⟩

/-! ## 3. The rule must know who was first -/

theorem search {p : T3 → Prop} {q : Prop} (h : ∀ t, p t ∨ q) : (∀ t, p t) ∨ q :=
  match h .x, h .y, h .z with
  | .inr k, _, _ => .inr k
  | .inl _, .inr k, _ => .inr k
  | .inl _, .inl _, .inr k => .inr k
  | .inl a, .inl b, .inl c => .inl fun | .x => a | .y => b | .z => c

theorem searchL {p : Line → Prop} {q : Prop} (h : ∀ l, p l ∨ q) : (∀ l, p l) ∨ q :=
  match search fun r => h (.row r), search fun c => h (.col c) with
  | .inr k, _ => .inr k
  | .inl _, .inr k => .inr k
  | .inl a, .inl b => .inl fun | .row r => a r | .col c => b c

theorem same_or_not : ∀ a b : Bool, a = b ∨ a ≠ b
  | true, true => .inl rfl
  | false, false => .inl rfl
  | true, false => .inr fun h => Bool.noConfusion h
  | false, true => .inr fun h => Bool.noConfusion h

/-- The two rules part at some pair of choices. -/
def Differ (R S : Rule) : Prop := (∃ l c j, R.a l c j ≠ S.a l c j) ∨ ∃ l c, R.b l c ≠ S.b l c

/-- **A rule must know who was first.** Take any rule for "the line is asked first" and any rule for "the cell is asked first", both
keeping Spin and Twin: at some pair of choices, found by search, they give different answers. -/
theorem rule_knows_who_was_first (R S : Rule) (hR : LineFirst R) (hS : CellFirst S) (spin : Spin R) (twin : Twin R) : Differ R S := by
  have hb : (∀ l j, R.b l (on l j) = S.b l (on l j)) ∨ Differ R S :=
    searchL fun l => search fun j => match same_or_not (R.b l (on l j)) (S.b l (on l j)) with
      | .inl e => .inl e
      | .inr n => .inr (.inr ⟨l, on l j, n⟩)
  match hb with
  | .inr d => exact d
  | .inl e =>
    refine (no_table (S.b (.row .x)) fun l => ?_).elim
    refine (odd_congr _ _ fun j => ?_).trans (spin l (on l .x))
    show S.b (.row .x) (on l j) = R.a l (on l .x) j
    rw [hS (.row .x) l (on l j), ← e l j, ← twin l j]
    exact hR l (on l j) (on l .x) j

/-- **No rule is stable.** One rule giving the same answers whoever was first, with Spin and Twin kept, is impossible. -/
theorem no_stable_rule (R : Rule) (hl : LineFirst R) (hc : CellFirst R) (spin : Spin R) (twin : Twin R) : False :=
  match rule_knows_who_was_first R R hl hc spin twin with
  | .inl ⟨_, _, _, n⟩ => n rfl
  | .inr ⟨_, _, n⟩ => n rfl

/-! ## 4. One freedom is not enough -/

/-- The past fixes the LINE: answers from each side's own choice alone are possible for every cell. -/
theorem one_freedom_cell (l : Line) : ∃ (a : Line → T3 → Bool) (b : Cell → Bool),
    (∀ k, odd (a k) = minus k) ∧ ∀ j, a l j = b (on l j) :=
  ⟨fun k j => minus k && isZ j, fun c => minus l && isZ c.r,
   fun k => match k with
    | .row _ => rfl | .col .x => rfl | .col .y => rfl | .col .z => rfl,
   fun j => match l with
    | .row _ => rfl | .col .x => rfl | .col .y => rfl | .col .z => rfl⟩

/-- The past fixes the CELL: the same, for every line through it. -/
theorem one_freedom_line (c : Cell) : ∃ (a : Line → T3 → Bool) (b : Cell → Bool),
    (∀ k, odd (a k) = minus k) ∧ ∀ l j, on l j = c → a l j = b c :=
  ⟨fun k j => minus k && away c.r j, fun _ => false,
   fun k => match k, c with
    | .row _, _ => rfl | .col .x, _ => rfl | .col .y, _ => rfl
    | .col .z, ⟨.x, _⟩ => rfl | .col .z, ⟨.y, _⟩ => rfl | .col .z, ⟨.z, _⟩ => rfl,
   fun l j h => by
    cases h
    exact match l, j with
    | .row _, _ => rfl | .col .x, _ => rfl | .col .y, _ => rfl
    | .col .z, .x => rfl | .col .z, .y => rfl | .col .z, .z => rfl⟩

end ZFreeWill

#print axioms ZFreeWill.no_table
#print axioms ZFreeWill.no_rule
#print axioms ZFreeWill.line_first
#print axioms ZFreeWill.cell_first
#print axioms ZFreeWill.rule_knows_who_was_first
#print axioms ZFreeWill.no_stable_rule
#print axioms ZFreeWill.one_freedom_cell
#print axioms ZFreeWill.one_freedom_line
