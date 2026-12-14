import ZLiar
import ZOne
import ZLawvere
/-! # ZLiarDirty — the liar is a dirty parameter in the judge's register, not the value Z in the table. Zero axioms.
(2026-12-14)

The curator (2026-12-14), after `ZLiar`: «моя гипотеза, что лжец — это грязный параметр … оформи теоремой».
The canon (25.10): "Z is a dirty parameter: not ours, its owner may change it between two reads, so each occurrence is
read on its own; verification cleans it — replaces it with a checked value."

THE DEFINITION, in the judge's register (`ZGround`: phases t / f / n, the step `jumpS`, its fixed points). A name of a
system of definitions is DIRTY when
    (1) every clean reading is overturned at the next read: from t the step gives not-t, from f not-f
        ("its owner may change it between two reads");
    (2) no fixed point cleans it: at every fixed point its phase is n ("verification" never replaces it by a value).

    liar_dirty            the liar L := ¬L is dirty
    teller_not_dirty      the truth-teller L := L is not: its clean readings stand (t stays t)
    strong_not_dirty      the strong liar L := ¬L ∧ L is not: f stays f, and every fixed point is f
    liar_reads_both       from either clean start the liar's two reads are one "true" and one "false"
    liar_reads_are_Z      the only table value whose readings (`subs`) contain both of the liar's reads is Z
                          (`ZOne.flip_needs_dirty`), and Z's readings are exactly those
    liar_not_Z_in_table   but in the TABLE the liar equation L = ¬L is not solved by Z: ¬Z = F ≠ Z
                          (`ZLawvere.ztl_table_no_fixed`) — the hypothesis holds one level up, not in the table

WHAT IT SAYS: the curator's hypothesis, made exact, is a theorem: the liar behaves in the judge's register exactly as
the canon says a dirty parameter behaves — every reading is overturned at the next read, and no fixed point cleans
it — and its readings are Z's readings. WHAT IT DOES NOT SAY: that the liar IS the table value Z (refuted above), or
that "dirty in the judge's register" captures everything the word "dirty" means in prose; the definition is ours,
chosen to follow the canon's two clauses, and another reading of the canon could be formalised differently.
-/

namespace ZLiarDirty
open V

/-- **dirty in the judge's register** (name 0 of a one-name system) -/
def Dirty (d : Sys) : Prop :=
  (getP (jumpS d [.t]) 0 ≠ .t ∧ getP (jumpS d [.f]) 0 ≠ .f) ∧
  (∀ M : PVal, jumpS d M = M → getP M 0 = .n)

/-- **the liar is a dirty parameter in the judge's register** -/
theorem liar_dirty : Dirty liarS := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro M h
  rw [liar_fixed M h]; rfl

/-- the truth-teller is not: its clean reading t stands -/
theorem teller_not_dirty : ¬ Dirty tellerS := by
  intro h; exact h.1.1 (by decide)

/-- the strong liar is not: f stands, and the fixed point [f] is clean -/
theorem strong_not_dirty : ¬ Dirty strongS := by
  intro h; exact h.1.2 (by decide)

/-- a phase as the classical reads it carries -/
def rdP : Ph → List Bool
  | .t => [true]
  | .f => [false]
  | .n => []

/-- two reads of name 0: the clean start, then what the step makes of it -/
def reads (d : Sys) (p : Ph) : List Bool := rdP p ++ rdP (getP (jumpS d [p]) 0)

/-- from either clean start the liar's two reads are one "true" and one "false" -/
theorem liar_reads_both : reads liarS .t = [true, false] ∧ reads liarS .f = [false, true] := by decide

/-- **the liar's readings are Z's readings**: Z is the only table value whose readings contain both of the liar's
reads, and Z's readings are exactly them -/
theorem liar_reads_are_Z :
    (∀ x : V, (subs x).contains true = true → (subs x).contains false = true → x = Z) ∧
    (∀ a : Bool, (subs Z).contains a = (reads liarS .t).contains a) := by
  refine ⟨fun x h1 h2 => ZOne.flip_needs_dirty x true h1 h2, by decide⟩

/-- **but not in the table**: Z does not solve the liar equation L = ¬L there (¬Z = F) -/
theorem liar_not_Z_in_table : znot Z ≠ Z := ZLawvere.ztl_table_no_fixed Z

end ZLiarDirty

#print axioms ZLiarDirty.liar_dirty
#print axioms ZLiarDirty.teller_not_dirty
#print axioms ZLiarDirty.strong_not_dirty
#print axioms ZLiarDirty.liar_reads_both
#print axioms ZLiarDirty.liar_reads_are_Z
#print axioms ZLiarDirty.liar_not_Z_in_table
