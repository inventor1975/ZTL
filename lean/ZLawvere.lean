import ZGround
/-! # ZLawvere — what makes a paradox: self-reference plus an operation with no fixed point. Zero axioms. (2026-12-14)

The curator (2026-12-14): «есть что-то в логике или мире, что создаёт парадокс … ускользает от меня парадоксальность»,
then «докажи». Lawvere's fixed-point theorem (1969; the uniform scheme of the liar, Russell, Cantor, Gödel and Turing
is Yanofsky 2003 — both from memory) names the two ingredients, and this module proves it and reads it in ZTL:

    lawvere               if every predicate A → B is expressed by some a ∈ A read against the others
                          (`e a x = h x`: self-reference that can say anything), then EVERY g : B → B has a fixed point
    cantor                contrapositive: one g with no fixed point, and no such self-reference exists
    ztl_table_no_fixed    ZTL's negation has no fixed point on T, F, Z (¬Z = F — unlike Kleene's ¬U = U)
    ztl_table_no_selfref  hence no language can express every ZTL predicate of its own sentences at the TABLE level:
                          the liar is exactly the h = ¬(x read against x) that breaks it
    bool_no_selfref       the same for classical values — Tarski's undefinability in Lawvere's form
    phase_neg_fixed       the judge's phase negation HAS a fixed point: ¬n = n (n: not determined)
    phase_neg_only_n      and it is the only one
    liar_lands_on_n       the liar's step leaves n where it is — the quarantine is that fixed point (ZGround)

WHAT IT SAYS. A paradox is not a fourth truth value hidden in the world; it is a LOOP (self-reference) closed by an
operation that cannot stop (no fixed point). ZTL's table keeps negation fixed-point-free (¬Z = F), so self-reference
cannot live at the table level — and it does not: Kripke-style grounding runs at the judge's level, on phases, where
negation does have a fixed point, `n`. That is why the quarantine exists and why it is N/Z and not F (`ZLiar`).
K3 puts the fixed point into the table itself (¬U = U); ZTL keeps the table two-valued above the atoms and puts the
fixed point one level up.

WHAT IT DOES NOT SAY: what, if anything, in the world corresponds to the loop. The curator's question stays open.
-/

namespace ZLawvere
open V

/-- **Lawvere's fixed-point theorem.** -/
theorem lawvere {A B : Type} (e : A → A → B) (surj : ∀ h : A → B, ∃ a, ∀ x, e a x = h x) (g : B → B) :
    ∃ b, g b = b := by
  obtain ⟨a, ha⟩ := surj (fun x => g (e x x))
  exact ⟨e a a, (ha a).symm⟩

/-- **Cantor's form**: an operation with no fixed point forbids full self-reference. -/
theorem cantor {A B : Type} (g : B → B) (hg : ∀ b, g b ≠ b) (e : A → A → B) :
    ¬ ∀ h : A → B, ∃ a, ∀ x, e a x = h x := by
  intro surj
  obtain ⟨b, hb⟩ := lawvere e surj g
  exact hg b hb

/-- ZTL's table negation has no fixed point. -/
theorem ztl_table_no_fixed : ∀ v : V, znot v ≠ v := by
  intro v; cases v <;> decide

/-- **No language expresses every ZTL predicate of its own sentences at the table level.** -/
theorem ztl_table_no_selfref {A : Type} (e : A → A → V) : ¬ ∀ h : A → V, ∃ a, ∀ x, e a x = h x :=
  cantor znot ztl_table_no_fixed e

/-- the witness: the predicate no sentence can express is the liar, "not (x read against x)" -/
theorem ztl_liar_witness {A : Type} (e : A → A → V) : ∀ a : A, ¬ ∀ x, e a x = znot (e x x) := by
  intro a h
  exact ztl_table_no_fixed (e a a) (h a).symm

/-- The same for classical values (Tarski's undefinability, Lawvere's form). -/
theorem bool_no_selfref {A : Type} (e : A → A → Bool) : ¬ ∀ h : A → Bool, ∃ a, ∀ x, e a x = h x :=
  cantor (fun b => !b) (fun b => by cases b <;> decide) e

/-- negation on the judge's phases -/
def phNeg : Ph → Ph
  | .t => .f
  | .f => .t
  | .n => .n

/-- **the judge's negation has a fixed point: the undetermined phase** -/
theorem phase_neg_fixed : phNeg .n = .n := rfl

/-- and it is the only one -/
theorem phase_neg_only_n : ∀ p : Ph, phNeg p = p → p = .n := by
  intro p; cases p <;> decide

/-- the liar's step on phases is this negation: it leaves n where it is (and swaps t, f) -/
theorem liar_lands_on_n :
    jumpS [.neg (.atom 0)] [.n] = [phNeg .n] ∧
    jumpS [.neg (.atom 0)] [.t] = [phNeg .t] ∧
    jumpS [.neg (.atom 0)] [.f] = [phNeg .f] := ⟨rfl, rfl, rfl⟩

end ZLawvere

#print axioms ZLawvere.lawvere
#print axioms ZLawvere.cantor
#print axioms ZLawvere.ztl_table_no_fixed
#print axioms ZLawvere.ztl_table_no_selfref
#print axioms ZLawvere.ztl_liar_witness
#print axioms ZLawvere.bool_no_selfref
#print axioms ZLawvere.phase_neg_fixed
#print axioms ZLawvere.phase_neg_only_n
#print axioms ZLawvere.liar_lands_on_n
