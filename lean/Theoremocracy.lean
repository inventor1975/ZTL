/-!
# Theoremocracy — a theorem is not argued with; its premises are. Zero axioms.
(2026-12-04)

WHY. The curator: «теоремократия. От слова теорема. Что с теоремой не спорят. Это будет краеугольным камнем нашего
общения и общением всего мира. С теоремой не спорят.» The norm is a POSTULATE of how we talk; what is proved here is
its logical core, three propositional facts. The step from them to people is a reading, not a theorem.

WHAT IS PROVED.
  1. `no_refutation`: from P follows ¬¬P — a refutation of P, put beside P, gives False. So whoever holds a
     refutation of a proved P from their own assumptions has shown those assumptions, together with the refutation,
     inconsistent. (Lean does not tell a proof of P from any other ground for P: the theorem is about P being held.)
  2. `argue_the_premise`: from A → B follows ¬B → ¬A — whoever denies the conclusion must deny the premise. With
     several premises A₁ ∧ A₂ this gives ¬(A₁ ∧ A₂): the premises TAKEN TOGETHER, not a named one of them
     (intuitionistically ¬(A₁ ∧ A₂) does not give ¬A₁ ∨ ¬A₂).
  3. `premise_left_open`: no general rule takes an implication to its premise, nor to the denial of its premise —
     ¬ ∀ A B, (A → B) → A and ¬ ∀ A B, (A → B) → ¬A. On its own, A → B does not decide A; together with ¬B it does (2).

WHAT IS NOT PROVED, AND STAYS OPEN TO ARGUMENT: the premises; whether the formal statement says what its words say;
whether one accepts the checker and the foundation it runs on; whether the theorem applies to the case at hand.

All of it is intuitionistic: no excluded middle, no choice, no propext — `#print axioms` lists none.
The Agda twin: QZ `ZTL/Theoremocracy.agda`.
-/

namespace Theoremocracy

/-- 1. A refutation of a held statement gives False. -/
theorem no_refutation {P : Prop} (proof : P) : ¬¬P :=
  fun refutation => refutation proof

/-- 2. Whoever denies the conclusion of A → B must deny its premise. -/
theorem argue_the_premise {A B : Prop} (thm : A → B) : ¬B → ¬A :=
  fun notB a => notB (thm a)

/-- 3. No general rule takes an implication to its premise, or to the premise's denial. -/
theorem premise_left_open :
    (¬ ∀ A B : Prop, (A → B) → A) ∧ (¬ ∀ A B : Prop, (A → B) → ¬A) :=
  ⟨fun h => h False True (fun _ => trivial), fun h => h True True (fun _ => trivial) trivial⟩

end Theoremocracy

#print axioms Theoremocracy.no_refutation
#print axioms Theoremocracy.argue_the_premise
#print axioms Theoremocracy.premise_left_open
