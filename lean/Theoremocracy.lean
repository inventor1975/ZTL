/-!
# Theoremocracy — a theorem is not argued with; its premises are. Zero axioms.
(2026-12-04)

WHY. The curator: «теоремократия. От слова теорема. Что с теоремой не спорят. Это будет краеугольным камнем нашего
общения и общением всего мира. С теоремой не спорят.»

WHAT "NOT ARGUED WITH" MEANS, EXACTLY.
  1. A PROVED STATEMENT HAS NO REFUTATION (`no_refutation`): a refutation of P, put beside the proof of P, gives
     False. Whoever "refutes" a theorem from the same ground has shown that ground inconsistent — not the theorem
     wrong.
  2. A THEOREM A → B IS ARGUED WITH ONLY THROUGH ITS PREMISE (`argue_the_premise`): whoever denies B must deny A.
     The argument moves from the conclusion to the premise; it does not stay on the conclusion.
  3. THE ARGUMENT ENDS WHERE THE PREMISES ARE AGREED (`agree_on_premises`): two who both accept A — each on their
     own ground — both get B from the same theorem.
  4. THE THEOREM DOES NOT DECIDE ITS PREMISE (`premise_left_open`): an implication holds with its premise false
     and with its premise true, so from A → B alone neither A nor ¬A follows. Accepting a premise is a step of
     its own — a verification, in ZTL's words — and the theorem does not take it for anyone.

So two places stay open to argument, and only two: the premises (4), and whether the formal statement says what
its words say — the second is outside any proof and is not claimed here. Everything else is settled by the proof.

All of it is intuitionistic: no excluded middle, no choice, no propext — `#print axioms` lists none.
The Agda twin: QZ `ZTL/Theoremocracy.agda`.
-/

namespace Theoremocracy

/-- 1. A refutation of a proved statement gives False. -/
theorem no_refutation {P : Prop} (proof : P) : ¬¬P :=
  fun refutation => refutation proof

/-- 2. Whoever denies the conclusion of A → B must deny its premise. -/
theorem argue_the_premise {A B : Prop} (thm : A → B) : ¬B → ¬A :=
  fun notB a => notB (thm a)

/-- 3. Two who accept the premise, each on their own ground, both get the conclusion from the same theorem. -/
theorem agree_on_premises {A B : Prop} (thm : A → B) (first second : A) : B ∧ B :=
  ⟨thm first, thm second⟩

/-- 4. An implication holds with its premise false and with its premise true: it does not decide the premise. -/
theorem premise_left_open :
    ((False → True) ∧ ¬False) ∧ ((True → True) ∧ True) :=
  ⟨⟨fun _ => trivial, fun f => f⟩, ⟨fun _ => trivial, trivial⟩⟩

end Theoremocracy

#print axioms Theoremocracy.no_refutation
#print axioms Theoremocracy.argue_the_premise
#print axioms Theoremocracy.agree_on_premises
#print axioms Theoremocracy.premise_left_open
