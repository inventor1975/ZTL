import ZGround
/-! # ZLiar — the liar is never true: not at the least fixed point, not at ANY fixed point. Zero axioms. (2026-12-14)

The curator (2026-12-14): «то, что он точно не истинен в ZTL — это факт. Стоит сказать.» This module says it as a
theorem, in Kripke's setting (1975, from memory: truth as a fixed point of the jump; the liar "paradoxical", the
truth-teller only "ungrounded").

SETTING (`ZGround`): a system of definitions `d`, the stable jump `jumpS` (a name is `t` when its definition is
classically true under every value of every undetermined atom it mentions — the EARNED phase), its fixed points
`jumpS d M = M`. The least one, `lfp`, already has `liar_lfp : lfp [¬L] = [n]` — but so does the truth-teller
(`truthteller_lfp`), so "not true at the least fixed point" does not tell them apart. Here:

    liar_fixed            the liar L := ¬L has exactly one fixed point, [n]
    liar_never_true       at every fixed point the liar is not t (never earned true)
    liar_never_false      … and not f: ZTL does not call it false either
    truthteller_true      the truth-teller L := L is t at the fixed point [t] …
    truthteller_false     … and f at [f]: its refusal is "underdetermined", the liar's is permanent
    strong_liar_false     L := ¬L ∧ L is f at every fixed point (forced FALSE, as the passport says)

WHY NOT "the liar has no readings, hence it is not EARNED": with no readings at all, "true in every reading" holds
VACUOUSLY — the liar would come out EARNED and REFUTED at once. The fixed-point form has no such hole: a fixed point
always exists (`kt_fixed`), and the liar's value there is computed, not quantified over an empty set.

WHAT THIS DOES NOT SAY: that the liar is false (it is not f at any fixed point either), nor what it "is" — the
curator's reading "the liar is our dirty parameter" is his hypothesis, unproved and not claimed here. "Not true" is
a statement ABOUT the liar at the judge's level, not a value OF the liar (Kripke's "ghost of the Tarski hierarchy").
-/

namespace V

/-- the liar: name 0 is defined as its own negation -/
def liarS : Sys := [.neg (.atom 0)]
/-- the truth-teller: name 0 is defined as itself -/
def tellerS : Sys := [.atom 0]
/-- the strong liar: name 0 is defined as ¬0 ∧ 0 -/
def strongS : Sys := [.conj (.neg (.atom 0)) (.atom 0)]

theorem liar_step_t : jumpS liarS [.t] = [.f] := rfl
theorem liar_step_f : jumpS liarS [.f] = [.t] := rfl
theorem liar_step_n : jumpS liarS [.n] = [.n] := rfl

/-- **the liar has exactly one fixed point, and there it is undetermined** -/
theorem liar_fixed : ∀ M : PVal, jumpS liarS M = M → M = [.n]
  | [], h => nomatch h
  | [.t], h => by rw [liar_step_t] at h; exact nomatch h
  | [.f], h => by rw [liar_step_f] at h; exact nomatch h
  | [.n], _ => rfl
  | _ :: _ :: _, h => nomatch (List.cons.inj h).2

/-- **the liar is never true**: at no fixed point of the jump is it earned true -/
theorem liar_never_true (M : PVal) (h : jumpS liarS M = M) : getP M 0 ≠ .t := by
  rw [liar_fixed M h]; intro e; exact nomatch e

/-- and never false: ZTL does not call it false either -/
theorem liar_never_false (M : PVal) (h : jumpS liarS M = M) : getP M 0 ≠ .f := by
  rw [liar_fixed M h]; intro e; exact nomatch e

/-- the truth-teller CAN be true … -/
theorem truthteller_true : jumpS tellerS [.t] = [.t] ∧ getP [.t] 0 = .t := ⟨rfl, rfl⟩
/-- … and can be false: its refusal is a missing choice, not a contradiction -/
theorem truthteller_false : jumpS tellerS [.f] = [.f] ∧ getP [.f] 0 = .f := ⟨rfl, rfl⟩

theorem strong_step_t : jumpS strongS [.t] = [.f] := rfl
theorem strong_step_f : jumpS strongS [.f] = [.f] := rfl
theorem strong_step_n : jumpS strongS [.n] = [.f] := rfl

/-- the strong liar is false at every fixed point -/
theorem strong_liar_false : ∀ M : PVal, jumpS strongS M = M → M = [.f]
  | [], h => nomatch h
  | [.t], h => by rw [strong_step_t] at h; exact nomatch h
  | [.f], _ => rfl
  | [.n], h => by rw [strong_step_n] at h; exact nomatch h
  | _ :: _ :: _, h => nomatch (List.cons.inj h).2

end V

#print axioms V.liar_step_t
#print axioms V.liar_step_f
#print axioms V.liar_step_n
#print axioms V.liar_fixed
#print axioms V.liar_never_true
#print axioms V.liar_never_false
#print axioms V.truthteller_true
#print axioms V.truthteller_false
#print axioms V.strong_step_t
#print axioms V.strong_step_f
#print axioms V.strong_step_n
#print axioms V.strong_liar_false
