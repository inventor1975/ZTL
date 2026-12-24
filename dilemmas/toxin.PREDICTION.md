# Kavka's toxin puzzle — the laying and the prediction, written BEFORE the judge is run (2026-12-24, Logik2)

**The puzzle** (G. Kavka, "The Toxin Puzzle", Analysis 43 (1983) 33-36; the statement checked today against Wikipedia and
SEP "Dynamic Choice", read by a reader agent). A billionaire pays you a million tomorrow morning if at midnight tonight you
INTEND to drink a toxin tomorrow afternoon. The toxin makes you ill for a day and does no lasting harm. You need not drink
to get the money: it is in your account hours before. No side bets, no hypnotist. The argument: tomorrow there is no reason
to drink; you know that now; so you cannot intend; so no money. The literature is divided (Kavka, Bratman against
Gauthier, McClennen: the resolute agent drinks).

**The laying, in words.** Three names: `I` = "at midnight I intend to drink", `D` = "tomorrow afternoon I drink",
`M` = "I get the money". The offer itself is `M := I`. What differs between the sides is the GROUND of `I` and of `D`:

- R1, act by act. `D := gain` where `gain` = "drinking brings me something when the time comes", refuted (the money is
  already settled). `I := D`: one can intend only what one expects to do.
- R2, resolute. `D := I`: what was planned is done. `I := D` as before. Two names defined through each other.
- R3, intention for the reward, no link to the act. `I := pays` where `pays` = "intending pays a million", verified.
  `D := gain`, refuted.
- R4, one act read twice. `D` is dirty: at midnight nobody can check what I do tomorrow. `I := D`.
- R5, a disposition nobody has checked. `keeps` = "I am one who carries out plans", dirty. `D := I & keeps`, `I := D`.
- R6, the commitment as a choice. `commit` = "I bind myself", dirty and marked as a choice, not a fact. `I := commit`, `D := I`.

**Prediction.**
- P1. R1: every name is GROUNDED false; the claim `~M` is EARNED. (Kavka's conclusion, with no paradox in it.)
- P2. R2: the passport calls {D, I} UNDERDETERMINED, 2 classical models, oscillation period 1, refusal until stipulation.
- P3. R2: the claim `M` is OPEN (verdict Z).
- P4. R2: the claim `M <-> D` is EARNED IF STABLE, not EARNED.
- P5. R3: the claim `I & ~D` is EARNED, and the link `I -> D` is refused with the disposition REFUTED.
- P6. R4: the claim `I -> D` is EARNED IF STABLE: true in classical logic, not earned while `D` is dirty. Read in words:
  the offer pays exactly the one whose `D` is the same at the midnight reading and at the afternoon one.
- P7. R5: `keeps` is an INPUT, {D, I} is DOWNSTREAM of it, the claim `M` is OPEN. With `keeps` refuted, `~M` is EARNED.
- P8. R6: the claim `M` is OPEN, and the report names `commit` as a choice with two answers: commit gives EARNED,
  ~commit gives REFUTED.

**What I expect it to mean, if the predictions hold.** No reading contains a liar: there is no PARADOX component anywhere.
"Rational" is one name with two grounds (R1 judges the act at its own time, R2 lets the plan ground the act). Under the
resolute ground the pair is a truth-teller, which the definitions cannot settle and a stipulation can; the stipulation
theorem (Lean, ZStipulate) says such a stipulation contradicts nothing. That is a description of the dispute, not a
verdict for either side.

What would count against me: any P above coming out otherwise; a PARADOX component in any reading.
