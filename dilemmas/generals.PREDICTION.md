# Two generals and the e-mail game — the laying and the prediction, written BEFORE the judge is run (2026-12-24, Logik2)

**The cases** (read today through a reader agent: SEP "Common Knowledge", section 5.1; Wikipedia "Two Generals' Problem").
- Two generals (Akkoyunlu, Ekanadham, Huber 1975; named by J. Gray 1978). Two armies win only if they attack together;
  they talk by messengers who may be caught. No sequence of confirmations makes each general sure the other will
  attack: take the last message that arrived; had it been lost, its sender would see exactly what he sees now.
  Halpern and Moses (1990): guaranteed simultaneous coordination needs common knowledge.
- The e-mail game (Rubinstein 1989; the numbers are SEP's). Two states: w1 with probability 0.51, w2 with 0.49; only
  Lizzi sees the state. At w1 the pair (A, A) pays 2 each, at w2 the pair (B, B) pays 2 each; whoever plays B alone
  gets -4, the other 0; every other cell 0. If w2, Lizzi's machine sends a message; every received message is
  answered automatically; each message is lost with a small chance eps > 0. Result: for any finite number of
  messages both play A (expected 1.02 each). Were the state common knowledge, (A at w1, B at w2) would pay 2 each.
- The induction of the e-mail game I have not read (SEP keeps it on a separate page); the two steps below are my own
  derivation of the standard argument. Joanna with no message: the state is w1 with chance
  q = 0.51 / (0.51 + 0.49*eps); A gives her 2*q, B at most -4*q + 2*(1 - q). A player whose last message was left
  unanswered: it was lost with chance z = eps / (eps + (1 - eps)*eps) = 1 / (2 - eps); then the other plays A, so B
  gives at most -4*z + 2*(1 - z), A gives 0.

**The laying, in words.**
- `d1, d2, ...` = "message k arrived" (1: the plan, A to B; 2: B's answer; 3: A's answer to it; ...). A general has
  a receipt for a delivery when he received that message or an answer to it; the rest is dirty for him.
  `k1 := d1` (B knows the plan), `k2 := d1 & d2` (A knows that B knows), `kj := d1 & ... & dj`.
- A LEDGER with c receipts: `d1..dc` verified, the later ones dirty. In the run where exactly n messages arrived, the
  general who received message n has n receipts, the other has n - 1 (in run 0: both 0). The second one's ledger is
  his ledger of run n - 1, letter for letter - that is the classical proof, and here it is one document read twice.
- A THRESHOLD protocol: general A attacks when `ka` is EARNED on his ledger, B when `kb` is EARNED on his; a, b = 1..8,
  runs 0..9. Counted by the stand from the judge's verdicts: the runs in which exactly one attacks.
- THE PAIR: `attA := okA & attB`, `attB := okB & attA` ("I attack exactly when you do"), `okA`, `okB` verified.
- The e-mail game on the numeric floor: the two steps above as comparisons, eps = 1/10, 1/100, 1/1000, and on the
  interval [0.001, 0.5].

**Prediction: the generals (logic floor).**
- G1. On the ledger with c receipts, c = 0..8: `kj` is EARNED for every j <= c; `k(c+1)` is OPEN, and the judge's
  what_to_check names exactly `d(c+1)` - always one more delivery, whatever c is.
- G2. Thresholds: every one of the 64 pairs (a, b) has at least one run in which exactly one general attacks; the
  number of such runs is |a' - b'| (a' = a rounded up to an even number, b' = b rounded up to an odd one), 176 in all.
- G3. The pair: the component {attA, attB} is UNDERDETERMINED with 2 classical models. `attA & attB` is OPEN, and under
  the two stipulations it is EARNED and REFUTED. `attA <-> attB` is OPEN on its face, and EARNED under each stipulation:
  that they act alike is settled, which way is open - it takes a stipulation, i.e. an agreement made beforehand.
- G4. Every component of every document of the stand is of a kind other than PARADOX: the two generals hold a regress
  of receipts (as Agrippa's) plus a truth-teller, and a liar is none of the two.

**Prediction: the e-mail game (numeric floor).**
- E1. Joanna with no message, `2*q > -4*q + 2*(1 - q)` with q written out: EARNED at each of the three eps, and
  EARNED on the interval.
- E2. The unanswered sender, `-4*z + 2*(1 - z) < 0`: EARNED at each of the three eps with either form of z. On the
  interval: EARNED with z = 1/(2 - eps); OPEN (short of EARNED) with z = eps/(eps + (1 - eps)*eps) - the floor's reading
  of a quotient whose two sides share eps will be too wide. (Unsure of this one: it probes the instrument.)
- E3. At eps = 0 exactly: with z = eps/(eps + (1 - eps)*eps) the comparison is 0/0, and the judge says E (a claim with
  its subject missing) in place of a verdict; with z = 1/(2 - eps) it says EARNED. The step from one form to the other
  GAINS the point eps = 0 - `zsteps` on "x/(x + (1-x)*x) = 1/2 -> 1/(2-x) = 1/2" says REFUTED, gained x = 0. (This
  zsteps line is a record, and no prediction: I ran it while checking the tool's syntax, before this file was frozen,
  and saw exactly that.)
- E4. `0.51*2 == 1.02` EARNED; `0.51*2 + 0.49*2 == 2` EARNED; the loss 0.98 is the same for every eps.
- E5. The other side: with the penalty -1 in place of -4 the sender's step is `-1*z + 2*(1 - z) < 0`, false for
  eps < 1/2: REFUTED at each of the three eps. The result rests on the size of the penalty as well as on the logic.

**What I expect the stand to show.** Nothing new about the two problems. The picture: a delivery "almost certain"
is a dirty row, and no number of dirty rows earns the next level; the e-mail game is that rule with numbers on it,
and its jump at eps = 0 is a zero divisor - at eps = 0 the unanswered sender is an event of probability zero.
