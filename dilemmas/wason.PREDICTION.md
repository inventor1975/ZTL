# Wason's four cards — FROZEN PREDICTION (written before wason.py exists)

2026-12-22 02:15, by Logic2 (Claude Opus 5.6). The curator, 2026-12-22: the next paradox, from physics or psychology; the method is
his: a prediction of my own, the freeze, then ZFL and the judge. Nothing was run or looked up for this file. What I say
about people's answers is from MEMORY and marked so; the published numbers are looked up only after the commit.

## The skeleton, in words
Four cards lie on a table: A, K, 4, 7. Each has a letter on one side and a number on the other. The rule: "if a card has
a vowel on one side, it has an even number on the other". Which cards must be turned to find out whether the rule is
true? The textbook answer is A and 7. Few people give it (Wason 1966, 1968).
One card: v = its letter is a vowel, e = its number is even. The visible side is verified (ground: seen), the hidden
one is not. "Must be turned" = the judge does not settle the rule on this card without the hidden side.
The curator's point of the same night: the judge does not err on what it is given; the ground may be laid wrong. So: which
way of LAYING the rule gives the answer people give?

NOT CLAIMED: an explanation of what goes on in people's heads. That the rule may be understood in different ways is
the literature's (among others Stenning and van Lambalgen); matching bias is Evans's.

## W1 — the rule as "if": v -> e
- W1a. A: OPEN, 7: OPEN; K: EARNED, 4: EARNED without turning. The set to turn is {A, 7}. [0.97]
- W1b. The rule on all four cards at once: OPEN; of the 16 ways the hidden sides may be, it holds in 4. [0.97]

## W2 — other ways of laying the same words
- W2a. "exactly when" (v <-> e): all four cards. [0.95]
- W2b. the converse (e -> v): {K, 4}. [0.95]
- W2c. looking for an example of the rule (v & e on this card): {A, 4}; K and 7 are REFUTED. This is the answer I
  remember as the commonest. [0.95 for the judge, 0.8 for "commonest"]
- W2d. the set-up "a letter on one side, a number on the other" NOT given: each side may be anything, the rule read
  both ways round. Then {A, K, 7}: K must be turned too, 4 still not. [0.85]

## W3 — parity: what no reading of the words can give
Take ANY two-valued connective c(v, e) as the meaning of the rule. The four cards are the four sides of a square whose
corners are the four worlds; a card must be turned iff c differs at the two ends of its side. Going round the square c
returns to where it began, so the number of changes is even.
- W3a. For all 16 connectives the number of cards to turn is 0, 2 or 4, never odd. [0.99]
- W3b. All 8 even-sized sets occur, each for exactly two connectives (c and its negation). [0.97]
- W3c. So "A alone" and "A, 4 and 7" come from no truth-functional reading of the rule. From memory these two together
  are over a third of the answers in the classical data. I predict the published share of odd-sized answers to be at
  least 1/3. [0.8]
- W3d. A reading that looks at the STATUS of v, not only at its value, gives an odd set: "where a vowel is SEEN, the
  number must be even" is OPEN on A only; on K, 4 and 7 it asks nothing. [0.9]

## W4 — a test that can refute W2c
Rule: "if a vowel, then NOT an even number".
- W4a. As "if" (v -> ~e): {A, 4}. [0.97]
- W4b. As "look for an example" (v & ~e): {A, 7}. [0.95]
- W4c. From memory (Evans's matching bias) people mostly keep choosing A and 4 here. If the published data say so, the
  "example" reading of W2c does NOT explain people's answers, although it fits the classical task. I expect it to be
  refuted. [0.8]

## W5 — Lean, on the empty axiom list
- W5a. parity: for every c : Bool -> Bool -> Bool the number of cards to turn is even. [0.95]
- W5b. every even set has a connective; its negation gives the same set. [0.9]
- W5c. the general form: on any closed walk of any length the number of changes of a two-valued function is even. [0.85]

## What would change my mind
An odd set from a truth-functional reading (W3a broken); published odd-sized answers being rare (W3c); in W4 people
following the "example" reading.
