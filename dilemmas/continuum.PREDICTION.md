# The continuum hypothesis — FROZEN PREDICTION (written before continuum.py exists)

The curator 2026-12-16 15:15 «Берем все… идем твоим курсом»; 21:38 «Далее идем да твоим курсом». Frozen below; the
stand is written after, and its results are compared to THIS text, line by line, with misses reported as misses.

## The skeleton, in words
CH: every infinite set of reals is countable or the size of the reals (2^ℵ₀ = ℵ₁). Gödel 1938: CH holds in L, so ZFC
cannot refute it (if ZFC is consistent). Cohen 1963: CH fails in a forcing extension, so ZFC cannot prove it. The
dilemma: Gödel's realism (CH has a truth value in the one universe V; we lack the axiom) against Hamkins' multiverse
(CH holds in some universes, fails in others; there is no further fact). The two halves of CH are not alike:
"the reals are not countable" (Cantor) is an act — the diagonal; "nothing lies strictly between" quantifies over
ALL subsets of ℝ, a description. VR's reading: the question splits — for the sets acts can produce (closed sets,
branches of a tree an act enumerates; classically also Borel and analytic) the dichotomy is a known theorem
(perfect-set property: Cantor–Bendixson 1883, Alexandrov–Hausdorff 1916, Suslin 1917); for arbitrary subsets it is
dirt that no act can repay. Same shape as N19/N20: the act is clean, the description is where the acts do not reach.
Not new: this is close to Feferman 2011 ("Is CH a definite mathematical problem?" — no, by a semi-intuitionistic
argument) and to Hamkins 2012. Ours is the machine reading. The choice-free and constructive status of the
perfect-set theorem is NOT claimed here.

## C1 — Cantor's half, by an act
- C1a. Every list of k binary sequences of length k, k = 1..4 (2 + 16 + 512 + 65536 = 66066 lists): the diagonal
  (flip the i-th bit of the i-th) is in the list 0 times. (A finite illustration; the proof is the VR Lean theorem
  RealsUncountable, Agda twin in QZ.)
- C1b. The atom "the reals are not countable", marked T by that act: EARNED.

## C2 — Gödel 1938 / Cohen 1963: the universe as a dirty atom
Atoms: u (which universe: T = L, F = a Cohen extension), cL = T (CH in L, Gödel), cC = F (CH in the extension, Cohen).
- C2a. "CH" read as (u & cL) | (~u & cC), u dirty: OPEN, u named as the check.
- C2b. "CH or not CH" (that formula, then its negation): EARNED IF STABLE — bivalence inside each universe, not
  across them.
- C2c. Independence as a law: (con -> ~pn) & (con -> ~pc) & con -> (~pc & ~pn), con = Con(ZFC) dirty (Gödel II),
  pc = "ZFC proves CH", pn = "ZFC proves not-CH": EARNED IF STABLE.
- C2d. "ZFC decides neither" (~pc & ~pn) under the two laws with con dirty: OPEN, con among the named checks.

## C3 — realism against the multiverse (zredeem: an atom is redeemable iff some act is defined over it)
- C3a. The realist atom "CH in V", with no act defined over it (large cardinals do not settle CH: Lévy–Solovay 1967;
  candidate new axioms are programmes, not acts): Z_PERMANENT; the realist's ceiling is FROZEN.
- C3b. The multiverse claim "CH in L and not CH in the extension" (cL & ~cC, both by proofs): EARNED, nothing dirty.
  Its price is C2a: "CH" without a declared universe stays OPEN — the Benacerraf shape (P1b, the encoding atom).

## C4 — VR's reading: which subsets of ℝ do acts make
- C4a. In VR lean the membership tests on all of ℝ cost omniscience: zero test ⇒ WLPO, sign test ⇒ LPO
  (VR/Numbers/RealsOmniscience.lean; the stand checks the theorem names are in the file).
- C4b. "CH for the closed sets" (perfect-set dichotomy, a classical theorem), marked T: EARNED.
- C4c. "CH for all subsets", no act defined: Z_PERMANENT; the package "not countable & CH-closed & CH-all" has a
  FROZEN ceiling, while "not countable & CH-closed" alone is EARNED.
