# Girard on ZTL ground — FROZEN PREDICTION (before the run)

The curator 2026-12-16 15:49 «Проверь сейчас, пока свежо»: does ZTL take "the principle of all principles" without the
ladder of universes? Girard's paradox (Type : Type) is the type-theoretic Burali-Forti; Hurkens' simplification runs
through Mirimanoff's paradox: W = the collection of all WELL-FOUNDED collections. Tested here in znaive (the finite
executable twin of VR/SetsNaive: unrestricted comprehension, stable least fixed point, passports).

Universe of names: e = {}, a = {e}, b = {a}, loop = {loop}, V = {x : true}, lv = {V}, W = {x : WF(x)}, where
WF(x) := not exists y ( x ∈ y and forall z ( z ∈ y -> exists w ( w ∈ z and w ∈ y ) ) )
(x is well-founded iff no set containing x has every member meeting it).

- G1. The concept is alive (control): WF(e), WF(a), WF(b) EARNED (well-founded sets are decided T). RISK: the y = W
      instance puts WF(e) next to its own negation; a Kleene-style ground would leave it Z and the test would be
      vacuous. I predict ZTL decides it.
- G2. WF(loop) and WF(V) REFUTED (non-well-founded sets decided F).
- G3. W ∈ W (Mirimanoff's question) quarantined: Z, passport PARADOX.
- G4. No explosion: every cell outside the W∈W component keeps its value (e, a, b in W EARNED; loop, V not in W).

## Addendum, 2026-12-16 ~16:40 — the INFINITE universe (VR/SetsNaive, Lean), frozen before the Lean file
The finite runs (16:00–16:21) gave W ∈ W as PARADOX with witness {W}, UNDERDETERMINED with C = {x : x ∉ W} only.
Derived on paper for VR/SetsNaive (all closed terms; "Paradox" = decided in NO consistent fixed point):
- G5. Paradox (W ∈ W). T is impossible: the witness y0 = S = {z : z ∈ z} contains W, and every member of S meets S.
      F is impossible: a witness Y for W gives some w ∈ W ∩ Y, and Y is a witness against w too.
      So the finite UNDERDETERMINED was an artifact: the 6-name universe lacked S.
- G6. Paradox (∅ ∈ W) as well — the concept is NOT alive on the naive layer: "∅ ∉ W" is impossible (∅ has no member),
      and "∅ ∈ W" is impossible because WF(∅) quantifies over Y = {x : R ∈ R}, whose memberships are Russell's cell,
      undecided in every consistent fixed point. The unbounded quantifier imports Russell's dirt (the N7 leak).
      This REVERSES G1 for the infinite universe.

## Addendum 2, 2026-12-16 ~17:05 — "a principle of ACTS taken whole is clean" (curator «Делай»), frozen before Lean
Setting (VR/SetsNaive N20, Generation): a carrier of objects; a principle = start + step; membership in the generated
totality G is evaluated on ZTL ground (least fixed point of the jump: T = start or step of a T; F = not start and every
predecessor F). Contrast: N15 — ω by DESCRIPTION (Dedekind, "in every inductive set") has no earned member at all.
- H1. Any principle: consistent (no object both T and F).
- H2. FREE principle (step never hits start, step injective) over objects each MADE BY FINITELY MANY ACTS (well-founded):
      EVERY object is clean — earned T or earned F. Proved in general, instance: finite act-trees, G = numerals.
- H3. Clean values are ABSOLUTE: the same in every consistent fixed point — the totality is one object, not a choice.
- H4. One act on the whole: induction over G (start + step closed ⇒ all of G).
- H5. An object NOT made by acts (a self-loop, step c = c, c ≠ start): its membership is Z — UNDERDETERMINED
      (the truth-teller cell), not PARADOX. Dirt lives exactly where acts do not reach.
Expected Lean traps: none from Nat (own inductive carrier); all on [].

## Addendum 3, 2026-12-16 ~17:20 — the continuum by acts (curator «Делай»), frozen before Lean
Setting: VR/Continuum/ByActs.lean. N20 generalised to a principle with MANY steps (start + step d, d a digit); instance:
the tree of binary records on finite act-trees (start e, step d t = pair t (bit d)).
- C1. Free + well-founded many-step principle: every object clean (general theorem).
- C2. Every act-tree is decided as a record or not; members are EXACTLY the encodings of finite lists (iff).
- C3. Every finite stage of every branch (row of the curator's square) is a member — made by acts.
- C4. Together with branches_not_enumerable and no_node_surjection: the rows cannot be numbered, not even by records.
Boundary stated in advance: Lean cannot say "this branch has no rule" inside — the "most rows have no rule" claim is the
counting (diagonal), not a theorem about a particular row. All on [].

## Addendum 4, 2026-12-16 ~17:50 — Cauchy completeness of VR's reals (curator «Делай»), frozen before Lean
Found BEFORE building: division exists (RealsOp.rinvPos, ZTL ZRealCF.rinv), nested-interval completeness exists
(ZTL ZRootVR.vr_complete). Missing: the limit of a Cauchy SEQUENCE OF REALS. Plan: VR/Numbers/RealsComplete.lean.
- K1. A sequence of reals given WITH its moduli as data (inner μ i k for each real, outer ν k, ν monotone) has a limit
      L: an RExpr (L.seq n = x_{ν(n+2)} at μ(ν(n+2), n+2)), and every x_i with i ≥ ν(k+2) is eventually ε_k-close to L.
- K2. The limit is unique up to rEq.
- K3. Design point, stated in advance: with moduli only as Prop-∃ (RExpr.cauchy is ∀k ∃N) the limit cannot be DEFINED
      without choice — the act (the modulus) must be in hand. Not a theorem here; a remark.
All on [], no omega (Lean trap): ε-monotonicity by induction on ≤.

## Addendum 5, 2026-12-16 ~18:00 — ℂ over VR's operational reals (curator «Делай, что можешь»), frozen before Lean
Found first: ℚ(i) exists (VRClassical/Continuum/GaussianRational: GaussE on [], GaussQ bridge). Missing: ℂ over RExpr.
- Z1. CExpr = pairs of RExpr; identity componentwise rEq; + − × respect it; commutative ring laws; i·i ≈ −1. All [].
- Z2. Inverse with the act in hand: a PosWitness for |z|² = re²+im² gives cinv z with z·cinv z ≈ 1 (via rinvPos).
- Z3. No order on ℂ is attempted (classical algebra, not operationality).

## Addendum 6, 2026-12-16 ~18:30 — the zero test on VR's reals is an omniscience principle, frozen before Lean
Found first: only comments («Markov line») in Spectrum/DoingNotBeing; no theorem. Construction: a branch α ↦ the real x_α
whose n-th approximation is ε_j for the first j ≤ n with α j = true, else 0 (the top row of the square: x_α ≈ 0 iff α is
all zeros).
- O1. x_α ≈ 0 ↔ ∀ n, α n = false; x_α > 0 → ∃ n, α n = true (the witness is found by bounded search). All [].
- O2. A zero test (∀ x, x ≈ 0 ∨ ¬ x ≈ 0) gives WLPO for every branch. A sign test (∀ x, 0 < x ∨ x ≤ 0) gives LPO.
- O3. Not claimed: that VR refutes these tests (it cannot, being consistent with classical logic); only that they cost
  exactly the decision of an infinite Boolean row — the same OPEN as ZTL's A ∨ ¬A at Z.

## Addendum 7, 2026-12-16 ~18:20 — the reals are not enumerable (curator «Да»), frozen before Lean/Agda
Found first: branches_not_enumerable (Continuum) exists for Boolean rows; nothing for RExpr. Construction: nested
intervals [a_n, a_n + w_n] ⊂ [0,1], w_n = ε_{ix n} (ix n = 2n, quartering); at step n read x_n's approximation q to
within w_n/8 and keep the right quarter if q ≤ a_n + w_n/2, else the left quarter — one rational comparison, an act.
- U1. y = lim a_n is a real (modulus N := k), in [0,1].
- U2. y is APART from every x_n (positive rational gap w_n/8 — rlt, not just ≠); hence ¬ y ≈ x_n.
- U3. Agda: for every sequence of RExpr (the modulus is already data there). Lean: for sequences given with moduli
  (the act in hand); without them — OPEN, not claimed either way (argued: needs the moduli as one function = choice).

## Addendum 8, 2026-12-16 ~19:20 — intermediate value theorem for every uniformly continuous act, frozen before code
Found first: ZRoot/ZRootVR prove it for dyadic polynomials and the grammar; nothing for a general function.
A function is an act: f on rationals with rational values, and its modulus ω on [0,1] in hand
(x, y ∈ [0,1], |x − y| ≤ ε_{ω k} ⇒ |f x − f y| ≤ ε_k). f extends to reals in [0,1] (n ↦ f(x_n)).
- V1. f(0) ≤ 0 ≤ f(1) ⇒ a real c ∈ [0,1] with f(c) ≈ 0 — EXACT, by bisection: the sign of f at a rational is decidable.
- V2. Example (non-vacuity): f x = x − 1/2.
- V3. Not claimed: the same for f whose values at rationals are reals (sign test there = LPO, RealsOmniscience) — OPEN here.

## Addendum 9, 2026-12-16 ~19:30 — the maximum of every uniformly continuous act on [0,1], frozen before code
Found first: no qmax / supremum in VR or ZTL lean. Same act as addendum 8 (UCFun). M_n = max of f over the dyadic tree of
depth n on [0,1] (a finite max of rationals — decidable).
- X1. (M_n) is Cauchy with modulus ω: a real S = max f.
- X2. S is an upper bound: f(x) ≤ S for every real x ∈ [0,1].
- X3. S is approached: for every k a rational p ∈ [0,1] with S ≤ f(p) + ε_k (so S is the least upper bound).
- X4. Not claimed: a point c with f(c) = S exactly (constructively that is an omniscience question) — OPEN here.

## Addendum 10, 2026-12-16 ~19:49 — the integral of every uniformly continuous act on [0,1], frozen before code
Found first: no riemann / integral / qsum in VR lean. Same act (UCFun). R_n = left Riemann sum of f over the dyadic grid
of depth n (2ⁿ cells of width ε_n), built as a tree: R(a,d,0) = f(a)·ε_d, R(a,d,n+1) = R(left half) + R(right half).
- I1. (R_n) is Cauchy with modulus ω: a real ∫f.
- I2. Bounds: if lo ≤ f(p) ≤ hi for every rational p ∈ [0,1], then lo ≤ R_n ≤ hi for every n (so lo ≤ ∫f ≤ hi).
- I3. Non-vacuity: the constant act c has every R_n equal to c.
- Not claimed here: linearity, additivity over intervals, the fundamental theorem — OPEN.

## Addendum 11, 2026-12-16 ~20:22 — the integral's laws, frozen before code
Found first: no sum / negation of UCFun acts and no integral laws in VR lean. Same acts, same Riemann trees.
- L1. Sum: the sum of two acts is an act (modulus ω_F(k+1) + ω_G(k+1)), and ∫(f+g) = ∫f + ∫g (as reals, rEq).
- L2. Negation: ∫(−f) = −∫f.
- L3. Halves: the integral over a dyadic box is a real, and ∫ over [a, a+ε_d] = ∫ over its left half + ∫ over its right half;
  in particular ∫₀¹ = ∫₀^{1/2} + ∫_{1/2}^1.
- L4. Monotone: f ≤ g at every rational of [0,1] ⇒ ∫f ≤ ∫g (rle).
- Not claimed: scalar multiples by an arbitrary rational (the modulus needs a bound on |c|), the fundamental theorem — OPEN.

## Addendum 12, 2026-12-16 ~20:36 — the integral over [0,x], frozen before code
Found first: no integral up to a variable bound in VR lean. Same acts; the SAME global dyadic grid on [0,1], each cell
clipped at x (weight = clip(x − a, 0, ε_d)), so that ∫₀^y − ∫₀^x is a sum over the cells meeting [x,y] (the way to
the fundamental theorem without a partition-independence lemma).
- U1. For every rational x the clipped sums are Cauchy with modulus ω: a real ∫₀^x f.
- U2. ∫₀^1 f = ∫f (rEq) and ∫₀^0 f = 0.
- U3. Bounds: lo ≤ f ≤ hi on [0,1] and 0 ≤ x ≤ 1 ⇒ lo·x ≤ ∫₀^x f ≤ hi·x (every sum); the constant c gives c·x.
- Not claimed: additivity in x, the fundamental theorem — next, OPEN here.

## Addendum 13, 2026-12-16 ~21:15 — the fundamental theorem of calculus, frozen before code
Found first: no fundamental theorem / derivative in VR lean (grep fundamental|ftc|deriv: only comments). Same acts,
the clipped global grid of addendum 12; S_n(x) = the n-th clipped sum of ∫₀^x f.
- D1 (difference band). 0 ≤ x ≤ y ≤ 1, and lo ≤ f(p) ≤ hi for every p ∈ [0,1] with x − ε_n ≤ p ≤ y ⇒
  lo·(y − x) ≤ S_n(y) − S_n(x) ≤ hi·(y − x). Only the cells meeting [x,y] count; no partition-independence lemma.
- D2 (FTC, every sum). y − x ≤ ε_{ω k + 1} and n ≥ ω k + 1 ⇒
  (f(x) − ε_k)·(y − x) ≤ S_n(y) − S_n(x) ≤ (f(x) + ε_k)·(y − x).
- D3 (FTC, the reals). Under D2's hypotheses: f(x)(y−x) − ε_k(y−x) ≤ ∫₀^y f − ∫₀^x f ≤ f(x)(y−x) + ε_k(y−x) (rle).
  So (∫₀^y − ∫₀^x)/(y − x) → f(x) as y ↓ x, with the explicit rate ω — the derivative of ∫₀^x f is f.
- Not claimed: the base point y (y ↑ x from the left), Newton–Leibniz ∫₀^1 g' = g(1) − g(0) for a given
  antiderivative g — OPEN here.

## Addendum 14, 2026-12-16 ~21:16 — the fundamental theorem from the left (base point y), frozen before code
Found first: RealsFTC (addendum 13) has only the base point x. Same acts, same clipped grid, D1 reused.
- L1 (every sum). 0 ≤ x ≤ y ≤ 1, y − x ≤ ε_{ω k + 1}, n ≥ ω k + 1 ⇒
  (f(y) − ε_k)·(y − x) ≤ S_n(y) − S_n(x) ≤ (f(y) + ε_k)·(y − x).
- L2 (the reals). The same for ∫₀^y f − ∫₀^x f (rle). With D3: the derivative of ∫₀^t f is f(t) from both sides.
- Not claimed: Newton–Leibniz for a given antiderivative — OPEN here.

## Addendum 15, 2026-12-16 ~21:30 — Newton–Leibniz, frozen before code
Found first: no antiderivative / Newton–Leibniz in VR lean (grep antideriv|newton|leibniz|primitive: none). Same acts.
An antiderivative of f is an act g : ℚ → ℚ with a uniform modulus δ (the operational, Bishop-style derivative):
for every k and 0 ≤ x ≤ y ≤ 1 with y − x ≤ ε_{δ k}: (f(x) − ε_k)(y − x) ≤ g(y) − g(x) ≤ (f(x) + ε_k)(y − x).
- N1. Such g respects equality on [0,1] (u = v ⇒ g(u) = g(v)) — from the hypothesis itself, no extra assumption.
- N2. Every dyadic Riemann sum with mesh ≤ ε_{δ k} is within ε_k of g(1) − g(0).
- N3 (Newton–Leibniz). ∫₀¹ f = g(1) − g(0) (rEq).
- N4 (non-vacuity). f(x) = x is a UCFun, g(x) = x²/2 is its antiderivative with δ k = k, so ∫₀¹ x dx = 1/2.
- Not claimed: ∫ₐᵇ for a general interval, g given only as a real-valued act, ∫₀^x f = g(x) − g(0) for every x.

## Addendum 16, 2026-12-16 ~23:30 — Brouwer's fixed point on [0,1], frozen before code
Found first: the ε-maximum is ALREADY proved (RealsMax `sup_approached`, `max_exists`: for every k a rational p ∈ [0,1]
with max f ≤ f(p) + ε_k) — not rebuilt. Next on the curator's 23:21 «закрываем дыры»: Brouwer in dimension one.
- B1. For a UCFun F, h(x) = x − f(x) is a UCFun with modulus k ↦ (k + 1) + ω(k + 1).
- B2 (Brouwer 1D, exact). If f maps the rationals of [0,1] into [0,1], there is a real c ∈ [0,1] with f(c) = c (rEq),
  from the IVT applied to h — EXACT, because f's values at rationals are rationals (the sign of h at a rational is
  a rational comparison).
- B3 (non-vacuity). f(x) = 1 − x/2 ... any explicit act: its fixed point is 2/3 (checked against the constructed c).
- Not claimed: the same for f with REAL values at rationals (there the IVT is LLPO), dimension ≥ 2 (Sperner — later).

## Addendum 17, 2026-12-17 ~00:10 — the integral over [a,b] as a real, frozen before code
The curator's 23:21 «закрываем дыры», queue item 5 (∫ₐᵇ). Found first: per-sum bands exist (RealsFTC `diff_band`, needs
the bound on `[a − ε_n, b]`), FTC in the small exists; the integral over [a,b] as a REAL with a global band does not.
- I1. `between F a b := ∫₀^b f − ∫₀^a f` (a real, for rationals a, b).
- I2 (additivity). `∫ₐᵇ + ∫_b^c ≈ ∫ₐᶜ` (rEq), for any rationals a, b, c — pure ring identity on the sums.
- I3 (the band, for the reals). a ≤ b in [0,1], `lo ≤ f(p) ≤ hi` for every rational p ∈ [a,b] (only there) ⇒
  `lo·(b − a) ≤ ∫ₐᵇ f ≤ hi·(b − a)` (rle) — EXACT, no ε in the statement: the cells left of a cost `ε_j·(b − a) ≤ ε_j`
  by the modulus, absorbed by `rle`.
- I4 (non-vacuity). The constant c: `∫ₐᵇ c ≈ c·(b − a)`.
- Not claimed: real endpoints a, b; ∫ₐᵇ for b < a as an oriented integral beyond I2's identity; additivity in f
  over [a,b] (follows from RealsIntegralLaws only for [0,1]).

## Addendum 18, 2026-12-17 ~00:45 — derivative rules (sum, negation, linear, increment), frozen before code
Queue item 4 (производные). VR's derivative is `F.Antideriv g δ` (RealsNewtonLeibniz): uniformly,
`(f x − ε_k)(y − x) ≤ g y − g x ≤ (f x + ε_k)(y − x)` for `x ≤ y` in [0,1], `y − x ≤ ε_{δ k}`.
- D1 (sum). `F.Antideriv g δ₁`, `G.Antideriv h δ₂` ⇒ `(F.add G).Antideriv (g + h)` with `δ k = δ₁(k+1) + δ₂(k+1)`.
- D2 (negation). `F.Antideriv g δ` ⇒ `F.neg.Antideriv (−g) δ`.
- D3 (linear). `(constF c).Antideriv (x ↦ c·x)` with `δ = id`.
- D4 (the increment is unique). Two antiderivatives of the same f have the same increment over [0,1]:
  `g₁ 1 − g₁ 0 ≈ g₂ 1 − g₂ 0` (as reals), via Newton–Leibniz.
- Not claimed: the product rule and the chain rule (they need bounds on |f|, |g| with sign cases, and the chain rule
  a map into [0,1] — a separate step); pointwise constancy of g with zero derivative at an interior x
  (needs Newton–Leibniz on [0,x]).

## Addendum 19, 2026-12-17 ~01:40 — Newton–Leibniz on [0,x] and on [a,b]; zero derivative ⇒ constant, frozen before code
Queue item 4, continued (the gap named in addendum 18).
- P1 (clipped chord). On a box [a, a + ε_d] with mesh ε_{d+n} ≤ ε_{δ k}, the clipped sum left of x is within
  `ε_k·W` of `g(a + W) − g(a)`, W = the clipped weight (`W x a d`) — the error is proportional to W, so it adds up.
  Proof by the tree: if the right cell is empty (x ≤ a'), W = W_left; else the left cell is full (W_left = ε_{d+1}).
- P2 (Newton–Leibniz on [0,x]). `F.Antideriv g δ`, x ∈ [0,1] rational ⇒ `∫₀^x f ≈ g x − g 0` (rEq).
- P3 (on [a,b]). `∫ₐᵇ f ≈ g b − g a` for a, b ∈ [0,1].
- P4 (zero derivative ⇒ constant). `(constF 0).Antideriv g δ` ⇒ `g x ≈ g 0` for every rational x ∈ [0,1] — as
  reals (rEq of rofQ). Not as `qEq` of rationals: VR/Numbers has no Archimedean lemma (∀k q ≤ ε_k ⇒ q ≤ 0) — not
  claimed here.
- Not claimed: real x; the product and chain rules (still open from addendum 18).

## Addendum 20, 2026-12-17 ~03:40 — the Archimedean lemma for VR's rationals, frozen before code
Found missing in addendum 19 (VR/Numbers had no `∀k q ≤ ε_k ⇒ q ≤ 0`).
- A1 (Archimedes). `∀ k, q ≤ ε_k` ⇒ `q ≤ 0`, for every pre-rational q — by cases on the DECIDABLE `num ≤ 0`
  (no LEM): otherwise `1 ≤ num`, the denominator is ≤ 2^B (`intExpr_bound`), and `q ≤ ε_{B+1}` gives
  `2^{B+1} ≤ num·2^{B+1} ≤ den ≤ 2^B` — impossible.
- A2. `∀ k, |a − b| ≤ ε_k` ⇒ `a = b` (qEq).
- A3. `rofQ a ≈ rofQ b` (rEq) ⇒ `a = b` (qEq): the rationals embed faithfully.
- A4. `g' = 0` ⇒ `g x = g 0` as RATIONALS (qEq), for rational x ∈ [0,1] — lifts addendum 19's P4.
- Not claimed: anything new about reals; the product and chain rules (still open).

## Addendum 21, 2026-12-17 ~04:45 — the product rule for VR's derivative, frozen before code
VR's derivative `F.Antideriv g δ` needs a UCFun only for its values; the product's derivative `f·h + g·f₂` is
not yet packaged as a UCFun, so the rule is stated for the raw predicate `HasDeriv p g δ` (Antideriv = HasDeriv F.f, rfl).
- R1. `|u| ≤ c`, `|w| ≤ C` ⇒ `|u·w| ≤ c·C` — by cases on the DECIDABLE sign of `w` (no LEM).
- R2. Every UCFun is bounded on [0,1]: `∃ C ≥ 0, ∀ x ∈ [0,1], |f x| ≤ C` (from the tree maxima of f and −f).
- R3. An antiderivative is bounded on [0,1]: `|g p − g a| ≤ (C+1)·ε_d` on every dyadic box (induction down the tree),
  hence `|g x| ≤ |g 0| + C + 1`.
- R4. Product rule: `g' = f`, `h' = f₂` ⇒ `(g·h)' = f·h + g·f₂` as HasDeriv, with an explicit modulus
  `δ k = δ₁ j + δ₂ j + j`, `j = k + B + 2`, `2^B` above the bounds.
- Not claimed: that `f·h + g·f₂` is a UCFun (so no integration by parts yet); the chain rule (still open).
- Expected sabotage: dropping the `+2` in j (three error terms against one ε_k) must fail at a linear step.
- Outcome of addendum 21 (recorded after the code, 2026-12-17 ~05:15): R1–R4 hold on the empty axiom list
  (VR RealsProduct.lean). The wrong formula `f·h + h·f₂` is refused (no certificate). The predicted sabotage was a
  MISS: dropping the `+2` still compiles — the three error terms share one bound `2^B`, so the `+2` is slack.

## Addendum 22, 2026-12-17 ~12:15 — the chain rule for VR's derivative, frozen before code
Found first: no chain rule / composition in VR lean (grep chain|comp in VR/Numbers/Reals*.lean: only reals_complete).
Same raw predicate as addendum 21: `HasDeriv p g δ` — for x ≤ y in [0,1], y − x ≤ ε_{δ k}:
`(p x − ε_k)(y − x) ≤ g y − g x ≤ (p x + ε_k)(y − x)`.
- C1 (g is Lipschitz). `HasDeriv P.f g δ` with P a UCFun, `|P.f| ≤ C` on [0,1] ⇒ `|g y − g x| ≤ (C + 1)(y − x)`
  whenever `y − x ≤ ε_{δ 0}` (the k = 0 instance; ε_0 = 1).
- C2 (chain rule). P, Q UCFuns; `HasDeriv P.f g δ₁`, `HasDeriv Q.f h δ₂`; g maps the rationals of [0,1] into [0,1] ⇒
  `HasDeriv (x ↦ Q.f (g x) · P.f x) (x ↦ h (g x)) δ` with an explicit modulus
  `δ k = δ₁ j + (δ₂ j + (Q.ω j + B))`, `j = k + 2 + B`, `2^B` above `|P.f| + 1` and `|Q.f|`.
  By cases on the DECIDABLE order of g x and g y (no LEM): if g x ≤ g y, h's derivative at g x; if g y < g x, h's
  derivative at g y and then Q's modulus to move Q.f (g y) to Q.f (g x) — the decreasing case is why Q must be a UCFun.
- Not claimed: that `Q.f ∘ g · P.f` is a UCFun; g with values outside [0,1] (h is defined only there); the inverse
  function rule.
- Expected sabotage: (a) the wrong formula `Q.f x · P.f x` (no composition) must be refused at a linear step;
  (b) dropping `Q.ω j` from δ must fail — in the decreasing case nothing else bounds `|Q.f (g y) − Q.f (g x)|`.
- Outcome of addendum 22 (recorded after the code, 2026-12-17 ~12:20): C1, C2 hold on the empty axiom list
  (VR RealsChain.lean, c85bce1; Agda twin QZ 82d0434), with the frozen modulus. Sabotage (a) HIT: `Q.f x · P.f x`
  is refused at the last linear step (no certificate). Sabotage (b) MISS in substance: dropping `Q.ω j` does fail to
  compile, but only because this proof uses it; the stated reason («nothing else bounds |Q.f (g y) − Q.f (g x)|») is
  false — a uniform derivative already makes Q.f uniformly continuous (a < b < c with equal steps: two increments
  give |Q.f b − Q.f a| ≤ 4ε), so Q's own modulus is a convenience, not a necessity.

## Addendum 23, 2026-12-17 ~12:35 — exp′ = exp on [0,1], as reals, frozen before code
Found first: ZTL already has exp on VR's continuum (ZExp `rexp`, laws in ZRealExp, addition law ZExpAdd1–5, ln) and
the exact per-index slope `E_slope`: `(b − a)(E(a) − t_n(R)) ≤ E(b) − E(a) ≤ (b − a)·E(b)`; it does NOT have exp's
derivative in VR's sense. VR's `HasDeriv` is for rational-valued acts and exp of a rational is a real, so the statement
is the real one, in the form of VR's FTC (RealsFTC): `rle` between reals, rational x ≤ y in [0,1].
- X1 (exp′ = exp). `∃ B, ∀ k, x ≤ y in [0,1], y − x ≤ ε_{k+B}`:
  `(exp x − ε_k)(y − x) ≤ exp y − exp x ≤ (exp x + ε_k)(y − x)` (rle), `2^B` above the partial sums of e.
  The lower bound holds at every step size (from E_slope once t_n(1) ≤ ε_k); only the upper one uses the step.
- Not claimed: negative arguments or [−R, R] (the same proof with R, not done here); exp as a UCFun; exp′ = exp for
  `rexpR` of a real argument.
- Expected sabotage: (a) the modulus `δ k = k` (no B) must fail — near x = 1 the second-order term e·(y−x)²/2 is
  above ε_k·(y−x) when y − x = ε_k; (b) the derivative 1 in place of exp x must be refused.
- Outcome of addendum 23 (recorded after the code, 2026-12-17 ~12:35): X1 holds on the empty axiom list
  (ZTL lean/ZExpDeriv.lean; Agda twin QZ a7ea962), with δ k = k + B; the lower bound indeed needs no step condition.
  Sabotage (a) HIT: δ k = k is refused (no certificate for exp y ≤ exp x + ε_k) — a refusal, not a disproof; the
  disproof is the arithmetic above. Sabotage (b) HIT: the derivative 1 in place of exp x is refused.

## Addendum 24, 2026-12-17 ~12:45 — metric spaces on [], step 1 (Bishop's definition, ℚ and VR's reals), frozen before code
The curator's «Да» (12:39) on the shape. Found first: VR has formal (point-free) topology (Topology/: Tychonoff, Compact,
Continuous) and no metric; ZTL has ZBanach on finite-dimensional boxes; no absolute value in VR (only QOF's, another
field). VR's equality of points is a witness, so the metric space's equality is DEFINED by the distance.
- M1 (definition). A carrier X, `d : X → X → ℝ_VR` with `d x x ≈ 0`, `d x y ≈ d y x`, `d x z ≤ d x y + d y z` (rle).
  Equality of points: `x ≈ y :⇔ d x y ≈ 0`. Derived, not assumed: `0 ≤ d x y`; `≈` is an equivalence; `d` respects `≈`.
- M2 (absolute value). `|q| = max(q, −q)` on ℚ (a decision, no LEM); `|a + b| ≤ |a| + |b|`, `|−a| ≈ |a|`,
  `||a| − |b|| ≤ |a − b|`; hence `|x|` of a VR real (termwise, Cauchy with the same modulus).
- M3 (ℚ). `d x y = |x − y|` is a metric; its equality is exactly `qEq` (via Archimedes, RealsArch).
- M4 (VR's reals). `d x y = |x − y|` is a metric; its equality is exactly `rEq`.
- Not claimed in step 1: [0,1] and products, Cauchy sequences / completeness, uniform continuity, Banach (steps 2–3).
- Expected sabotage: (a) without `d x y ≈ d y x` the equality is not provably symmetric (the derived nonnegativity
  uses it too); (b) `|q| = q` (no max) breaks the triangle inequality's proof (fails at a linear step for negative q).
- Outcome of addendum 24 (recorded after the code, 2026-12-17 ~12:55): M1–M4 hold on the empty axiom list
  (VR RealsMetric.lean, 55ea42b; Agda twin QZ 56d7208); nonnegativity, the equivalence and respect are derived.
  Sabotage (a): argued, NOT compiled — the quasi-metric d(x,y) = max(y − x, 0) has d x x = 0 and the triangle, yet
  d(0,1) = 0 while d(1,0) = 1. Sabotage (b): MISS in its reason — with |q| = q (d x y = x − y) the triangle inequality
  still holds (an identity); what is refused is symmetry (measured: `x − y ≈ y − x`, normal forms differ).

## Addendum 25, 2026-12-17 ~13:00 — metric spaces on [], step 2 (subspace, Cauchy, limits, completeness of ℝ_VR, uniform continuity), frozen before code
Found first: `reals_complete` (RealsComplete) asks each term's inner modulus as DATA (`μ`), since a VR real carries its
Cauchy modulus as a Prop. So ℝ_VR's metric completeness is stated for sequences that come with their terms' moduli.
- S1 (subspace). Any predicate P on a metric space gives a metric space on `{x // P x}` with the same distance; [0,1] in ℚ.
- S2 (limits). `IsLim s L :⇔ ∀k ∃I ∀i ≥ I, d(s i, L) ≤ ε_k`; `IsCauchy` likewise. A limit is unique up to the space's
  equality; a convergent sequence is Cauchy. Key lemma: `0 ≤ a` and `a ≤ ε_k` for every k ⇒ `a ≈ 0`.
- S3 (ℝ_VR complete). A sequence of VR reals with its terms' moduli (data), monotone outer modulus ν and
  `d(s i, s j) ≤ ε_k` for i, j ≥ ν k has a limit in rMetric — through `reals_complete`, the outer modulus shifted by one
  (`ε_{k+1} + ε_{k+1} = ε_k` absorbs rle's slack).
- S4 (uniform continuity). `UC f ω :⇔ d x y ≤ ε_{ω k} ⇒ d(f x, f y) ≤ ε_k`; compositions are UC (ω_f ∘ ω_g); a UC map
  respects equality (extensional — not assumed); UC maps Cauchy sequences to Cauchy sequences.
- Not claimed in step 2: products, Lipschitz maps, Banach (step 3); completeness of ℝ_VR without the inner moduli
  (that would need choice); completeness of ℚ (false — √2).
- Expected sabotage: (a) dropping the shift (outer modulus ν k, not ν (k+1)) in S3 must fail; (b) in S2's key lemma,
  dropping `0 ≤ a` must fail (only `a ≤ 0` follows).
- Outcome of addendum 25 (recorded after the code, 2026-12-17 ~13:10): S1–S4 hold on the empty axiom list
  (VR RealsMetricLim.lean, 842bfac; Agda twin QZ acde1a8). Sabotage (a) HIT, measured: without the shift (ν k) the
  RCauchySeq is refused (rle leaves ε_k + ε_{k+1}). Sabotage (b): argued, not compiled — without 0 ≤ a the key lemma
  is false (a = −1).

## Addendum 26, 2026-12-17 ~13:05 — metric spaces on [], step 3 (reals with their modulus as data; completeness; Banach), frozen before code
The curator chose (12:57, «идем твоим курсом») path 2: a second layer of reals that CARRY their Cauchy modulus as data,
so that completeness is the full statement and Banach has an instance. Found first: `RCauchySeq.lim`'s own modulus is
explicit (`k`) inside an ∃ — so the limit can be given its modulus as data without rebuilding it.
- B1. `RMod`: a sequence of rationals with a modulus μ as DATA; `toR` forgets it; `rModMetric` (the distance of rMetric).
  Every rational is an RMod (μ = 0).
- B2. `Complete M :⇔` every sequence with a monotone modulus ν (data) and `d(s i, s j) ≤ ε_k` for i, j ≥ ν k has a limit.
  `rModMetric` is Complete: the terms' moduli are at hand, `reals_complete` gives the limit, its modulus is `k`.
- B3. Contraction by ½: `d(f x, f y) ≤ ½·d(x, y)` (rle). Iterates: `d(xₙ, xₙ₊₁) ≤ εₙ·2^E` and `d(xₙ, xₙ₊ₘ) ≤ 2εₙ·2^E`
  (`2^E` above `d(x₀, x₁)`); Cauchy with ν k = k + E + 2.
- B4 (Banach). M Complete, f a contraction by ½ ⇒ a fixed point `f L ≈ L`, unique up to the space's equality.
- Not claimed: a general constant c < 1 (only ½); products and Lipschitz maps; that ℝ_VR (Prop moduli) is Complete.
- Expected sabotage: (a) the Cauchy modulus ν k = k + E + 1 (one short) must fail (4εᵥ·2^E is then 2ε_k);
  (b) contraction by 1 (d(f x, f y) ≤ d(x, y)) must fail — the fixed-point estimate loses its halving.
- Outcome of addendum 26 (recorded after the code, 2026-12-17 ~13:35): B1–B4 hold on the empty axiom list
  (VR RealsBanach.lean, ee1b9b2; Agda twin QZ 9d43474). The limit's modulus `k` was indeed extractable (lim_hmod, the
  same proof with the witness named). Sabotage (a) HIT, measured: ν k = k + 1 + E is refused. Sabotage (b): argued,
  not compiled — contraction by 1 is false (x ↦ x + 1 keeps distances, no fixed point). Said in the twin: in the Agda
  library RExpr's modulus is already a Σ, so there ℝ_VR itself would be Complete; RMod mirrors the Lean layer.

## Addendum 27, 2026-12-17 ~13:25 — metric spaces on [], step 4 (products, Lipschitz maps), frozen before code
Found first: no max of two VR reals (only `qmx` on rationals, RealsMax); no Lipschitz notion between metric spaces.
- P1. `rmx x y` (termwise `qmx`), Cauchy with the common modulus: `|max(a,b) − max(a',b')| ≤ e` when `|a − a'| ≤ e`
  and `|b − b'| ≤ e`; `rmx` respects equality.
- P2 (product). `M × N` with `d = max(d_M, d_N)` is a metric space; its equality is exactly "equal in both
  components"; the projections are UC with ω = id.
- P3 (Lipschitz). `Lip f c :⇔ d(f x, f y) ≤ c·d(x, y)` (rle, c a rational ≥ 0); Lipschitz ⇒ UC with ω k = k + B,
  `c ≤ 2^B`; compositions multiply constants.
- Not claimed: a general contraction constant c < 1 in Banach; the sum metric; infinite products.
- Expected sabotage: (a) ω k = k (no B) in P3 must fail for c > 1; (b) the product with d = d_M + d_N in place of max
  would ALSO be a metric (prediction: the laws go through; only the constants of P2's UC claim change) — tested.
- Outcome of addendum 27 (recorded after the code, 2026-12-17 ~13:50): P1–P3 hold on the empty axiom list
  (VR RealsMetricProd.lean, c195194; Agda twin QZ d5d2190, first try). Sabotage (a): argued, not compiled (f x = 2x,
  ω = id). Sabotage (b): measured, AS PREDICTED — the sum metric d_M + d_N is also a metric on [] (scratch check).

## Addendum 28, 2026-12-17 ~13:55 — Banach with a general constant, frozen before code
Found first: `banach` (RealsBanach) is for a contraction by ½ only; `Lip` and `Lip.comp` (RealsMetricProd) exist.
- G1. `fiter f p` (p-fold iterate); `Lip f c` ⇒ `Lip (fiter f p) (c^p)` (compositions multiply); `fiter f p (f x) = f (fiter f p x)`.
- G2. `0 ≤ q`, `q + q ≤ 1` and `d(g x, g y) ≤ q·d(x, y)` ⇒ `g` is a contraction by ½ (the additive form of RealsBanach).
- G3 (Banach, general). M complete, `Lip f c`, `c ≥ 0`, and a p (DATA) with `c^p + c^p ≤ 1` ⇒ a fixed point `f L ≈ L`,
  unique: `fiter f p` has one (G2 + banach); `f L` is another fixed point of it (G1 and f respects equality, being
  Lipschitz ⇒ UC), so `f L ≈ L`; a fixed point of f is one of `fiter f p`, so uniqueness carries over.
- Not claimed: FINDING p from c < 1 (an Archimedean search, a separate statement); c ≥ 1.
- Expected sabotage: (a) `c^p ≤ 1` in place of `c^p + c^p ≤ 1` must fail at G2; (b) without f respecting equality the
  step "f L is a fixed point of fiter f p" must fail (prediction: it is needed only there).
- Outcome of addendum 28 (recorded after the code, 2026-12-17 ~14:10): G1–G3 hold on the empty axiom list
  (VR RealsBanachGen.lean, e0d8676; Agda twin QZ 651e167). Sabotage (a) HIT, measured: c^p ≤ 1 is refused in G2.
  Sabotage (b) MISS in its detail: f's respect of equality is needed twice — for f L being a fixed point of the iterate
  AND for carrying uniqueness over — not "only there". Found on the way: rat_linarith does not derive q·ε ≥ 0 from
  q, ε ≥ 0; the product had to be supplied.

## Addendum 29, 2026-12-17 ~14:15 — finding p from c < 1 (Bernoulli), frozen before code
Found first: `banach_gen` (RealsBanachGen) takes p with c^p + c^p ≤ 1 as data. Here p is found: "c < 1" comes with its
witness m, c ≤ 1 − ε_m, and p = 2^m.
- F1 (Bernoulli). x ≥ 0 ⇒ (1 + x)^n ≥ 1 + n·x.
- F2. 0 ≤ x ≤ 1 ⇒ (1 − x)^n·(1 + x)^n ≤ 1 (it is (1 − x²)^n, each factor in [0,1]).
- F3. With x = ε_m and n = 2^m: n·x = 1, so (1 − ε_m)^n ≤ ½ — from F1, F2 (multiply out, no division).
- F4. 0 ≤ c ≤ 1 − ε_m ⇒ c^n ≤ (1 − ε_m)^n (powers are monotone on [0, ∞)); so c^p + c^p ≤ 1 with p = 2^m.
- F5 (Banach for c < 1). complete M, `Lip f c`, 0 ≤ c ≤ 1 − ε_m ⇒ a fixed point, unique — banach_gen with p = 2^m.
- Not claimed: the best p; c given only as "not ≥ 1" without a witness m (that is LPO-flavoured, not operational).
- Expected sabotage: (a) p = 2^m − 1 must fail at F3 (n·x < 1); (b) F2 without x ≤ 1 must fail (1 − x² < 0).
- Outcome of addendum 29 (recorded after the code, 2026-12-17 ~14:30): F1–F5 hold on the empty axiom list
  (VR RealsBanachLt.lean, 4273104; Agda twin QZ 59a0543). Sabotage (a) MISS in substance: with the exponent 2^m − 1
  THIS proof is refused (Bernoulli gives 2 − ε_m), but the claim stays true for small m by direct count
  ((1 − ε_m)^(2^m − 1)·2 = 1, 54/64, ≈0.78 for m = 1, 2, 3) — the prediction confused a failing proof with a false
  claim. Sabotage (b): argued (F2 needs x ≤ 1; here x = ε_m, internal).

## Addendum 30, 2026-12-17 ~13:50 — metric spaces on [], step 5a: the ball formal topology (Vickers), frozen before code
The curator's «Да» (13:45) on 5a. Found first: VR's formal topology (Topology/FormalTopology: a preorder of basic opens,
covers generated by `ofPresentation`) has no metric source; metric spaces (RealsMetric*) have no topology.
- T1. Formal balls `(x, k)` = b(x, ε_k); `(x, k) ≤ (y, j) :⇔ d(x, y) + ε_k ≤ ε_j` (rle) is a preorder — refl from
  d x x ≈ 0, trans from the triangle inequality (no axiom of the space beyond MetricOp).
- T2. Strictly inside: `(y, j) ⋖ (x, k) :⇔ ∃ m, d(x, y) + ε_j + ε_m ≤ ε_k`; it implies ≤.
- T3. Basic covers (as supersets, no set equality): a ball is covered by any family containing all balls strictly
  inside it (roundness); a ball is covered by any family containing, for some j, the balls of radius ε_j around EVERY
  point. `ballTop M` := ofPresentation — a FormalTopology for every metric space (ℚ, VR's reals, [0,1], products, RMod).
- T4. Sanity: `(x, k+1) ≤ (x, k)`; ≤ respects the space's equality; the two basic covers hold in `ballTop M`.
- Not claimed: UC maps as ContinuousMaps (5b), formal points, the operational layer (OperationalFormalTopology).
- Expected sabotage, with its kind named: (a) CLAIM FALSE — dropping the radius ε_k from ≤ (d(x, y) ≤ ε_j only) breaks
  transitivity; counterexample in ℚ: (0, 2) ≤ (½, 1) and (½, 1) ≤ (1, 1) (distances ½ ≤ ½), yet d(0, 1) = 1 > ½.
  (b) PROOF FAILS — the trans proof without the triangle inequality (no d_tri) is refused.
- Outcome of addendum 30 (recorded after the code, 2026-12-17 ~14:05): T1–T4 hold on the empty axiom list
  (VR RealsMetricBalls.lean, be60f6a; Agda twin QZ bcee0c5). Sabotage (a), CLAIM FALSE: stands by its counterexample
  (not compiled — a disproof needs no compiler). Sabotage (b), PROOF: not run separately — d_tri is the only bound on
  d(x, z) in the trans proof, its removal is refused trivially; said, not measured.

## Addendum 31, 2026-12-17 ~14:45 — bar soundness of the binary spread, free, after the locality repair; frozen before code
Found today: VR-Topology's postulated locality (a ≤ b, a ◁ U ⇒ a ◁ {c ∈ U | c ≤ b}) collapsed every topology with a
strict pair; removed (VR 4eb4e91, the curator: «никаких аксиом»), correct locality is the theorem cov_localize.
VR/Continuum/Cover.lean (Finding CONT-2) says full soundness `IsBar B → ∀ α, α.Meets B` is NOT free by induction on
CoverGen because local_ and ref_mono pull opposite ways, and BarSound.lean puts it under a BarInduction hypothesis.
- S1. With local_ gone it IS free: induction on CoverGen with the motive "every branch through s meets U" —
  basic (a branch continues through one child), mem, trans (the branch passes through the node it meets), ref_mono
  (through a longer node ⇒ through the shorter), meet (the two meeting prefixes of ONE branch are comparable — the
  longer lies below both; decided by Nat order, no LEM).
- S2. So `IsBar B → ∀ α, α.Meets B` holds with no hypothesis; BarInduction is needed only for COMPLETENESS (every
  branch meets B ⇒ cov [] B), the genuine bar theorem.
- S3 (said, a consequence for the old file): under the removed rule BarInduction was REFUTABLE — the root was covered
  by a family with no member, and BarInduction with Q := False gives False — so the old cover_sound held vacuously.
- Not claimed: completeness (bar induction / fan theorem), anything about the ball topologies beyond non-collapse.
- Expected sabotage, kinds named: (a) PROOF — dropping the meet case's comparison (taking always the first prefix)
  is refused (it is not below the second); (b) CLAIM FALSE — with the old local_ back, soundness is false:
  counterexample, the root ◁ an empty-membered family (S3), and no branch meets it.
- Outcome of addendum 31 (recorded after the code, 2026-12-17 ~15:00): S1, S2 hold on the empty axiom list
  (VR Continuum/BarFree.lean, 48bd37d; Agda twin QZ 95e133e, first try): IsBar B → every branch meets B, no
  hypothesis. S3 stands as said (argued: root ◁ an empty-membered family under the old rule, BarInduction with
  Q := False ⇒ False); Cover.lean and BarSound.lean now carry the note. Sabotage (a), PROOF: not run separately (the
  meet case needs the longer segment; the shorter is not below the other) — said. Sabotage (b), CLAIM FALSE: argued by
  S3's counterexample, not compiled.

## Addendum 32, 2026-12-17 ~14:35 — 5b: a uniformly continuous map is a continuous map of ball topologies, frozen before code
After the locality repair the ball topology is non-degenerate. VR-Topology's ContinuousMap T₁ → T₂ is a relator
rel : T₂.S → T₁.S → Prop with respects_le and preserves_cov (the pre-image of every GENERATED cover is a cover).
- C1. rel (y, j) (x, k) :⇔ ∃ m, every z with d(x, z) ≤ ε_k has d(f z, y) + ε_m ≤ ε_j — "f maps the closed ball a
  into b with room ε_m".
- C2. respects_le with b' = b: a' ≤ a ⇒ the ball a' lies in the ball a (triangle inequality).
- C3. preserves_cov by induction on the derivation in N (five rules): mem (direct); trans (two inductive hypotheses);
  ref_mono (rel is monotone in the target ball); basic-radius and basic-roundness and meet — the source ball is first
  refined to radius ε_{ω(·)} by cov_localize + cov_radius, then the image ball (f of the centre, a small radius) is
  inside the target with room.
- C4. ucContinuous : UC f ω ⇒ ContinuousMap (ballTop M) (ballTop N).
- Not claimed: formal points; the operational layer (OpContinuous); the converse (continuous ⇒ UC needs compactness).
- Expected sabotage, kinds named: (a) PROOF — without the refinement step, the meet case is refused (an arbitrary
  ball of the meet cover may be too large for ω); (b) CLAIM FALSE — with rel lacking the room ε_m (d(f z, y) ≤ ε_j),
  roundness is not preserved: counterexample f = id on ℚ, b = (0, 1), a = (0, 1) — every point of a maps into b, but no
  ball strictly inside b contains the boundary points' images with room, so the pre-image of the roundness cover
  need not cover a.
- Outcome of addendum 32 (recorded after the code, 2026-12-17 ~15:20): C1–C4 hold on the empty axiom list
  (VR RealsMetricCont.lean, see the VR log; Agda twin QZ). Sabotage (a), PROOF: said, not run separately (the meet
  case needs the refinement to radius ε_{ω(·)}). Sabotage (b), CLAIM: argued at the level of points (f = id on ℚ), not
  proved as a formal non-derivability — said so in the file.

## Addendum 33, 2026-12-17 ~14:40 — formal points: every point of a metric space is a formal point of its ball topology, frozen before code
Found first: no notion of formal point in VR/Topology or VR/Continuum (searched; beacon: ContinuousMap found there).
- P1. `IsPoint T α`: inhabited; up-closed (a ∈ α, a ≤ b ⇒ b ∈ α); down-directed (a, b ∈ α ⇒ some c ∈ α below both);
  splits covers (a ∈ α, a ◁ U ⇒ some u ∈ U ∩ α) — for any formal topology.
- P2. For x in a metric space M: `ptOf x (y, k) :⇔ ∃ m, d(y, x) + ε_m ≤ ε_k` (x strictly inside the ball) is a point of
  ballTop M; splitting by induction on the five rules (roundness: the ball (x, m+1) is strictly inside; radius: (x, J);
  meet: down-directedness).
- P3 (non-degeneracy, the positive side of today's repair). In ballTop qMetric every cover of the ball (0, ½) has a
  member: the old collapse (a cover with no member) is impossible now.
- Not claimed: that every formal point comes from a point (that is completeness of the space — for RMod, later);
  points of the binary spread.
- Expected sabotage, kinds named: (a) CLAIM FALSE — with the non-strict ptOf (d(y, x) ≤ ε_k, no room) splitting fails:
  x = ½ lies in the closed ball a = (0, 1) (radius ½), the roundness cover of a holds, yet no ball strictly inside a
  contains ½ (d(0, y_c) + ε_c + ε_m ≤ ½ and d(y_c, ½) ≤ ε_c give ½ ≤ ½ − ε_m). (b) PROOF — up-closure is refused
  without the triangle inequality (said).
- Outcome of addendum 33 (recorded after the code, 2026-12-17 ~15:40): P1–P3 hold on the empty axiom list
  (VR RealsMetricPoints.lean; Agda twin QZ, both pushed). The non-degeneracy theorem is the positive check of the
  locality repair. Sabotage (a), CLAIM FALSE: stands by its counterexample (argued, not compiled). Sabotage (b), PROOF:
  said. Found on the way (Agda, measured): `with` on recursive results ran out of 8 GB; projections check in 1 s.

## Addendum 34, 2026-12-17 ~16:35 — QZ: evolution between moments, Heisenberg = Schrödinger (stage 2(b) of the certificates), frozen before code
Found first: half of stage (b) is ALREADY a theorem — QZ17.good_cj (2026-11-28): the conjugate v·P·u of a symmetric
projection, with u·v = 1, uᵀ = v, vᵀ = u, is a symmetric projection; with u = W, v = Wᵀ that is "WᵀPW is a projector".
What is missing is the weight identity the judge's _evolution relies on.
- H1. ⟨M u, v⟩ = ⟨u, Mᵀ v⟩ for any matrix (the symmetric case is QZ12.ip_mv_sym).
- H2. With W·Wᵀ = 1 and Wᵀ·W = 1: carrying a state through the pulled-back questions WᵀXW is Wᵀ applied to carrying
  W·ψ through the questions themselves.
- H3. THE WEIGHT: the record Xs, then the step W, then Ys (Schrödinger: the state goes through W) has the same weight as
  the record Xs, then Ys pulled back (WᵀYW for every later Y) — for any lengths.
- Not claimed: several steps at once (they compose, one at a time); complex numbers beyond the real 2n-representation.
- Expected sabotage, kinds named: (a) CLAIM FALSE — with only Wᵀ·W = 1 (not W·Wᵀ = 1) dropped… no: over a finite square
  matrix the two are equivalent classically, so dropping one is a PROOF matter — the kernel proof that uses W·Wᵀ = 1 is
  refused without it (said, not a falsity). (b) CLAIM FALSE — pulling back with W·X·Wᵀ in place of Wᵀ·X·W: counterexample
  W = the rotation (3/5 4/5; −4/5 3/5), X = the projection onto (1,0), ψ = (1,0): the two records' weights are 9/25 and
  9/25 — equal by accident on this X; with X onto (3,4)/5 they are 1 and 49/625 (the judge's own numbers today).
- Outcome of addendum 34 (recorded after the code, 2026-12-17 ~16:45): H1–H3 hold on the empty axiom list (ZTL
  lean/QZ30.lean; Agda twin QZ Q/QZ30.agda, qz-private 5af9879). Half of stage (b) was already QZ17.good_cj.
  Sabotage (a) as said: a PROOF matter (the kernel needs W·Wᵀ = 1 as its own witness). Sabotage (b), CLAIM FALSE: stands
  by its numbers (the wrong pull-back W·X·Wᵀ gives 1 where the right one gives 49/625 on the rotation), argued.
  Found on the way: the full run_all OOMed silently at 5 GB under heavy (exit 0 from the wrapper, 'oom-kill' only in
  the journal); rerun at 7 GB, 2 jobs: ALL GREEN 276 stands + Lean.

## Addendum 35, 2026-12-17 ~17:35 — QZ: the quantile's partial sum, checked on naturals, is below exp, frozen before code

Logik1's qz_icert checks `δ·S_N(x) ≥ 1` on naturals (`ivexp n d N = (s, a, q)`, `x = n/d`), and cites "the partial
sum is below exp" without a Lean link to ZExp. Claims, each on the empty axiom list:
- H1 (`ivexp_inv`): for `d > 0`, `S(n/d, k)·q = s` and `tm(n/d, k)·q = a` as pre-rationals, with `q > 0`, at every `k`.
- H2 (`S_le_rexp`): for `x ≥ 0`, `rofQ (S x N) ≤ rexp x` at every `N` — no good index needed (the sums only grow).
- H3 (`quantile_sound`): `q·D ≤ s·M` on naturals (`M > 0`) gives `rofQ (D/M) ≤ rexp (n/d)`, i.e. `exp(−x) ≤ M/D = δ`.
- Not claimed: anything probabilistic (the Gaussian tail inequality stays a premise); negative arguments.
- Expected sabotage, kinds named: (a) CLAIM FALSE — the step of ivexp with `a·n` replaced by `a·(n+1)` (the next term
  too large): at `n/d = 1, N = 3` it gives `S = 1 + 2 + 2 = 5 > e`, so "S_N ≤ exp" fails — a falsity, not a proof matter.
  (b) PROOF matter — dropping `d > 0`: with `d = 0` the code's `x = n·(1/0)` is `0` in VR's `qinv'`, while ivexp's
  triple is degenerate (`q = 0`); the invariant's proof needs `qnat d ≠ 0`; the claim with `q = 0` reads `0 = s`, true
  by accident at `k ≤ 1`, so this one is said as a proof matter, not a falsity.
- Outcome of addendum 35 (recorded after the code, 2026-12-17 ~18:50): H1–H3 hold on the empty axiom list (ZTL
  lean/ZExpNatCert.lean: ivexp_inv, S_le_rexp, quantile_sound; Agda twin QZ VR/Numbers/ZExpNatCert.agda, guard
  GREEN, the invariant split into ivexp-q / ivexp-a / ivexp-s). Sabotage (a), CLAIM FALSE: confirmed by its number —
  the step with a·(n+1) gives S_3(1) = 5 > e (computed). Sabotage (b): as said, a PROOF matter (the code takes d+1 and
  M+1, so non-zero denominators are carried by form). H2 needed no good index, as predicted.
  On the way: the first full run_all OOMed silently at 7 GB (exit 0, oom-kill only in the journal); rerun at 12 GB,
  2 jobs: ALL GREEN 276 stands + Lean (766 s).

## Addendum 36, 2026-12-17 ~19:50 — QZ: Peres' criterion for two qubits, frozen before code

Logik1's qz_wcert certifies the witness arithmetic and says in words "NOT a theorem here: Peres' criterion (separable
⇒ F ≥ 0)". This addendum predicts the theorem, over ANY ordered field of the kernel (`ZNet.OF`), complex numbers as
pairs, a two-qubit operator as its entries ⟨ik|ρ|jl⟩, i, k, j, l ∈ {0, 1}, the partial transpose on the second qubit
`pt ρ (i,k)(j,l) = ρ (i,l)(j,k)`, the form `F(v, ρ) = Σ conj(v_ik)·ρ(ik, jl)·v_jl`. Claims, each on the empty axiom list:
- P1 (`form_pt_prod`): for a product of pure states ρ = (a a†) ⊗ (b b†), `F(v, pt ρ) = conj(W)·W` with
  `W = Σ conj(a_j)·b_l·v_jl` — a complex equality, so its real part is |W|² ≥ 0 and its imaginary part is 0.
- P2 (`form_add`, `form_smul`): F(v, pt ·) is additive in ρ and takes a real factor out — so the witness is LINEAR in
  the published coefficients (the weights w_P = (1/4)·F(v, pt P) of entangle.py are exactly this linearity).
- P3 (`peres`): for a separable ρ = Σ p_m·(a_m a_m†) ⊗ (b_m b_m†) with every p_m ≥ 0, `0 ≤ Re F(v, pt ρ)` for EVERY v.
- P4 (`bell_value`): for 2·|Φ+⟩⟨Φ+| (entries 1 at (00,00), (00,11), (11,00), (11,11)) and v = |01⟩ − |10⟩,
  `F(v, pt ρ) = −2` — so with one ≠ zero, |Φ+⟩ is NOT a separable state (P3's contrapositive, `bell_entangled`).
- Not claimed: that the search for v is good; mixed-state separability in general (no converse: PPT ⇏ separable
  beyond 2×3); anything about the probability rule.
- Expected sabotage, kinds named: (a) CLAIM FALSE — forget the transpose (F of ρ itself): P4 becomes "−2" for a value
  that is 0 (computed: only the entries (01,01), (01,10), (10,01), (10,10) of 2ρ meet v, and all four are 0).
  (b) STILL TRUE — transpose the FIRST qubit instead: P3 holds as well (the full transpose of a positive form is
  positive), predicted TRUE, not a falsity. (c) CLAIM FALSE — drop p_m ≥ 0: one product with p = −1 and v = a ⊗ conj(b)
  gives −|a|⁴|b|⁴ < 0.
- Outcome of addendum 36 (recorded after the code, 2026-12-17 ~20:07): P1–P4 and `bell_entangled` hold on the empty
  axiom list (ZTL lean/QZ31.lean: form_pt_prod, form_add, form_smul, peres, bell_value, bell_entangled; Agda twin QZ
  Q/QZ31.agda, guard GREEN; a corrupted twin with the Bell value −1 is refused, UnequalTerms). Sabotage (a), CLAIM
  FALSE: confirmed — without the transpose the Bell form is 0 (proved), "−2" is refused by the normaliser. (b) STILL
  TRUE, as predicted: with the first qubit transposed one term is again conj(y')·y', y'_jl = a_j·conj(b_l)·v_jl
  (proved). (c) CLAIM FALSE: weight −1 on |00⟩⟨00| with v = |00⟩ gives the form −1 (proved).
  On the way: the one-shot normaliser call on the sixteen-term identity of P1 hits the maximum recursion depth; split
  into one term + the double sum, both check in seconds. run_all at 12 GB OOMed on its own cap (lean killed inside the
  heavy scope, the app untouched); at 18 GB, 2 jobs: ALL GREEN 276 stands + Lean (1053 s).

## Addendum 37, 2026-12-18 ~12:32 — QZ: the probability on the stabilizer path, frozen before code

QZ/FINDINGS.md (30.11) leaves open "no certificate of a probability on the stabilizer path", and QZ29 says why: its
steps prove only `trc (k·e) ≠ 0`, while the probability is the exact count `trc (k·e) = trc k / 2^m` on the rows that
agree and 0 on the others. This addendum predicts the exact steps, over ANY ordered field of the kernel, with QZ29's
objects (k the projection of what is known, e a claim's member so far, z the member of a Pauli string G with
`z + z = 1 + G`, `pm e z` their product). Claims, each on the empty axiom list (new module QZ32):
- P1 (`start_eq`): trc (k·⊤) = trc k.
- P2 (`half_eq`): D·D = 1, D commutes with k and with e, D anticommutes with G  ⟹
  trc (k·(e∧z)) + trc (k·(e∧z)) = trc (k·e)   — an independent question halves the weight exactly.
- P3 (`keep_eq`): (k·e)·G = k·e  ⟹  trc (k·(e∧z)) = trc (k·e)   — a question already settled "+" keeps it.
- P4 (`zero_eq`): (k·e)·G = −(k·e)  ⟹  trc (k·(e∧z)) = 0   — a question settled "−" kills the row.
- P5 (`chain_eq`): along a certificate built from P1–P3 with h halving steps, 2^h · trc (k·e) = trc k (2^h written as
  h doublings); a chain with one P4 step ends at 0. So the Born weight of a row is trc (k·e) / trc k = 1/2^h or 0.
- Not claimed: the sum over rows (the claim's total probability as a sum of row weights) — the writer adds the rows;
  that the rows partition the identity; anything about non-stabilizer states.
- Expected sabotage, kinds named: (a) CLAIM FALSE — drop "D commutes with k": one qubit, k = |0⟩⟨0|, G = Z, D = X;
  then z = |0⟩⟨0|, trc (k·z) = 1 = trc k, so "2·1 = 1" fails. (b) CLAIM FALSE — P3 with the sign flipped
  ((k·e)·G = −(k·e) but claim "keeps"): k = |0⟩⟨0|, G = −Z gives trc (k·z) = 0 ≠ 1. (c) STILL TRUE — weaken P2's two
  commutations to one, "D commutes with k·e": predicted to hold (it is all the halving uses).
- Outcome of addendum 37 (recorded after the code, 2026-12-18 ~12:36): P1–P5 hold on the empty axiom list (ZTL
  lean/QZ32.lean: start_eq, half_eq, keep_eq, zero_eq, chain_eq, dead_eq; the dead rows as their own certificate
  `Dead`). Agda twin QZ Q/QZ32.agda, guard GREEN; a corrupted twin (doubling replaced by identity) is refused,
  UnequalTerms. Sabotage (a), CLAIM FALSE: confirmed by exact rationals — k = |0⟩⟨0|, G = Z, D = X: D·D = 1, D
  anticommutes with G, D does NOT commute with k, and 2·trc (k·z) = 2 ≠ 1 = trc k. (b) CLAIM FALSE: k·(−Z) = −k and
  trc (k·z) = 0 ≠ 1. (c) STILL TRUE, as predicted: with the single hypothesis "D commutes with k·e" the halving is
  proved on the empty axiom list (half_eq_weak, scratch). The counterexamples are computed outside Lean (Fractions).

## Addendum 38, 2026-12-18 ~13:07 — VR: attaining the maximum costs LLPO, frozen before code

VR's RealsMax (addendum 9) proves the supremum S of every uniformly continuous act on [0,1] and leaves "a point c
with f(c) = S" OPEN. The classical lower bound (f(x) = a·x with a real a of unknown sign) does not transfer: VR's
acts take RATIONAL values at rationals. This addendum predicts the bound for VR's own class. For a Boolean row a,
the act f_a: tents of slope 1 on the bands [1/4 + ε_{j+3}, 1/4 + ε_{j+2}] (height ε_{j+4}) for a(2j) = true, and the
mirror image x ↦ 1 − x of the same for a(2j+1) = true; at a rational x only the bands j < fuel(x) (den ≤ 2^fuel) can
touch x, so f_a(x) is a finite maximum of rationals. Claims, each on the empty axiom list (new module RealsAttain):
- P1 (the act): for every row a, f_a is a UCFun with modulus ω k = k (1-Lipschitz on all rationals).
- P2 (the peak): a(2j) = true → f_a at 1/4 + 3·ε_{j+4} is ε_{j+4}; a(2j+1) = true → the same at its mirror point.
- P3 (the side): a with at most one 1, a(2j+1) = true, and a real c with c ≤ 17/32 eventually: f_a(c) < ε_{j+4}
  as reals (and the mirror statement for even indices and c ≥ 15/32).
- P4 (the bound): if every UCFun has a real c ∈ [0,1] above all its rational values (in particular if f(c) = S), then
  LLPO: for every row with at most one 1, all odd entries are 0 or all even entries are 0.
Not claimed: the converse (LLPO → attainment); that VR refutes attainment (it cannot: VR is consistent with
classical logic, where attainment holds); WKL or any stronger principle.
Sabotages, with their KIND:
- (a) one cluster (all humps at 1/4, no mirror): CLAIM FALSE for that family — its maximum point is computable
  (stay at 1/4 while the row is 0, jump to the first hump's peak, within ε_{j+2}), so no omniscience follows from it.
- (b) drop "at most one 1" from LLPO: CLAIM FALSE — classically attainment holds and the row 1,1,0,0,… has a 1 at
  an odd and at an even place, so the implication is refuted in the classical model.
- (c) keep slope 1 but fix every height at 1/16: CONSTRUCTION FAILS — a tent of height 1/16 does not fit band j for
  j ≥ 1 (width ε_{j+3}), and squeezing it in breaks the modulus: two points ε_{j+4} apart differ by 1/16.
Model run before the code (exact fractions, 20 000 rationals): fuel sufficiency 0 violations; Lipschitz 0
violations over 13 rows × 3000 pairs; argmax ε_{j+4} at 7/16, 9/16, 11/32, 21/32, … on the predicted sides.
- Outcome of addendum 38 (recorded after the code, 2026-12-18 ~13:59): P1 and P4 hold on the empty axiom list, with
  two deviations of FORM from the frozen text, named here. (i) LLPO is proved in its TWO-ROW form — rows α, β that do
  not both contain a 1 ⟹ α is all 0 or β is all 0 — with α feeding the cluster at 1/4 and β its mirror, instead of the
  odd and even places of one row with at most one 1. The two forms are interchangeable by interleaving; that
  equivalence is NOT proved in the module. (ii) P2 is proved as a lower bound (the act is at least ε_{t+4} at the
  peak), not as an equality — the bound is all P4 uses; P3 is proved at margin 1/64 instead of 1/32 (clu_near_half:
  at x ≥ 1/2 − 1/64 the cluster is at most 1/64, and 0 when band 0 is empty), and as rational bounds that no_dom
  turns into the real contradiction. Lean: VR/Numbers/RealsAttain.lean (VR dc9a303) — hump (P1), peak_l/peak_r (P2),
  clu_near_half (P3), llpo_of_dominate and llpo_of_attain (P4); `#print axioms` empty for each. A corrupted peak
  (ε_{t+3} for ε_{t+4}) is refused in Lean (no certificate) and in the Agda twin (QZ VR/Numbers/RealsAttain.agda,
  6218599, guard GREEN; UnequalTerms). Sabotages (a), (b), (c) were ARGUED, not run: no code for them exists. An
  earlier oral claim of this session, that one cluster at 1/2 already gives LLPO, was wrong — it is sabotage (a).

## Addendum 39, 2026-12-18 ~14:01 — VR: the one-row and the two-row LLPO are the same principle, frozen before code

Addendum 38's outcome names a gap: LLPO is proved in its two-row form (α, β not both with a 1 ⟹ α all 0 or β all 0),
the frozen text spoke of one row with at most one 1 (its even places all 0 or its odd places all 0), and the
equivalence was not proved. Claims, on the empty axiom list (added to VR/Numbers/RealsAttain.lean, section 7):
- P1 (`llpo_of_llpo1`): one-row ⟹ two-row. Interleave α, β (α n at n+n, β n at n+n+1) and keep only the FIRST 1 (a
  finite search below each place); that row has at most one 1; its first 1 at an even place is a 1 of α, at an odd
  place a 1 of β, and the two rows cannot both have one.
- P2 (`llpo1_of_llpo`): two-row ⟹ one-row, by the even and odd places of the row (two 1s at m+m and n+n+1 would be
  two different places).
- Hence the bound of addendum 38 holds in the one-row form as frozen (`llpo1_of_attain`).
Not claimed: anything beyond the two forms of LLPO; that LLPO fails in VR.
Sabotages, with their KIND (the lesson of 17.12: a failing PROOF is not a false CLAIM):
- (a) interleave without "keep the first 1": PROOF FAILS, claim stays true — the row has two 1s whenever α has two, so
  the hypothesis "at most one 1" cannot be supplied; P1 itself is unaffected.
- (b) drop "at most one 1" from the one-row form: CLAIM FALSE — the row 1,1,0,0,… has a 1 at place 0 and at place 1,
  so neither all even nor all odd places are 0; a refutation by evaluation, in every model.
- (c) in P2, drop "at most one 1" but keep the two-row hypothesis derived from it: CONSTRUCTION FAILS — the
  disjointness of the even and odd rows is exactly what "at most one 1" gives, nothing else supplies it.
- Outcome of addendum 39 (recorded after the code, 2026-12-18 ~14:07): P1 and P2 hold on the empty axiom list, and with them
  addendum 38's bound in its frozen one-row form (VR/Numbers/RealsAttain.lean §7, VR 610648d: llpo_of_llpo1,
  llpo1_of_llpo, llpo1_of_attain; `#print axioms` empty for each). Agda twin QZ 9e707ba, guard GREEN (there the odd
  place is suc (n + n): Prelude's + recurses on its first argument). Sabotage (a), PROOF FAILS, as predicted: with the
  plain interleaving the hypothesis "at most one 1" cannot be supplied — refused in Lean (type mismatch) and in Agda
  (UnequalTerms); P1 itself is untouched. (b) CLAIM FALSE, as predicted: the row 1,1,0,0,… refutes the unconditional
  form, proved on the empty axiom list (scratch, by evaluation at place 0 of both sides). (c) was ARGUED, not run.

## Addendum 40, 2026-12-18 ~15:31 — VR: the integral over [0,x] and over [a,b] is additive in the act, frozen before code

RealsIntegralLaws proves `∫₀¹(f+g) = ∫₀¹f + ∫₀¹g` and `∫₀¹(−f) = −∫₀¹f`; RealsBetween (addendum 17) leaves "additivity in f
over [a,b]" not claimed, and RealsIntegralUpTo has no such law for ∫₀ˣ. Claims, on the empty axiom list (added to
VR/Numbers/RealsBetween.lean), for acts F, G and any rationals x, a, b:
- P1 (`upTo_add`): ∫₀ˣ(F+G) ≈ ∫₀ˣF + ∫₀ˣG, term by term of the sequences (each term an exact rational equality,
  by induction on the refinement, as R_add does for [0,1]).
- P2 (`upTo_neg`): ∫₀ˣ(−F) ≈ −∫₀ˣF, the same way.
- P3 (`between_fadd`, `between_neg`): ∫ₐᵇ(F+G) ≈ ∫ₐᵇF + ∫ₐᵇG and ∫ₐᵇ(−F) ≈ −∫ₐᵇF, from P1, P2 by rearranging.
Not claimed: scalar multiples c·F (no UCFun of c·F is built in VR yet); real endpoints.
Sabotages, with their KIND:
- (a) claim ∫₀ˣ(F+G) ≈ ∫₀ˣF + 2·∫₀ˣG: CLAIM FALSE — F = 0, G = 1, x = 1 gives 1 against 2.
- (b) in P1's base step, drop G's term (claim the first cell of F+G equals F's alone): PROOF FAILS at that step, and
  the step itself is false (G = 1 at the cell); P1 is untouched.
- Outcome of addendum 40 (recorded after the code, 2026-12-18 ~15:36): P1–P3 hold on the empty axiom list (VR/Numbers/RealsBetween.lean,
  I5, VR 554a3d8: I_add, I_neg, upTo_add, upTo_neg, between_fadd, between_neg; `#print axioms` empty for each). Agda
  twin QZ 28fe190 (same file), guard GREEN. Sabotage (b), PROOF FAILS and the step is false, as predicted: the ring step
  "first cell of F+G = F's alone" is refused in Lean (csr_ring: normal forms differ) and in Agda (UnequalTerms).
  Sabotage (a) was ARGUED, not run (VR has no act c·F, so "2·∫G" is not even stated in VR — that is also why scalar
  multiples stay not claimed).

## Addendum 41, 2026-12-18 ~17:31 — VR: a rational multiple of an act, and the integral law for it, frozen before code

Addenda 11, 17 and 40 leave scalar multiples c·F not claimed: VR has no act c·F. Claims, on the empty axiom list (a new
module VR/Numbers/RealsIntegralSmul.lean), for an act F and a rational c given WITH a bound |c| ≤ 2^B (B and its proof
are data — the act needs them, since the modulus must absorb c):
- S1 (`smul`): c·F is an act, with modulus ω k = F.ω (k + B); the step is 2^B·ε_{k+B} = ε_k (qpow2_mul_eps).
- S2 (`R_smul`): every Riemann sum of c·F equals c times the sum of F, exactly, by induction on the refinement — and
  this step does NOT use the bound (stated on the raw sums, the bound appears only to build the act).
- S3 (`integral_smul`, `upTo_smul`, `between_smul`): ∫₀¹(c·F) ≈ c·∫₀¹F, ∫₀ˣ(c·F) ≈ c·∫₀ˣF, ∫ₐᵇ(c·F) ≈ c·∫ₐᵇF,
  with c·(real) as rmul (rofQ c).
Not claimed: a real multiplier; finding B from c (it is supplied); real endpoints.
Sabotages, with their KIND:
- (a) modulus ω k = F.ω k (no shift by B): CLAIM FALSE — F = identity, ω k = k, c = 4, x = 0, y = ε_k gives
  |c·(f x − f y)| = 4·ε_k > ε_k; the structure's field is then a false statement.
- (b) keep ω k = F.ω (k + B) but invoke F's modulus at k instead of k + B in the proof: PROOF FAILS (the bound
  2^B·ε_k does not close to ε_k), while S1 itself stays true.
- Outcome of addendum 41 (recorded after the code, 2026-12-18 ~17:45): S1–S3 hold on the empty axiom list
  (VR/Numbers/RealsIntegralSmul.lean, VR 641485b: smul, R_scale, I_scale, smul_f, integral_smul, upTo_smul,
  between_smul; `#print axioms` empty for each; VR/Guard.lean GREEN, 4805 constants; lake build VR VRClassical GREEN),
  first attempt. S2 as predicted: R_scale is stated for ANY act G with G.f x ≈ c·F.f x and takes no bound. Agda twin
  QZ 247f933, first attempt, guard GREEN. Sabotage (a), CLAIM FALSE, RUN not argued: in Lean the field "for all x, y
  in [0,1] within ε_0, 4·x and 4·y are within ε_0" is refuted at x = 0, y = 1 (rat_linarith reaches 1 ≤ 0 against
  qone_pos) — the identity act with c = 4 and unshifted modulus. Sabotage (b), PROOF FAILS as predicted, but at a
  different PLACE: it breaks before the bound — F's modulus at k cannot even be fed the hypothesis, because h is
  within ε_{F.ω (k+B)} and a UCFun modulus carries no monotonicity, so ε_{F.ω (k+B)} ≤ ε_{F.ω k} is not available.
  S1 itself stands proved.

## Addendum 42, 2026-12-18 ~18:22 — VR: the product's derivative f·h + g·f₂ as an act, and integration by parts, frozen before code

Addendum 21 (RealsProduct) leaves "f·h + g·f₂ is a UCFun (so no integration by parts)" not claimed. The obstacle
is data: VR proves every act bounded (ucf_bound) and every antiderivative bounded (antideriv_bounded) only as an
EXISTENCE in Prop, and a modulus is data — so the bounds must be supplied, as in addendum 41. Claims, on the empty
axiom list (a new module VR/Numbers/RealsProductUC.lean):
- P1 (`mul`): the product of two acts bounded by 2^BF and 2^BG on [0,1] (bounds as data) is an act, with modulus
  ω k = F.ω (k+1+BG) + G.ω (k+1+BF): |Δ(f·g)| ≤ |Δf|·2^BG + 2^BF·|Δg| ≤ ε_{k+1} + ε_{k+1} = ε_k.
- P2 (`ofDeriv`): a raw g with HasDeriv p g δ, |p| ≤ C on [0,1] and C+1 ≤ 2^B, is an act with values g and modulus
  ω n = δ 0 + (n + B) (local Lipschitz bound hasDeriv_lip, then lip_small; both orders of x, y by qle_total, no LEM).
- P3 (`prodDeriv`, `prodDeriv_antideriv`): with one B bounding F, F₂, g, h, the function f·h + g·f₂ is an act, and
  it is the derivative of g·h in VR's own sense (Antideriv), from product_rule.
- P4 (`integration_by_parts`): ∫₀¹(f·h + g·f₂) ≈ g(1)h(1) − g(0)h(0); and in split form
  ∫₀¹ f·h ≈ (g(1)h(1) − g(0)h(0)) − ∫₀¹ g·f₂ (integral_add).
Not claimed: the bounds found rather than supplied (they exist only in Prop); real multipliers; [a,b] endpoints.
Sabotages, with their KIND:
- (a) in P2 drop B, ω n = δ 0 + n: CLAIM FALSE — g x = 4x, p = 4, C = 4, B = 3, δ = 0: |g 0 − g 1|... at x = 0,
  y = ε_n, |4·ε_n| > ε_n, so the modulus field is false.
- (b) in P1 drop the +1, ω k = F.ω (k+BG) + G.ω (k+BF): PROOF FAILS at the last step (ε_k + ε_k ≤ ε_k is false),
  but the CLAIM is not refuted by this — e.g. F = x, G = 1 still satisfies it; no counterexample is predicted.
- Outcome of addendum 42 (recorded after the code, 2026-12-18 ~18:30): P1–P4 hold on the empty axiom list
  (VR/Numbers/RealsProductUC.lean, VR 3e0a4f9: pow2_succ_ge, qeps_le_one, UCFun.mul, ofDeriv, prodDeriv, prodDeriv_f,
  prodDeriv_antideriv, split_of_sum, integration_by_parts, integration_by_parts_split; `#print axioms` empty for each;
  Guard GREEN, 4817 constants; lake build VR VRClassical GREEN). In ofDeriv the bound C + 1 ≤ 2^(B+1) for C = 2^B
  needed a small lemma (pow2_succ_ge). Agda twin QZ 9b03b06, guard GREEN; one Agda trap met: the derivative's modulus
  had to be written out, since pow2 is not injective and the modulus could not be inferred. Sabotage (b), PROOF FAILS
  exactly where predicted: dropping the +1 leaves the last linear step without a certificate ("no certificate",
  goal |Δ(f·g)| ≤ ε_k), and no counterexample was claimed. Sabotage (a), CLAIM FALSE: the modulus field for g = 4x
  with ω n = n is refuted in Lean at n = 0, x = 0, y = 1 (the same refutation as addendum 41's (a)); that g = 4x meets
  the hypotheses (HasDeriv 4 (4x) with any δ, C = 4, C + 1 ≤ 2^3) is checked by hand, not in Lean.

## Addendum 43, 2026-12-18 ~18:31 — VR: the integral up to a REAL endpoint, frozen before code

Addenda 12, 17 and 40 leave real endpoints not claimed: ∫₀ˣ and ∫ₐᵇ exist for rational x, a, b only. Claims, on the
empty axiom list (a new module VR/Numbers/RealsUpToR.lean), for an act F and a real x whose terms lie in [0,1]:
- R1 (`upTo_cauchy`): the modulus of ∫₀^q is F.ω k UNIFORMLY in the rational q (extracted as a lemma from upTo).
- R2 (`I_lip`): at every depth n, |I_x − I_y| ≤ C·d whenever |x − y| ≤ d and −C ≤ f ≤ C on [0,1] (diff_band, both
  orders by qle_total).
- R3 (`upToR`): the diagonal n ↦ I_{x_n}(n) is a real, ∫₀ˣ f. Unlike addenda 41–42 the bound needs NOT be supplied:
  the Cauchy condition is a Prop, so ucf_bound's existence can be opened inside it.
- R4 (`upToR_respects`): equal reals give equal integrals — ∫₀ˣ is a function of the real x, not of its presentation.
- R5 (`upToR_rat`): at a rational q it is ∫₀^q (term by term). R6 (`betweenR`, `betweenR_add`): ∫ₐᵇ = ∫₀ᵇ − ∫₀ᵃ for
  real a, b, additive in the endpoints.
Not claimed: endpoints whose terms leave [0,1] (each term must be in [0,1]); FTC / Newton–Leibniz at real points.
Sabotages, with their KIND:
- (a) R4 without its hypothesis (any two reals x, y give equal ∫₀ˣ, ∫₀ʸ): CLAIM FALSE — F = 1, x = 0, y = 1 give 0 and 1.
- (b) in R3 take the x-modulus at k + B instead of k + 1 + B: PROOF FAILS (the two halves sum to ε_k + ε_k, not ε_k),
  and the CLAIM is not touched (R3 is a construction; a looser modulus only breaks this proof).
- Outcome of addendum 43 (recorded after the code, 2026-12-18 ~18:36): R1–R6 hold on the empty axiom list
  (VR/Numbers/RealsUpToR.lean, VR 82e9acf: I_lip, bound_eps, upToR, upToR_respects, upToR_rat, betweenR, betweenR_add;
  upTo_cauchy moved out of upTo's definition in RealsIntegralUpTo; `#print axioms` empty for each; Guard GREEN, 4826
  constants; lake build VR VRClassical GREEN). As predicted, no bound had to be supplied: ucf_bound and qexpr_bound
  are opened inside the Cauchy proof. One snag, not foreseen: diff_band speaks of (F.upTo y).seq n, which the
  linear solver treats as a different atom from F.I y 0 0 n until restated (change). Agda twin QZ 67a02d2, guard
  GREEN; a negative control (a copy with a wrong term) is rejected. Sabotage (b), PROOF FAILS where predicted: with
  the x-modulus at k + B the last linear step has no certificate. Sabotage (a), CLAIM FALSE, refuted in Lean: for
  F = 1, x = 0, y = 1 the two integrals differ (rat_linarith reaches 1 ≤ 0 against qone_pos).

## Addendum 44, 2026-12-18 ~19:31 — VR: the fundamental theorem at REAL points, frozen before code

Addendum 43 leaves FTC at real points not claimed. Claims, on the empty axiom list (appended to
VR/Numbers/RealsUpToR.lean), for an act F, reals x, y whose terms lie in [0,1], and k:
- F1 (`ftcR`): if for every n, x_n ≤ y_n and y_n − x_n ≤ ε_{ω k} (a hypothesis on the REPRESENTATIVES), then
  (F(x) − ε_k)·(y − x) ≤ ∫₀ʸ f − ∫₀ˣ f ≤ (F(x) + ε_k)·(y − x) as reals (rle, rmul, F(x) = onR), from ftc_seq term by
  term at depth n ≥ ω k: the real band is the rational band read along the diagonal.
- F2 (`ftcR_left`): the same with the base point y (F(y), y_n − x_n ≤ ε_{ω k + 1}), from ftc_seq_left.
Not claimed: hypotheses stated on the reals (x ≤ y and |y − x| ≤ δ as rle) instead of on representatives; Newton–
Leibniz at real points.
Sabotages, with their KIND:
- (a) F1 without the factor (y − x): (F(x) − ε_k) ≤ ∫₀ʸ f − ∫₀ˣ f: CLAIM FALSE — F = 1, x = y = 0, k = 1 give
  1/2 ≤ 0.
- (b) F1 with the witness N = 0 instead of ω k: PROOF FAILS (ftc_seq needs n ≥ ω k), the CLAIM is not touched.
- Outcome of addendum 44 (recorded after the code, 2026-12-18 ~19:35): F1 and F2 hold on the empty axiom list
  (VR/Numbers/RealsUpToR.lean, VR b6a741f: ftcR, ftcR_left; Guard GREEN, 4828 constants; lake build VR VRClassical
  GREEN). As predicted, each is the rational band ftc_seq / ftc_seq_left read term by term, with witness ω k
  (ω k + 1). One snag, the same as in 43: the rational band speaks of (F.upTo y_n).seq n, restated (change) as
  F.I y_n 0 0 n for the linear solver. Agda twin QZ (UR.ftcR, UR.ftcR-left), guard GREEN; the gap lemma needed its
  arguments written out (unsolved metas otherwise). Sabotage (b), PROOF FAILS where predicted: with N = 0 the call to
  ftc_seq is ill-typed (it needs n ≥ ω k). Sabotage (a), CLAIM FALSE, refuted in Lean: F = 1, x = y = 0, k = 1 give
  1 − ε_1 ≤ 0 + ε_2 eventually, i.e. 1/2 ≤ 1/4 (rat_linarith reaches 1 ≤ 0 against qone_pos).

## Addendum 45, 2026-12-18 ~20:31 — VR: the fundamental theorem at real points, hypotheses on the REALS, frozen before code

Addendum 44 states F1 with hypotheses on the representatives (x_n ≤ y_n and y_n − x_n ≤ ε_{ω k} for every n). Claim,
on the empty axiom list (appended to VR/Numbers/RealsUpToR.lean):
- F3 (`ftcR_real`): for an act F, reals x, y with terms in [0,1], and k: if x ≤ y and y − x ≤ ε_{ω k + 1} AS REALS
  (rle), the same band as F1 holds as reals. Proof plan: per target ε_j, open the bound C ≤ 2^B (ucf_bound,
  qexpr_bound; the conclusion rle is a Prop); take n past the witnesses of x ≤ y at ε_{j+2+B} and of y − x at
  ε_{ω k + 1} (so y_n − x_n ≤ ε_{ω k}); then by cases on the decidable order of the terms: x_n ≤ y_n — the rational
  band (ftc_seq); y_n < x_n — both sides are small: |I(x_n) − I(y_n)| ≤ C·ε_{j+2+B} (I_lip) and the product is at most
  (C + 1)·ε_{j+2+B} (qmul_abs_bound), together at most 3·ε_{j+2} ≤ ε_j.
Not claimed: the left form (base point y) on the reals; Newton–Leibniz at real points.
Sabotages, with their KIND:
- (a) F3 without x ≤ y: CLAIM FALSE — F = 1, x = 1, y = 0, k = 1: the lower band is (1 − ε_1)·(0 − 1) = −1/2 ≤ −1, false.
- (b) in the case y_n < x_n, the index j + B instead of j + 2 + B: PROOF FAILS (C·ε + (C+1)·ε reaches 2·ε_j + ε_{j+B},
  not ≤ ε_j), the CLAIM is not touched.
- Outcome of addendum 45 (recorded after the code, 2026-12-18 ~20:40): F3 holds on the empty axiom list
  (VR/Numbers/RealsUpToR.lean, VR a58ebb5: ftcR_real, with ftcR_real_step and the linear lemmas gap_lo, gap_hi;
  Guard GREEN, 4832 constants; lake build VR VRClassical GREEN). The proof went as planned: C ≤ 2^B opened inside the
  Prop; x_n ≤ y_n by ftc_seq, y_n < x_n by I_lip and qmul_abs_bound, at most 3·ε_{j+2} ≤ ε_j. Not foreseen: rat_linarith
  exceeds the default recursion depth on the final linear step (even as a stand-alone lemma with nine atoms), so
  gap_lo / gap_hi carry maxRecDepth 8000; omega was avoided (it brings propext). Agda twin QZ 6c4c2f3 (UR.ftcR-real),
  guard GREEN; two snags: a primed name in a certificate template breaks vrgen's tokenizer, and rc-qeps-anti's implicit
  indices must be written (pow2 is not injective). Sabotage (b), PROOF FAILS where predicted: with CE, e' ≤ ε_j and
  no 4·ε_{j+2} = ε_j the last linear step has no certificate. Sabotage (a), CLAIM FALSE, refuted in Lean: F = 1,
  x = 1, y = 0, k = 1 give 1/2 ≤ 1/8 at ε_3 (rat_linarith reaches 1 ≤ 0 against qone_pos).

## Addendum 46, 2026-12-18 ~20:50 — VR: Newton–Leibniz at REAL points, frozen before code

Addendum 19 proves ∫₀^x f ≈ g x − g 0 and ∫ₐᵇ f ≈ g b − g a for an antiderivative g (F.Antideriv g δ) at RATIONAL
points. Claims, on the empty axiom list (a new module VR/Numbers/RealsNLUpToR.lean), for reals with terms in [0,1]:
- G0 (`nl_upTo_seq`): the depth-n form of nl_upTo, uniform in the rational x: n ≥ δ k ⇒ |I_x(n) − (g x − g 0)| ≤ ε_k
  (moved out of nl_upTo, not copied).
- G1 (`g_lip`): x, y in [0,1], |x − y| ≤ d ≤ ε_{δ 0}, |f| ≤ C on [0,1] ⇒ |g x − g y| ≤ (C + 1)·d (Antideriv at k = 0,
  both orders).
- G2 (`gR`): n ↦ g(x_n) is a real for a real x — the bound is opened inside the Prop Cauchy condition, the x-modulus
  taken at δ 0 + k + B.
- G3 (`nl_upToR`): ∫₀ˣ f ≈ g(x) − g(0) as reals, from G0 term by term (no Lipschitz step needed: G0 is uniform).
- G4 (`nl_betweenR`): ∫ₐᵇ f ≈ g(b) − g(a) for real a, b. G5 (`gR_rat`): at a rational q, g(q).
Not claimed: g given only on reals; endpoints outside [0,1].
Sabotages, with their KIND:
- (a) G3 without the term g(0) (∫₀ˣ f ≈ g(x)): CLAIM FALSE — F = 1, g q = q + 1 (an antiderivative), x = 0: 0 ≈ 1.
- (b) G2 with the x-modulus at k + B (dropping δ 0): PROOF FAILS (the antiderivative's band needs y − x ≤ ε_{δ 0}),
  the CLAIM is not touched.
- Outcome of addendum 46 (recorded after the code, 2026-12-18 ~20:56): G0–G5 hold on the empty axiom list
  (VR/Numbers/RealsNLUpToR.lean, VR 4da4729: lip_of_band, g_lip, gR, nl_upToR, nl_betweenR, gR_rat; nl_upTo_seq moved
  out of nl_upTo in RealsNLUpTo; Guard GREEN, 4840 constants; lake build VR VRClassical GREEN). As predicted, G3 needed
  no Lipschitz step: nl_upTo_seq is uniform in the rational point, so ∫₀ˣ f ≈ g(x) − g(0) is G0 read along the
  diagonal; G1 is used only for gR's Cauchy condition (modulus at k + B + δ 0, the same number as predicted, summands
  reordered). One snag: rat_linarith needs qsub unfolded in EVERY hypothesis, products included, or the atoms differ.
  Agda twin QZ afa628c (nl-upTo-seq is a projection there: the witness is data), guard GREEN, at the first attempt.
  Sabotage (b), PROOF FAILS where predicted: with the modulus k + B the step ε_{k+B} ≤ ε_{δ 0} is ill-typed. Sabotage
  (a), CLAIM FALSE, refuted in Lean: F = 1 with the antiderivative g q = q + 1 (proved) and x = 0 give 0 ≈ 1.

## Addendum 47, 2026-12-18 ~21:30 — VR: the LEFT form of the fundamental theorem at real points, hypotheses on the reals

Addendum 45 gives F3 with base point x. Claim, on the empty axiom list (appended to VR/Numbers/RealsUpToR.lean):
- F4 (`ftcR_left_real`): x ≤ y and y − x ≤ ε_{ω k + 2} as reals give (F(y) − ε_k)(y − x) ≤ ∫₀ʸ f − ∫₀ˣ f ≤
  (F(y) + ε_k)(y − x). Plan: the case y_n < x_n of F3 does not use which point the value is taken at, only |value| ≤ C;
  it becomes one lemma (`small_case`) shared by F3 and F4 (F3's proof refactored, not copied); the case x_n ≤ y_n is
  ftc_seq_left with y_n − x_n ≤ ε_{ω k + 1} (from ε_{ω k + 2} twice).
Sabotages, with their KIND:
- (a) F4 with y − x ≤ ε_{ω k + 1} only: PROOF FAILS (eventually y_n − x_n ≤ ε_{ω k}, not the ε_{ω k + 1} that
  ftc_seq_left needs); the CLAIM itself may still be true — not decided here.
- (b) F4 with base value F(x) − 2 in place of F(y): CLAIM FALSE — F = 1, x = 0, y = ε_{ω 1 + 2} (constant reals),
  k = 1: the lower band (−1 − 1/2)·d ≤ d holds, so take the upper: d ≤ (−1 + 1/2)·d is false for d > 0.
- Outcome of addendum 47 (recorded after the code, 2026-12-18 ~21:35): F4 holds on the empty axiom list
  (VR/Numbers/RealsUpToR.lean, VR 9ce9ff1: ftcR_left_real, ftcR_left_real_step; small_case now shared by F3 and F4 —
  F3's proof refactored, not copied; Guard GREEN, 4843 constants; lake build VR VRClassical GREEN), at the first attempt.
  Agda twin QZ a54d803 (UR.small-case, UR.ftcR-left-real), guard GREEN, at the first attempt. Sabotage (a), PROOF FAILS
  where predicted: from y − x ≤ ε_{ω k + 1} the step to y_n − x_n ≤ ε_{ω k + 1} has no certificate (whether the
  weaker-hypothesis claim is true stays undecided, as frozen). Sabotage (b), CLAIM FALSE, refuted in Lean — with one
  change from the frozen instance: k = 0 and y = ε_2 = ε_{ω 0 + 2} instead of k = 1, y = ε_{ω 1 + 2}, so that the base
  value 1 − 2 + ε_0 is 0 and no product of two ε is needed; the upper band then reads ε_2 ≤ 0, false.

## Addendum 48, 2026-12-18 ~22:31 — VR: the bound 2^B FOUND, not supplied, frozen before code

Addenda 41 and 42 take |c| ≤ 2^B and |f| ≤ 2^B as data supplied by the caller, because qexpr_bound and ucf_bound
are ∃ in Prop (Lean; in Agda they are Σ, data, already). Claims, on the empty axiom list:
- K1 (`ibits`, `intExpr_bits`, RealsOp): for an integer a − b (a, b naturals of VR) the number B = O_inv(a + b) is
  computed, and −2^B ≤ a − b ≤ 2^B; intExpr_bound becomes a corollary (not a second proof).
- K2 (`qbits`, `qexpr_bits`): the same for a pre-rational, from its numerator (den ≥ 1); qexpr_bound a corollary.
- K3 (`ucfC`, `ucfC_spec`, RealsProduct): the C of ucf_bound as a definition; ucf_bound a corollary.
- K4 users: `smulQ c F` (c·F with B = qbits c) and `integral_smulQ`, no B supplied; `mulB F G` (F·G with the bounds
  qbits (ucfC F + …) found), no bounds supplied.
Not claimed: the SMALLEST B; bounds for real multipliers.
Sabotages, with their KIND:
- (a) K1 with B = O_inv a (ignoring b): CLAIM FALSE — e = 0 − 5 gives B = 0 and −1 ≤ −5 fails.
- (b) K2 without den ≥ 1 (one_le_den): PROOF FAILS (no certificate for num·1 ≤ 2^B·den), the CLAIM is not touched.
- Outcome of addendum 48 (recorded after the code, 2026-12-18 ~22:52): K1–K4 hold on the empty axiom list (VR 23988b1:
  ibits/intExpr_bits, qbits/qexpr_bits in RealsOp; ucfC/ucfC_spec in RealsProduct; RealsBits: ucf_pow2, smulQ,
  integral_smulQ, mulB, mulB_f; intExpr_bound, qexpr_bound, ucf_bound are now corollaries; Guard GREEN, 4856
  constants; lake build VR VRClassical GREEN). NOT at the first attempt: qexpr_bits first had no certificate because
  the hypothesis said pow2 (ibits q.num) and the goal pow2 (qbits q) — two names for one term are two atoms for
  rat/int_linarith; fixed by stating the hypothesis in the goal's name. Agda twin QZ (RealsBits, RealsOp, RealsProduct),
  guard GREEN, at the first attempt. Sabotage (a), CLAIM FALSE, refuted in Lean exactly on the frozen instance
  (a = 0, b = 5: ¬ −2^(O_inv 0) ≤ 0 − 5, by vleB and decide). Sabotage (b), PROOF FAILS where predicted: without
  one_le_den the upper half of qexpr_bits has no certificate.

## Addendum 49, 2026-12-19 ~08:47 — VR: Brouwer on the SQUARE, approximately, by Sperner (the curator's «да», 08:45)

Frozen before code. Over several sittings; each stage gets its outcome line here.
Shape. A 2D act is two rational functions f1, f2 of a rational point (x, y) with one modulus of uniform continuity on
[0,1]². If f maps the rational points of the square into the square, then for every k a RATIONAL point (p, q) of the
square with |f1(p,q) − p| ≤ ε_k and |f2(p,q) − q| ≤ ε_k is COMPUTED (a finite search, not an ∃ from LEM).
- S1 (combinatorics, Bool only): on the grid 0..n × 0..n, each cell cut by its diagonal into a lower and an upper
  triangle, labels in {0,1,2} with: bottom row in {0,1}, L(0,0) = 0, L(n,0) = 1; left column in {0,2}; right column in
  {1,2}; top row = 2. Then the xor over all triangles of "fully labelled" is TRUE (each triangle's xor of its {0,1}-doors
  is "fully labelled"; diagonals cancel; inner edges cancel by telescoping; only the bottom row's doors survive, whose
  xor is L(0,0) xor L(n,0)), and a search returns a fully labelled triangle.
- S2 (analysis): shrink f to f' = (1 − δ)f + δ·(½,½) with δ = ε_{k+2}, so that d' = f' − id points strictly inward on
  the boundary; label 0 if d'1 ≥ 0 ∧ d'2 ≥ 0, 1 if d'1 < 0 ∧ d'2 ≥ 0, 2 if d'2 < 0; the boundary conditions of S1 hold;
  in a fully labelled triangle of mesh ε_m (m from the modulus) each component of d' changes sign, so |d'| is small at
  its vertices, and |f − id| ≤ |f' − id| + δ.
- S3: the Agda twin.
Not claimed: an EXACT fixed point as a real (in 2D it is not expected without an omniscience principle — the 1D proof
used the order of the line); dimension ≥ 3; f with real values.
Sabotages, with their KIND:
- (a) S2 without the shrink (f itself): PROOF FAILS — on the top row d2 = 0 is possible, so labels 0, 1 appear there and
  the "top row = 2" condition of S1 is not available; the CLAIM (approximate Brouwer) is untouched.
- (b) S1 without the top-row condition: CLAIM FALSE — n = 1, L(0,0) = 0, L(1,0) = 1, L(0,1) = 0, L(1,1) = 1: lower
  {0,1,1}, upper {0,0,1}, no fully labelled triangle; to be refuted in Lean by evaluation.
- Outcome of addendum 49, STAGE S1 (recorded after the code, 2026-12-19 ~08:53): S1 holds on the empty axiom list
  (VR a309d96, VR/Numbers/Sperner.lean: tri_parity, cell_eq, total, odd_full, sperner with findI/findJ computed;
  Guard GREEN, 4943 constants; lake build VR VRClassical GREEN). Not at the first attempt in the axiom sense: the
  first version compiled but carried propext — MEASURED source: definitions by cases with a wildcard `_` over
  overlapping patterns (door, full, is1); with every table written out, []. Agda twin QZ 276ad0c (second attempt:
  bx-true needed its second argument split), guard GREEN. Sabotage (b), CLAIM FALSE, refuted in Lean exactly on the
  frozen instance (n = 1, L(0,·) = 0, L(1,·) = 1: no triangle is fully labelled; the refutation file itself carries
  propext — a scratch negation, not part of the library). Sabotage (a) belongs to S2, open.
- Outcome of addendum 49, STAGES S2 + S3 (recorded after the code, 2026-12-19 ~09:55): approximate Brouwer on the
  square holds on the empty axiom list (VR 0f0689b, VR/Numbers/RealsBrouwer2.lean: UCFun2, boundary, osc, tri_near,
  afp_near, unshrink, brouwer2 — afp k COMPUTED by the Sperner search; Guard GREEN, 5012 constants; lake build VR
  VRClassical GREEN). Not at the first attempt: (1) a missing import (qeps_le_one), (2) the final rat_linarith
  exceeded the recursion depth — split into the lemma unshrink with six atoms. Shape exactly as frozen (shrink
  ε_{k+2}, labels by the signs of d', label-0 vertex, |f − id| ≤ |d'| + ε_{s+1}). Agda twin QZ 90eaa36, guard GREEN,
  after: clashing names from an open import; untyped tuples in where-blocks (memory cap); implicit '_' arguments that
  sent the conversion into the canonical rationals (a 30-minute timeout) — all arguments explicit and a cell lemma
  over variables I, J: the module checks in about a second. Sabotage (a), PROOF FAILS where predicted: without the
  shrink, f ≤ 1 and x ≈ 1 do not give f − x < 0 (no certificate for 1 ≤ 0); the claim untouched.

## Addendum 50, 2026-12-19 ~14:05 — VR: the EXACT fixed point on the square costs LLPO (the curator, 13:55: «То, что нам лучше. Нас не останавливают трудности.»)

Frozen before code. Over several sittings; each stage gets its outcome line here.
Why this one. In 1D VR has the exact fixed point free (RealsBrouwer: the sign of a rational is decidable, bisection);
classically (real values at rationals) already 1D costs LLPO. Addendum 49 gave the square approximately. The question
is whether VR's split is by DIMENSION: 2D exact costs an omniscience principle.
Shape. P_fix: every 2D act F (UCFun2) mapping the rational points of the square into the square has a real point
c = (c1, c2) (regular sequences, approximants in the square) whose approximants' displacement tends to 0:
∀k ∃N ∀n ≥ N, |f1(c_n) − c1_n| ≤ ε_k ∧ |f2(c_n) − c2_n| ≤ ε_k. THEOREM: P_fix → LLPO (two-row form of RealsAttain).
(An exact fixed point F(c) = c implies this displacement form; so the hypothesis is the weaker one and the theorem the
stronger. The extension onR of 2D acts is not built here.)
Construction for two rows α, β: s(y) = y² − ½; g_t(s) = max(0, min(ε_{t+2} − s, ε_{t+2} + s));
A_α(y) = max over t < 2·fuel(y) + 2 of [α t]·g_t(s(y)); f1 = x − A_α(y)·x + A_β(y)·(1 − x); f2 = y − s(y)/4.
The fixed line is y = 1/√2: NO rational point on it, and quantitatively none near it — that is what keeps the max finite.
- S1 (arithmetic): for every rational y, |y² − ½| ≥ ε_{2·fuel(y)+1}: √2 is irrational (2p² ≠ q² for q ≠ 0, by descent),
  integers are discrete, den ≤ 2^fuel. New brick: VR has no irrationality of √2 (searched VR/, QZ/VR, QZ/Q).
- S2 (the act): terms t ≥ 2·fuel(y) + 2 vanish at y (by S1), so A is a finite max; one modulus for (f1, f2); the act maps
  the square into the square (f1 = x(1 − A_α − A_β) + A_β with A ≤ ¼; f2 ∈ [⅛, ⅞]).
- S3 (the cost): from P_fix for this act: decide c1_n ≤ ½ at one late n; if then β fired at t, α never fires, A_α = 0,
  y-fixedness gives |s| ≤ 4ε_k, so g_t ≥ ε_{t+3} and f1 − x ≥ ε_{t+3}·(3/8) > ε_k at late approximants — contradiction;
  symmetric for c1_n > ½ and α. So one row is all zeros: LLPO.
- S4: the Agda twin.
Not claimed: the converse (LLPO → exact 2D fixed points); that VR refutes P_fix (it cannot: classical models);
dimension ≥ 3; the equivalence of the displacement form with F(c) = c (not formalized).
Expected trouble: S1's descent (Nat/V arithmetic without propext — omega, simp and Nat.mul_assoc are known carriers);
S2's modulus (y² is 2-Lipschitz on [0,1], products with x).
Sabotages, with their KIND:
- (a) the fixed line RATIONAL (f2 = y − (y − ½)/4, terms g_t(y − ½)): the S2 vanishing lemma "g_t = 0 at y for
  t ≥ 2·fuel(y) + 2" is FALSE at y = ½ (every term equals ε_{t+2} > 0) — CLAIM FALSE (of that lemma), to be refuted in
  Lean at the concrete t; the theorem P_fix → LLPO untouched.
- (b) f2 = y − 4·s(y) (slope 4 for ¼): "maps the square into the square" is FALSE — CLAIM FALSE, f2(0,0) = 2, by
  evaluation in Lean.
- Outcome of addendum 50, STAGES S1–S3 (recorded after the code, 2026-12-19 ~14:31): the theorem holds on the empty axiom
  list (VR 7f55ca8, VR/Numbers/RealsFix2.lean: sq2_descent, sq_half_gap, fixAct, fixAct_maps, cost_right, cost_left,
  llpo_of_fix2 — 16 public theorems on []; Guard GREEN, 5093 constants; lake build VR VRClassical GREEN). Shape exactly as
  frozen. Attempts: S1 at the first (the descent on VRObj with vr_ring; no Nat lemma, no propext); S2 at the third
  (qmx had to be made locally irreducible again — whnf timeouts; the modulus's long sums overflowed rat_linarith and
  were split into close_sub_add / close_mono); S3 at the first. A FALSE statement in the freeze, corrected: "VR has no
  irrationality of √2 (searched VR/, QZ/VR, QZ/Q)" — QZ HAD it (research/qz/Sqrt2.lean and Q/Sqrt2.agda, 2026-11-28,
  over the canonical rationals); the search pattern missed it ("sqrt" was searched in VR only). VR's copy on VRObj is
  still new to VR. Sabotages, both CLAIM FALSE as predicted, refuted in Lean on [] (scratch file, not in the library,
  sha256 fa1eb81e5e173ce7…): (a) the rational line — at y = ½ the tent of every place is ε_{t+2} > 0; (b) slope 4 —
  f2(0) = 2. Measured on the way: rat_linarith on a hypothesis holding the irreducible gt runs without end; chaining
  through qle_trans first and clearing it ends in a second.
- Outcome of addendum 50, STAGE S4 (recorded after the code, 2026-12-19 14:53): the Agda twin holds (QZ 4451e8f,
  VR/Numbers/RealsFix2.agda from tools/gen/RealsFix2.agda.in: sq2-descent, sq-half-gap, fixAct, fixAct-maps, cost-right,
  cost-left, llpo-of-fix2 : PFix2 → LLPO; --safe --without-K --exact-split; Everything.agda; 67 Crosswalk rows, five
  Lean-only / inlined; tools/guard.sh GREEN). Shape as in Lean. Measured on the way: untyped where-bindings with
  intLe-of-intEq _ _ left unsolved constraints (fixed by typed bindings with explicit arguments); rc-qeps-anti needs its
  implicit indices given where the target is a successor of a variable (inversion of vmul hit depth 50); four linear
  certificates were first written with an inequality in the wrong direction, each refused by HiGHS before Agda saw it.

## Addendum 51, 2026-12-19 14:55 — VR: 2D acts on REAL points, and the cost of addendum 50 for the equation F(c) = c (by the hourly trigger «закрываем дыры»)

Frozen before code. The hole: addendum 50 proved the cost for the DISPLACEMENT form and wrote "the equivalence with
F(c) = c — not formalized". A reader takes "exact fixed point" to mean F(c) = c as reals; the theorem must say that.
Shape (VR/Numbers/RealsFix2.lean, appended, or a new RealsFix2R.lean if the file grows past reading):
- R1 (the extension): for F : UCFun2 and reals c1, c2 with approximants in the unit interval, on1 F c1 c2 hu and
  on2 F c1 c2 hu are reals: seq n = f1 (c1_n, c2_n) (resp. f2), Cauchy at k from the moduli of c1, c2 at ω k (one N
  for both: their sum). Same shape as UCFun.onR in 1D.
- R2 (well-defined on reals): c1 ≈ c1', c2 ≈ c2' (rEq), all approximants in the unit interval ⟹ on1 c ≈ on1 c' and
  on2 c ≈ on2 c'. So "F(c) = c" is a property of the real point, not of the chosen sequences.
- R3 (the equivalence): IsFix2 F c1 c2 ⟺ ∃ hu, rEq (on1 F c1 c2 hu) c1 ∧ rEq (on2 F c1 c2 hu) c2. Near-definitional
  (both say: eventually within ε_k, componentwise; the only work is one N for two components).
- R4 (the cost for the equation): PFixR — every act mapping the square into the square has a real point with
  F(c) = c as reals — implies LLPO; via R3 and llpo_of_fix2.
- R5: the Agda twin.
Not claimed: the converse (still the fan theorem's territory, not VR's); dimension ≥ 3; real points with approximants
OUTSIDE the square (the act's modulus speaks only inside).
Expected trouble: none of substance; the dependent unit hypothesis inside ∃ (Lean: ∃ hu : …, Prop — fine on []);
in Agda Σ over a function type.
Sabotages, with their KIND:
- (a) R1 without the unit hypothesis: "f1 along ANY real pair is a real" is FALSE — CLAIM FALSE. Witness: the act
  f1 x y = 0 if x ≤ 1, 1 otherwise (a legal UCFun2: its modulus speaks only for x in [0,1], where f1 = 0), f2 = 0;
  c1_n = 1 + (−1)^n·ε_n (a real, equal to 1); f1(c1_n) alternates 0, 1 — not Cauchy at k = 1. To be refuted in Lean.
- (b) R4 with only the x-equation (drop rEq on2 c2): the proof FAILS at sq_small (no bound on |y² − ½|) — PROOF FAILS;
  no claim about the truth of the weakened statement.
- Outcome of addendum 51 (recorded after the code, 2026-12-19 15:01): holds on the empty axiom list, all stages at the
  first attempt. VR 15c3630 (RealsFix2 §5 — appended, the file stays readable: UCFun2.on1/on2, on_respects,
  isFix2_iff_fixR, fixR_respects, PFixR, llpo_of_fixR; 6 new #print axioms, all []; Guard 5107 constants; lake build VR
  VRClassical GREEN). Agda QZ 169c2d4 (isFix2-to-fixR / fixR-to-isFix2 as the two directions; 10 Crosswalk rows;
  tools/guard.sh GREEN). Shape exactly as frozen; the "expected trouble" did not appear. Sabotage (a) CLAIM FALSE as
  predicted, refuted in Lean on [] (scratch, not in the library, sha256 4d38f2671289547f…): the act stepF (0 on x ≤ 1,
  1 beyond) along the real wobR (1 ± ε_n alternately) — f1 at dbl N and dbl N + 1 is 1 and 0, not within ε_1.
  Sabotage (b) NOT RUN: recorded as argued (the only route to |y² − ½| goes through the y-equation), not measured.

## Addendum 52, 2026-12-19 16:54 — VR: Brouwer on the CUBE, approximately, by Sperner in 3D (the curator, 16:53: «Да делай все своим темпом»)

Frozen before code. Over several sittings; each stage gets its outcome line here.
Shape. A 3D act is three rational functions f1, f2, f3 of a rational point (x, y, z) with one modulus of uniform
continuity on [0,1]³. If f maps the rational points of the cube into the cube, then for every k a RATIONAL point p of
the cube with |f_i(p) − p_i| ≤ ε_k for i = 1, 2, 3 is COMPUTED (a finite search, not an ∃ from LEM).
- S1 (combinatorics, Bool only; new module VR/Numbers/Sperner3.lean, reusing Sperner.lean for the bottom face):
  grid 0..n³; each cube cut into the 6 Kuhn (Freudenthal) tetrahedra v, v+e_a, v+e_a+e_b, v+(1,1,1) over the orders
  (a, b, c) of the axes — they sit around the main diagonal, consecutive ones share a face containing it, and every
  square face is cut by its (0,0)→(1,1) diagonal, the same for both cubes that share it. Labels 0..3.
  * tetra parity: "fully labelled" (0,1,2,3) = xor over its 4 faces of "face labelled exactly 0,1,2";
  * per cube: the 6 internal faces cancel in a cycle; the cube's value = xor over its 6 square faces of the square's
    two triangles; * over the grid: square faces cancel by telescoping in x, y, z (a triple xor-Fubini);
  * boundary (from d' pointing strictly inward): x=0 → no 1; x=n → no 0; y=0 → no 2; y=n → no 0, 1; z=0 → no 3;
    z=n → only 3. Then every face but the bottom contributes nothing, and the bottom (z = 0) IS the 2D Sperner instance
    of addendum 49 (same diagonals), whose xor is TRUE (Sperner.odd_full). So the xor over all tetrahedra is TRUE and a
    search returns a fully labelled one.
- S2 (analysis; new RealsBrouwer3.lean, shaped as RealsBrouwer2): shrink f' = (1 − δ)f + δ·(½,½,½), δ = ε_{k+2};
  label 0 if d'1, d'2, d'3 ≥ 0; 1 if d'1 < 0 ∧ d'2, d'3 ≥ 0; 2 if d'2 < 0 ∧ d'3 ≥ 0; 3 if d'3 < 0. In a fully labelled
  tetrahedron of mesh ε_m every component of d' takes both signs, so it is small at its vertices; |f − id| ≤ |f' − id| + δ.
- S3: the Agda twins of both modules.
Not claimed: an exact fixed point (addendum 50: already 2D exact costs LLPO); dimension ≥ 4 or general n (the
induction over dimension is not attempted: one dimension more, written out); triangulations other than Kuhn's.
Expected trouble: the cube identity's size (Bool cases grow as 2^vars — the plan keeps each identity ≤ ~12 variables
by cancelling the 6 internal faces as a cycle); labels written as full tables (a wildcard over an overlap brings
propext — measured 19.12); the triple xor-Fubini; in Agda, explicit arguments everywhere (lessons of 49).
Sabotages, with their KIND:
- (a) cut neighbouring cubes with OPPOSITE face diagonals (Kuhn on even i, its mirror on odd i): the telescoping step
  "a square face counts the same from both of its cubes" is not available — PROOF FAILS; the claim (a fully labelled
  tetrahedron exists) is untouched (Sperner holds for every triangulation).
- (b) S1 without the top condition (z=n → only 3): CLAIM FALSE — n = 1, bottom (0,0,0)=0, (1,0,0)=1, (0,1,0)=2,
  (1,1,0)=2 and the top copied from the bottom: every other boundary condition holds, the label 3 never occurs, so no
  tetrahedron is fully labelled; to be refuted in Lean by evaluation.
- Outcome of addendum 52, STAGE S1 (recorded after the code, 2026-12-19 17:03): S1 holds on the empty axiom list
  (VR 666932f, VR/Numbers/Sperner3.lean: tetra_parity, cube_eq, total3, bot_boundary, odd_full3, sperner3 — 7 #print
  axioms, all []; Guard 5203 constants; lake build VR VRClassical GREEN). Shape as frozen; the bottom face is literally
  Sperner's square grid (bot L = cv ∘ L(·,·,0)), odd_full reused. Attempts: two — the first had one rewrite landing on
  the wrong sum in total3 (fixed by explicit arguments). The cube identity, MEASURED: cancelling the six inner faces
  as a cycle kept every Bool identity at ≤ 12 variables (4096 cases: 20 s, 0.84 GB). Sabotage (b) CLAIM FALSE as
  predicted, refuted in Lean on [] by evaluation (scratch, not in the library, sha256 905d7e8891b8d51d…): with the top
  copied from the bottom all other conditions hold and the parity is false, no tetrahedron full. Sabotage (a) NOT RUN —
  recorded as argued (PROOF FAILS kind; nothing to evaluate).
- Outcome of addendum 52, STAGE S2 (recorded after the code, 2026-12-19 17:12): S2 holds on the empty axiom list
  (VR 90df145, VR/Numbers/RealsBrouwer3.lean: boundary3, osc3, tet_near, pick_near, afp3_near, brouwer3 — 8 #print
  axioms, all []; Guard 5268 constants; lake build VR VRClassical GREEN). Shape as frozen: shrink with δ = ε_{k+2}
  (written f − δf + δ/2, the same map), the four labels exactly as frozen, |f_i − x_i| ≤ ε_k at the computed rational
  point afp3 k, grid exponent (k+3) + ω(k+3) as in 2D. Attempts: four. The trouble was NOT the one expected: the
  six-way case split, run on the FOUND indices (find3I … = a search), exhausted the per-declaration heartbeat budget
  (whnf tried to compute the search while matching); stating the case split for FREE indices (pick_near) and
  substituting the found ones afterwards made it cheap (19 s whole file). No sabotage was frozen for S2.

## Addendum 53, 2026-12-19 18:29 — VR: Brouwer in EVERY dimension n, approximately, by Sperner in nD (the curator, 18:24: «Общий n-мерный Брауэр … берись»)

Frozen before code. Over several sittings; each stage gets its outcome line here.
Shape. An nD act is n rational component functions of a rational point (a list of n coordinates) with one modulus
of uniform continuity on [0,1]^n. If it maps the rational points of the cube into the cube, then for every n and k a
RATIONAL point p of the cube with |f_c(p) − p_c| ≤ ε_k for every c < n is COMPUTED (a finite search, no ∃ from LEM).
One theorem for all n (induction on n), not one file per dimension.
- N1 (per-simplex parity, Bool + Nat counts): a list of n+2 labels, each ≤ n+1: "covers 0..n+1" = xor over the
  n+2 facets (drop one entry) of "covers 0..n". Proof by counting: with cnt_t ≥ 1 for t ≤ n and Σ cnt = n+2, every
  cnt_t ∈ {1,2} for t ≤ n and cnt_{n+1} ∈ {0,1}; a facet covers iff the dropped value has cnt ≥ 2 or is n+1; grouped
  by value the xor is odd(cnt_{n+1}).
- N2 (combinatorics of the grid, no permutations): the triangulation is built RECURSIVELY by prisms — a simplex
  τ = [w0..wm] of the (n−1)-grid and a layer k give the m+1 simplices (k,w0)..(k,wp),(k+1,wp)..(k+1,wm). Chains are
  lists of simplices, compared by "every xor-sum agrees" (∀ g). Prism formula: ∂P_k τ ~ τ×k + τ×(k+1) + P_k(∂τ)
  (induction on τ). Grid G_0 = one point, G_{n+1} = ⋃_k P_k(G_n); then ∂G_{n+1} ~ G_n×0 + G_n×N + ⋃_k P_k(B_n) =: B_{n+1}
  (layers telescope), every simplex of B_n on one face x_c ∈ {0, N}. Boundary conditions (head coordinate ↔ label n):
  x_c = 0 → label ≠ c, x_c = N → label ≥ c, labels ≤ n. Then the bottom is the (n−1)D instance (induction), the top
  has no label 0, every side face misses a label ≤ n: the xor over G_n of "fully labelled" is TRUE; a list search
  returns a fully labelled simplex, whose vertices lie in one unit box.
- N3 (analysis): shrink as in 2D/3D; label = n − (first position with d' < 0), else 0; in the found simplex the
  label-0 vertex has 0 ≤ d'_c ≤ η for every c; brouwerN.
- N4: Agda twins of all three.
Not claimed: an exact fixed point (doп.50: already 2D costs LLPO); a bound on the search (G_n has N^n·n! simplices);
that the prism triangulation IS Kuhn's (only what the proof needs: the boundary formula and unit-box locality); f
with real values.
Expected trouble: Nat arithmetic on [] (MEASURED 19.12: core Nat.add_left_cancel, Nat.add_right_cancel,
Nat.le_of_add_le_add_left carry propext → own cancellation; no omega); the counting lemma is the longest piece; the
heartbeat trap of addendum 52 on found objects (state for free variables, substitute last); in Agda, explicit
arguments and no variable named like a constructor.
Sabotages, with their KIND:
- (a) N1 without the length condition: CLAIM FALSE — labels [0,1,1] (n = 0): they cover 0..1, but the facets
  [1,1], [0,1], [0,1] give false ⊕ true ⊕ true = false; to be refuted in Lean by evaluation.
- (b) one simplex per prism (only p = 0): CLAIM FALSE — the prism formula fails already for an edge τ = [a,b]; to be
  refuted by evaluation with an indicator g.
- (c) drop "x_c = N → label ≥ c" for c = n only (the top): CLAIM FALSE for n = 1 (N = 1, labels 0, 0) — no simplex
  is fully labelled; by evaluation.
- Outcome of addendum 53, STAGES N1–N3 (recorded after the code, 2026-12-19 18:48): all three hold on the empty axiom list
  (VR 03a409b, VR/Numbers/SpernerN.lean: group, pick_cov, parity, prism_formula, boundary, G_cell, side_at, side_of,
  Bd_face, odd_full, spernerN; VR/Numbers/RealsBrouwerN.lean: labF_pos, box_closeL, boundaryN, near, afpN_near,
  brouwerN — 17 #print axioms, all []; Guard 5554 constants; lake build VR VRClassical GREEN). One theorem for all n,
  shape as frozen: N1 by counting (cnt, a range sum, own cancellation; no case table); N2 by prisms, chains compared by
  xor-sums over every test g, the grid's boundary face by face, cells = n+1 corners of one unit box; the search is a
  plain first-match over the list (findCell), N3 takes the first label-0 vertex of the found cell. Attempts: N1 five
  compile rounds, N2 seven, N3 four. Trouble NOT the one expected: no heartbeat trap this time; instead core
  Nat.succ_ne_zero carries propext (MEASURED, a lemma about c+1+d ≠ 0 inherited it; replaced by Nat.noConfusion), and
  one rw [Nat.zero_add] silently missed while the label function was still an implicit hole (fixed by naming it).
  Sabotages (a), (b), (c): CLAIM FALSE as predicted, all three refuted by evaluation (scratch, not in the library,
  sha256 da81a9e6b8ed8eeb…): (a) cov true, facet xor false; (b) with one simplex per prism the indicator of the bottom
  edge gives false vs true, the real prism gives true = true; (c) n = 1, N = 1, labels 0, 0: the xor is false. Live
  search (sha256 e5009741fc325bb2…), the map x ↦ 1 − x on Nat grids: n = 3, N = 6 (1296 cells) and n = 4, N = 4 (6144
  cells) each return the centre cell with labels 0..n in 1.5 s. Boundary, MEASURED: the same search through the VR
  rationals (unary integers) overflows the interpreter's stack (deep recursion in VR.vadd) already at n = 2, N = 4 —
  "computed" holds in the definitional sense (no choice, a total function), not as a practical evaluator. N4 (Agda) open.
- Outcome of addendum 53, STAGE N4 (recorded after the code, 2026-12-19 18:57): the Agda twins hold (QZ baee418, pushed:
  VR/Numbers/SpernerN.agda hand-written; VR/Numbers/RealsBrouwerN.agda from tools/gen/RealsBrouwerN.agda.in, two
  Farkas certificates; Everything.agda, 140 Crosswalk rows, every target resolved; tools/guard.sh GREEN, --safe
  --without-K --exact-split). Differences of form, not of content: c + 1 + d is written suc (c + d) (Agda's + recurses
  on the left); add_rcancel becomes a left cancellation; labF shifts the test instead of carrying a start index.
  Attempts: SpernerN three check rounds, RealsBrouwerN four; the one Agda trap met was with-abstraction rewriting the
  types of earlier hypotheses (h : neg 0 ≡ false became true ≡ false in the branch) — used directly.
