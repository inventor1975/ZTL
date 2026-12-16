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
