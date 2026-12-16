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
