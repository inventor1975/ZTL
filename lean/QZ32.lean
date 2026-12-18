import QZ29

/-!
# QZ32 — the probability on the stabilizer path: exact steps of the trace. Zero axioms.

(2026-12-18, the curator: «Да делай, что можно» — the second queue of holes, item A. Written with AI: Logic2.
Predicted before the code: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 37.)

THE GAP. QZ/FINDINGS.md (30.11): "Still open: no certificate of a probability on the stabilizer path". QZ29 follows
the trace of k·e (k what is known, e a claim's member so far) but only proves it NOT ZERO; it names what is missing:
"trc (k·e) is trc k / 2^m on the rows that agree and 0 on the others — a count the kernel is not asked for yet".
Here the same steps are proved as EXACT equalities, over any ordered field of the kernel:

  `start_eq`   trc (k·⊤) = trc k
  `half_eq`    D·D = 1, D commutes with k and with e, D anticommutes with G  →  trc (k·(e∧z)) + trc (k·(e∧z)) = trc (k·e)
  `keep_eq`    (k·e)·G = k·e     →  trc (k·(e∧z)) = trc (k·e)        (the question is already settled "+")
  `zero_eq`    (k·e)·G = −(k·e)  →  trc (k·(e∧z)) = 0                (settled "−": the row is dead)
  `chain_eq`   a certificate of start / half / keep steps with h halvings:  2^h · trc (k·e) = trc k
  `dead_eq`    a certificate that took one zero step, then any half / keep steps:  trc (k·e) = 0
So the Born weight of a row, trc (k·e) / trc k, is 1/2^h or 0 — the count the stabilizer writer reports.

NOT HERE. The sum over rows (the claim's probability as a sum of row weights — the writer adds them), that the rows
partition the identity, and any state that is not a stabilizer document.
-/

namespace QZ32
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W QZ28 QZ29

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l)

/-- h doublings: `twoPow h x` is 2^h · x -/
def twoPow : Nat → α → α
  | 0, x => x
  | h + 1, x => twoPow h (F.add x x)

theorem twoPow_congr (h : Nat) {x y : α} (e : x = y) : twoPow F h x = twoPow F h y := by rw [e]

include hn in
/-- the trace of k·(e·z) is the trace of (k·e)·z -/
theorem trc_assoc (k e z : Mat α) :
    trc F l (matMul F l k (matMul F l e z)) = trc F l (matMul F l (matMul F l k e) z) :=
  (trc_congr F l (mat_assoc F l hn k e z)).symm

/-- P1: the start -/
theorem start_eq (k : QZ12.Proj F l hn) :
    trc F l (matMul F l k.1 (QZ12.projLat F I l hn).top.1) = trc F l k.1 :=
  trc_congr F l ((matAlg F l hn).mul_one k.1)

/-- P2: an independent question HALVES the weight exactly -/
theorem half_eq {k e z : QZ12.Proj F l hn} {G D : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) (hz : Has F l hn z G)
    (dd : meq l (matMul F l D D) (matOne F)) (dk : Comm (matAlg F l hn) D k.1) (de : Comm (matAlg F l hn) D e.1)
    (dg : Anti F l D G) :
    F.add (trc F l (matMul F l k.1 (pm F l hn e z c).1)) (trc F l (matMul F l k.1 (pm F l hn e z c).1)) =
      trc F l (matMul F l k.1 e.1) := by
  have h := half_trc F l hn hz dd (QZ27A.comm_mul_r (matAlg F l hn) (mat_assoc F l hn) dk de) dg
  show F.add (trc F l (matMul F l k.1 (matMul F l e.1 z.1))) (trc F l (matMul F l k.1 (matMul F l e.1 z.1))) = _
  rw [trc_assoc F l hn]
  exact h

/-- (k·e)·z + (k·e)·z = k·e + (k·e)·G, entrywise -/
theorem dbl_z {k e z : QZ12.Proj F l hn} {G : Mat α} (hz : Has F l hn z G) :
    meq l (matAdd F (matMul F l (matMul F l k.1 e.1) z.1) (matMul F l (matMul F l k.1 e.1) z.1))
      (matAdd F (matMul F l k.1 e.1) (matMul F l (matMul F l k.1 e.1) G)) :=
  (matAlg F l hn).trans ((matAlg F l hn).symm ((matAlg F l hn).mul_add _ z.1 z.1))
    ((matAlg F l hn).trans ((matAlg F l hn).mul_congr ((matAlg F l hn).refl _) hz)
      ((matAlg F l hn).trans ((matAlg F l hn).mul_add _ (matOne F) G)
        ((matAlg F l hn).add_congr ((matAlg F l hn).mul_one _) ((matAlg F l hn).refl _))))

/-- P3: a question already settled "+" KEEPS the weight -/
theorem keep_eq {k e z : QZ12.Proj F l hn} {G : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) (hz : Has F l hn z G)
    (fx : meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1)) :
    trc F l (matMul F l k.1 (pm F l hn e z c).1) = trc F l (matMul F l k.1 e.1) := by
  have e1 : meq l (matMul F l (matMul F l k.1 e.1) z.1) (matMul F l k.1 e.1) := fun i j hi hj => by
    have h2 := dbl_z F l hn (k := k) (e := e) hz i j hi hj
    have h3 := fx i j hi hj
    exact dbl_cancel F (h2.trans (by show F.add _ _ = _; rw [h3]))
  show trc F l (matMul F l k.1 (matMul F l e.1 z.1)) = _
  rw [trc_assoc F l hn]
  exact trc_congr F l e1

/-- P4: a question settled "−" KILLS the row -/
theorem zero_eq {k e z : QZ12.Proj F l hn} {G : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) (hz : Has F l hn z G)
    (fx : meq l (matMul F l (matMul F l k.1 e.1) G) (negM F (matMul F l k.1 e.1))) :
    trc F l (matMul F l k.1 (pm F l hn e z c).1) = F.zero := by
  have e1 : ∀ i j, List.Mem i l → List.Mem j l → matMul F l (matMul F l k.1 e.1) z.1 i j = F.zero :=
    fun i j hi hj => by
      have h2 := dbl_z F l hn (k := k) (e := e) hz i j hi hj
      have h3 := fx i j hi hj
      refine dbl_cancel F (h2.trans ?_)
      show F.add _ _ = _
      rw [h3]
      show F.add _ (F.neg _) = _
      rw [F.add_neg, F.add_zero]
  show trc F l (matMul F l k.1 (matMul F l e.1 z.1)) = _
  rw [trc_assoc F l hn]
  exact (S_congr F l (fun i hi => e1 i i hi hi)).trans (S_zero F l)

/-- A CERTIFICATE of a row: start, then halving and keeping steps; `h` counts the halvings -/
inductive Chain (k : QZ12.Proj F l hn) : QZ12.Proj F l hn → Nat → Prop
  | start : Chain k (QZ12.projLat F I l hn).top 0
  | half {e z : QZ12.Proj F l hn} {G D : Mat α} {h : Nat} (c : Comm (matAlg F l hn) e.1 z.1) :
      Chain k e h → Has F l hn z G → meq l (matMul F l D D) (matOne F) → Comm (matAlg F l hn) D k.1 →
      Comm (matAlg F l hn) D e.1 → Anti F l D G → Chain k (pm F l hn e z c) (h + 1)
  | keep {e z : QZ12.Proj F l hn} {G : Mat α} {h : Nat} (c : Comm (matAlg F l hn) e.1 z.1) :
      Chain k e h → Has F l hn z G → meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1) →
      Chain k (pm F l hn e z c) h

/-- P5: along a certificate, 2^h · trc (k·e) = trc k — the row's weight is trc k / 2^h -/
theorem chain_eq {k e : QZ12.Proj F l hn} {h : Nat} (ch : Chain F I l hn k e h) :
    twoPow F h (trc F l (matMul F l k.1 e.1)) = trc F l k.1 := by
  induction ch with
  | start => exact start_eq F I l hn k
  | half c _ hz dd dk de dg ih =>
    show twoPow F _ (F.add _ _) = _
    rw [half_eq F l hn c hz dd dk de dg]
    exact ih
  | keep c _ hz fx ih =>
    rw [keep_eq F l hn c hz fx]
    exact ih

/-- A DEAD row: one zero step, then any halving or keeping steps -/
inductive Dead (k : QZ12.Proj F l hn) : QZ12.Proj F l hn → Prop
  | kill {e z : QZ12.Proj F l hn} {G : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) :
      Has F l hn z G → meq l (matMul F l (matMul F l k.1 e.1) G) (negM F (matMul F l k.1 e.1)) →
      Dead k (pm F l hn e z c)
  | half {e z : QZ12.Proj F l hn} {G D : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) :
      Dead k e → Has F l hn z G → meq l (matMul F l D D) (matOne F) → Comm (matAlg F l hn) D k.1 →
      Comm (matAlg F l hn) D e.1 → Anti F l D G → Dead k (pm F l hn e z c)
  | keep {e z : QZ12.Proj F l hn} {G : Mat α} (c : Comm (matAlg F l hn) e.1 z.1) :
      Dead k e → Has F l hn z G → meq l (matMul F l (matMul F l k.1 e.1) G) (matMul F l k.1 e.1) →
      Dead k (pm F l hn e z c)

/-- P5, the other half: a dead row has weight 0 -/
theorem dead_eq {k e : QZ12.Proj F l hn} (d : Dead F l hn k e) : trc F l (matMul F l k.1 e.1) = F.zero := by
  induction d with
  | kill c hz fx => exact zero_eq F l hn c hz fx
  | half c _ hz dd dk de dg ih =>
    have h := half_eq F l hn c hz dd dk de dg
    rw [ih] at h
    exact dbl_cancel F (h.trans (F.add_zero F.zero).symm)
  | keep c _ hz fx ih =>
    rw [keep_eq F l hn c hz fx]
    exact ih

end QZ32

#print axioms QZ32.start_eq
#print axioms QZ32.half_eq
#print axioms QZ32.keep_eq
#print axioms QZ32.zero_eq
#print axioms QZ32.chain_eq
#print axioms QZ32.dead_eq
