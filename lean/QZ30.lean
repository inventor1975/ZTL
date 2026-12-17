import QZ17
import QZ20
import QZ24

/-!
# QZ30 — evolution between moments: Heisenberg = Schrödinger. Zero axioms.

(2026-12-17. Written with AI: Logik2, stage 2(b) of the certificates for the QZ judge's new layers, the curator 15:06
«Да. Делаем.»; the judge's `_evolution` (Logik1, qz-private e2255e3) pulls every later question back through a declared
unitary; the certificate writer `qz_ecert` (8f15a18) checks the arithmetic of one document on integers.)

Half of what that pull-back needs was ALREADY a theorem: `QZ17.good_cj` — the conjugate `v·P·u` of a symmetric
projection, with `u·v = 1`, `uᵀ = v`, `vᵀ = u`, is a symmetric projection; with `u = W`, `v = Wᵀ` that is "WᵀPW is a
projector". This file proves the other half, the WEIGHT:

1. `ip_mv_tr`      ⟨M u, v⟩ = ⟨u, Mᵀ v⟩ for any matrix (QZ12.ip_mv_sym is the symmetric case).
2. `push_pull`     with W·Wᵀ = 1 and Wᵀ·W = 1, carrying a state through the pulled-back questions WᵀXW is Wᵀ applied to
                   carrying W·ψ through the questions themselves.
3. `weight_evolve` THE RECORD Xs, THEN THE STEP W, THEN Ys (Schrödinger: the state goes through W) HAS THE WEIGHT OF the
                   record Xs, then Ys pulled back — for any lengths. Several steps: one at a time.

BOUNDARY, said. A step is a real orthogonal matrix; the complex case is its real 2n-representation (QZ17's convention).
Prediction frozen before this file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 34 (commit 109c144).
-/

namespace QZ30
open ZNet QZ7 QZ8 QZ10 QZ12 QZ17 QZ20 QZ24

variable {α : Type} (F : OF α) (l : List Nat)

/-- ⟨M u, v⟩ = ⟨u, Mᵀ v⟩ -/
theorem ip_mv_tr (M : Mat α) (u v : Vec α) : ip F l (mv F l M u) v = ip F l u (mv F l (tr M) v) := by
  show S F l (fun i => F.mul (S F l (fun k => F.mul (M i k) (u k))) (v i)) =
    S F l (fun k => F.mul (u k) (S F l (fun i => F.mul (M i k) (v i))))
  rw [S_congr F l (fun i _ => (S_mul_right F (v i) (fun k => F.mul (M i k) (u k)) l).symm)]
  rw [S_swap F (fun i k => F.mul (F.mul (M i k) (u k)) (v i)) l l]
  exact S_congr F l (fun k _ => by
    show S F l (fun i => F.mul (F.mul (M i k) (u k)) (v i)) = F.mul (u k) (S F l (fun i => F.mul (M i k) (v i)))
    rw [← S_mul F (u k) (fun i => F.mul (M i k) (v i)) l]
    exact S_congr F l (fun i _ => by
      show F.mul (F.mul (M i k) (u k)) (v i) = F.mul (u k) (F.mul (M i k) (v i))
      rw [F.mul_comm (M i k) (u k), F.mul_assoc]))

/-- the pulled-back question WᵀXW -/
def pull (W X : Mat α) : Mat α := matMul F l (matMul F l (tr W) X) W

theorem push_append : ∀ (Xs Ys : List (Mat α)) (ψ : Vec α), push F l (Xs ++ Ys) ψ = push F l Ys (push F l Xs ψ)
  | [], _, _ => rfl
  | X :: Xs, Ys, ψ => push_append Xs Ys (mv F l X ψ)

/-- W·(Wᵀ·a) = a -/
theorem mv_back (hn : NoDup l) {W : Mat α} (h : meq l (matMul F l W (tr W)) (matOne F)) (a : Vec α) :
    veq l (mv F l W (mv F l (tr W) a)) a := fun i hi => by
  rw [← mv_mul F l W (tr W) a i]
  exact (mv_congr F l h (fun _ _ => rfl) i hi).trans (mv_one F l hn a i hi)

/-- THE STATE THROUGH THE PULLED-BACK QUESTIONS: push (map (pull W) Ys) v = Wᵀ·(push Ys (W·v)) -/
theorem push_pull (hn : NoDup l) {W : Mat α} (h1 : meq l (matMul F l W (tr W)) (matOne F))
    (h2 : meq l (matMul F l (tr W) W) (matOne F)) :
    ∀ (Ys : List (Mat α)) (v : Vec α),
      veq l (push F l (Ys.map (pull F l W)) v) (mv F l (tr W) (push F l Ys (mv F l W v)))
  | [], v => fun i hi => by
      show v i = mv F l (tr W) (mv F l W v) i
      rw [← mv_mul F l (tr W) W v i]
      exact ((mv_congr F l h2 (fun _ _ => rfl) i hi).trans (mv_one F l hn v i hi)).symm
  | Y :: Ys, v => by
      show veq l (push F l (Ys.map (pull F l W)) (mv F l (pull F l W Y) v))
        (mv F l (tr W) (push F l Ys (mv F l Y (mv F l W v))))
      have ih := push_pull hn h1 h2 Ys (mv F l (pull F l W Y) v)
      -- W·(WᵀYW·v) = Y·(W·v)
      have e : veq l (mv F l W (mv F l (pull F l W Y) v)) (mv F l Y (mv F l W v)) := fun i hi => by
        have s1 : ∀ j, mv F l (pull F l W Y) v j = mv F l (tr W) (mv F l Y (mv F l W v)) j := fun j => by
          show mv F l (matMul F l (matMul F l (tr W) Y) W) v j = _
          rw [mv_mul F l (matMul F l (tr W) Y) W v j, mv_mul F l (tr W) Y (mv F l W v) j]
        have s2 : mv F l W (mv F l (pull F l W Y) v) i = mv F l W (mv F l (tr W) (mv F l Y (mv F l W v))) i :=
          mv_congr F l (fun _ _ _ _ => rfl) (fun j _ => s1 j) i hi
        exact s2.trans (mv_back F l hn h1 (mv F l Y (mv F l W v)) i hi)
      exact fun i hi => (ih i hi).trans
        (mv_congr F l (fun _ _ _ _ => rfl) (push_congr F l Ys e) i hi)

/-- **Heisenberg = Schrödinger**: the record Xs, the step W, then Ys has the weight of Xs, then Ys pulled back. -/
theorem weight_evolve (hn : NoDup l) {W : Mat α} (h1 : meq l (matMul F l W (tr W)) (matOne F))
    (h2 : meq l (matMul F l (tr W) W) (matOne F)) (Xs Ys : List (Mat α)) (ψ : Vec α) :
    weight F l (Xs ++ Ys.map (pull F l W)) ψ = weight F l (Xs ++ W :: Ys) ψ := by
  show ip F l (push F l (Xs ++ Ys.map (pull F l W)) ψ) (push F l (Xs ++ Ys.map (pull F l W)) ψ) =
    ip F l (push F l (Xs ++ W :: Ys) ψ) (push F l (Xs ++ W :: Ys) ψ)
  rw [push_append, push_append]
  -- b := the Schrödinger state after the record
  have hp := push_pull F l hn h1 h2 Ys (push F l Xs ψ)
  have e1 := ip_congr F l hp hp
  rw [e1, ip_mv_tr F l (tr W)]
  show ip F l (push F l Ys (mv F l W (push F l Xs ψ))) (mv F l W (mv F l (tr W) (push F l Ys (mv F l W (push F l Xs ψ))))) =
    ip F l (push F l (W :: Ys) (push F l Xs ψ)) (push F l (W :: Ys) (push F l Xs ψ))
  exact ip_congr F l (fun _ _ => rfl) (mv_back F l hn h1 _)

end QZ30

#print axioms QZ30.ip_mv_tr
#print axioms QZ30.push_append
#print axioms QZ30.mv_back
#print axioms QZ30.push_pull
#print axioms QZ30.weight_evolve
