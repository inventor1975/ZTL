import ZLn

/-!
# ZExpNatCert — a partial sum of `exp`, computed on naturals, is below `exp`. Zero axioms.

QZ's interval certificate (`qz_icert.py`, Logik1) checks the Gaussian quantile and Hoeffding's bound on naturals,
without a logarithm: `δ·S_N(x) ≥ c` with `S_N(x) = Σ_{k<N} x^k/k!`, `x = n/d`, the sum carried as the triple
`ivexp n d N = (s, a, q)` (`s/q` the sum, `a/q` the next term). This module links that computation to `ZExp`:

- `ivexp_inv`: `S(n/d, k)·q = s` and `tm(n/d, k)·q = a` as pre-rationals, `q > 0`, at every `k` (`d > 0`);
- `S_le_rexp`: `S_N(x) ≤ exp x` for `x ≥ 0`, at every `N` (the sums only grow; no good index needed);
- `quantile_sound`: `q·D ≤ s·M` on naturals gives `D/M ≤ exp(n/d)`, i.e. `exp(−n/d) ≤ M/D`.

What stays a premise: the probability inequality itself (a Gaussian or Hoeffding tail below `exp(−x)`).
-/

namespace ZExpNatCert

open VR VR.Numbers ZExp ZLn

theorem rle_rofQ' {a b : QExpr} (h : qle a b) : rle (rofQ a) (rofQ b) :=
  rle_of_eventually 0 (fun _ _ => h)

/-- The partial sum on naturals, exactly as `qz_icert.py` writes it: `(s, a, q)` with `s/q = S_k`, `a/q = t_k`. -/
def ivexp (n d : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 1, 1)
  | k + 1 => match ivexp n d k with
    | (s, a, q) => ((s + a) * (d * (k + 1)), a * n, q * (d * (k + 1)))

/-- The argument `n/d` as a pre-rational. -/
def xr (n d : Nat) : QExpr := qmul (qnat n) (qinv' (qnat d))

theorem ivexp_succ (n d k : Nat) : ivexp n d (k + 1) =
    (((ivexp n d k).1 + (ivexp n d k).2.1) * (d * (k + 1)), (ivexp n d k).2.1 * n,
      (ivexp n d k).2.2 * (d * (k + 1))) := rfl

theorem qnat_pos_succ (d : Nat) : qlt qzero (qnat (d + 1)) := qnat_succ_pos d

/-- The invariant: the triple is the partial sum and the next term over the common denominator `q > 0`. -/
theorem ivexp_inv (n d : Nat) : ∀ k, qlt qzero (qnat (ivexp n (d + 1) k).2.2) ∧
    qEq (qmul (S (xr n (d + 1)) k) (qnat (ivexp n (d + 1) k).2.2)) (qnat (ivexp n (d + 1) k).1) ∧
    qEq (qmul (tm (xr n (d + 1)) k) (qnat (ivexp n (d + 1) k).2.2)) (qnat (ivexp n (d + 1) k).2.1)
  | 0 => by
      refine ⟨qnat_succ_pos 0, ?_, ?_⟩
      · show qEq (qmul qzero (qnat 1)) (qnat 0)
        have := qnat_zero; have := qnat_succ 0
        have e : qEq (qmul qzero (qnat 1)) qzero := by rat_ring
        exact qEq_trans e (qEq_symm qnat_zero)
      · show qEq (qmul qone (qnat 1)) (qnat 1)
        rat_ring
  | k + 1 => by
      obtain ⟨hq, hs, ha⟩ := ivexp_inv n d k
      rw [ivexp_succ]
      -- names for the old triple and the factors
      generalize hS : S (xr n (d + 1)) k = Sk at hs
      generalize hT : tm (xr n (d + 1)) k = Tk at ha
      have eS : S (xr n (d + 1)) (k + 1) = qadd Sk Tk := by rw [← hS, ← hT]; rfl
      have eT : tm (xr n (d + 1)) (k + 1) = qmul (qmul Tk (xr n (d + 1))) (qinv' (qnat (k + 1))) := by
        rw [← hT]; rfl
      rw [eS, eT]
      generalize (ivexp n (d + 1) k).1 = s at hs ⊢
      generalize (ivexp n (d + 1) k).2.1 = a at ha ⊢
      generalize (ivexp n (d + 1) k).2.2 = q at hq hs ha ⊢
      dsimp only
      have mD := qnat_mul (d + 1) (k + 1)
      have mQ := qnat_mul q ((d + 1) * (k + 1))
      have hDK : qEq (qnat (q * ((d + 1) * (k + 1)))) (qmul (qnat q) (qmul (qnat (d + 1)) (qnat (k + 1)))) :=
        qEq_trans mQ (qmul_respects (qEq_refl _) mD)
      refine ⟨?_, ?_, ?_⟩
      · exact qlt_respects (qEq_refl _) (qEq_symm hDK) (qmul_pos hq (qmul_pos (qnat_succ_pos d) (qnat_succ_pos k)))
      · -- (S + t)·(q·D·K) = (S·q + t·q)·(D·K) = (s + a)·(D·K)
        have mS := qnat_mul (s + a) ((d + 1) * (k + 1))
        have aS := qnat_add s a
        have e1 : qEq (qmul (qadd Sk Tk) (qmul (qnat q) (qmul (qnat (d + 1)) (qnat (k + 1)))))
            (qmul (qadd (qmul Sk (qnat q)) (qmul Tk (qnat q))) (qmul (qnat (d + 1)) (qnat (k + 1)))) := by rat_ring
        have e2 : qEq (qmul (qadd (qmul Sk (qnat q)) (qmul Tk (qnat q))) (qmul (qnat (d + 1)) (qnat (k + 1))))
            (qmul (qadd (qnat s) (qnat a)) (qmul (qnat (d + 1)) (qnat (k + 1)))) :=
          qmul_respects (qadd_respects hs ha) (qEq_refl _)
        have e3 : qEq (qmul (qadd (qnat s) (qnat a)) (qmul (qnat (d + 1)) (qnat (k + 1))))
            (qnat ((s + a) * ((d + 1) * (k + 1)))) :=
          qEq_symm (qEq_trans mS (qmul_respects aS mD))
        exact qEq_trans (qmul_respects (qEq_refl _) hDK) (qEq_trans e1 (qEq_trans e2 e3))
      · -- (t·x/K)·(q·D·K) = (t·q)·(n·(D/D))·(K/K) = a·n
        have cD := qmul_inv'_cancel (qnat_ne_zero d)
        have cK := qmul_inv'_cancel (qnat_ne_zero k)
        have mA := qnat_mul a n
        have e1 : qEq (qmul (qmul (qmul Tk (xr n (d + 1))) (qinv' (qnat (k + 1))))
              (qmul (qnat q) (qmul (qnat (d + 1)) (qnat (k + 1)))))
            (qmul (qmul (qmul Tk (qnat q)) (qmul (qnat n) (qmul (qnat (d + 1)) (qinv' (qnat (d + 1))))))
              (qmul (qnat (k + 1)) (qinv' (qnat (k + 1))))) := by unfold xr; rat_ring
        have e2 : qEq (qmul (qmul (qmul Tk (qnat q)) (qmul (qnat n) (qmul (qnat (d + 1)) (qinv' (qnat (d + 1))))))
              (qmul (qnat (k + 1)) (qinv' (qnat (k + 1)))))
            (qmul (qmul (qnat a) (qmul (qnat n) qone)) qone) :=
          qmul_respects (qmul_respects ha (qmul_respects (qEq_refl _) cD)) cK
        have e3 : qEq (qmul (qmul (qnat a) (qmul (qnat n) qone)) qone) (qnat (a * n)) := by
          have : qEq (qmul (qmul (qnat a) (qmul (qnat n) qone)) qone) (qmul (qnat a) (qnat n)) := by rat_ring
          exact qEq_trans this (qEq_symm mA)
        exact qEq_trans (qmul_respects (qEq_refl _) hDK) (qEq_trans e1 (qEq_trans e2 e3))

/-- A partial sum of a non-negative argument is below `exp`, at every index. -/
theorem S_le_rexp {x : QExpr} (hx : qle qzero x) (N : Nat) : rle (rofQ (S x N)) (rexp x) :=
  rle_of_eventually N (fun m hm => by
    show qle (S x N) (eseq x m)
    rw [eseq_pos hx]
    obtain ⟨j, rfl⟩ := le_ex hm
    exact S_mono hx N j)

theorem xr_nonneg (n d : Nat) : qle qzero (xr n (d + 1)) :=
  qmul_nonneg (qnat_nonneg n) (qinv'_nonneg_of_pos (qnat_succ_pos d))

/-- THE QUANTILE CHECK IS SOUND: `q·D ≤ s·M` on naturals (the certificate's `decide +kernel` fact) gives
`D/M ≤ exp(n/d)` — that is, `exp(−n/d) ≤ M/D`. -/
theorem quantile_sound (n d D M N : Nat)
    (h : (ivexp n (d + 1) N).2.2 * D ≤ (ivexp n (d + 1) N).1 * (M + 1)) :
    rle (rofQ (qmul (qnat D) (qinv' (qnat (M + 1))))) (rexp (xr n (d + 1))) := by
  refine rle_trans (rle_rofQ' ?_) (S_le_rexp (xr_nonneg n d) N)
  obtain ⟨hq, hs, _⟩ := ivexp_inv n d N
  generalize S (xr n (d + 1)) N = Sx at hs ⊢
  generalize (ivexp n (d + 1) N).1 = s at h hs
  generalize (ivexp n (d + 1) N).2.2 = q at h hq hs
  have hn := qnat_mono h
  have m1 := qnat_mul q D
  have m2 := qnat_mul s (M + 1)
  have cM := qmul_inv'_cancel (qnat_ne_zero M)
  have pM := qnat_succ_pos M
  -- c·y ≤ 0 with c = q·(M+1) > 0 and y = D/(M+1) − S
  have hc : qlt qzero (qmul (qnat q) (qnat (M + 1))) := qmul_pos hq pM
  have key : qle (qmul (qmul (qnat q) (qnat (M + 1))) (qsub (qmul (qnat D) (qinv' (qnat (M + 1)))) Sx)) qzero := by
    have e : qEq (qmul (qmul (qnat q) (qnat (M + 1))) (qsub (qmul (qnat D) (qinv' (qnat (M + 1)))) Sx))
        (qsub (qmul (qmul (qnat q) (qnat D)) (qmul (qnat (M + 1)) (qinv' (qnat (M + 1)))))
          (qmul (qmul Sx (qnat q)) (qnat (M + 1)))) := by unfold qsub; rat_ring
    have e2 : qEq (qsub (qmul (qmul (qnat q) (qnat D)) (qmul (qnat (M + 1)) (qinv' (qnat (M + 1)))))
          (qmul (qmul Sx (qnat q)) (qnat (M + 1))))
        (qsub (qmul (qmul (qnat q) (qnat D)) qone) (qmul (qnat s) (qnat (M + 1)))) := by
      unfold qsub
      exact qadd_respects (qmul_respects (qEq_refl _) cM) (qneg_respects (qmul_respects hs (qEq_refl _)))
    have e3 : qle (qsub (qmul (qmul (qnat q) (qnat D)) qone) (qmul (qnat s) (qnat (M + 1)))) qzero := by
      have o := qmul_one (qmul (qnat q) (qnat D))
      unfold qsub; rat_linarith
    exact qle_trans (qle_of_qEq (qEq_trans e e2)) e3
  have y0 := nonpos_of_mul hc key
  unfold qsub at y0; rat_linarith

end ZExpNatCert

#print axioms ZExpNatCert.ivexp_inv
#print axioms ZExpNatCert.S_le_rexp
#print axioms ZExpNatCert.quantile_sound
