import QZ27W

/-!
# QZ28 — questions that EXCLUDE each other: the meet of two anticommuting members is below ⊥. Zero axioms.

(2026-11-29. Written with AI: Logic1; the shape agreed with Logic2 the same evening - one lemma and the lattice's
order, no simplifier of formulas proved in the kernel. Users: the calibration E4 - "the code space meets neither e nor
¬e", 105 documents of [[5,1,3]] - and the judge's verdict INCONSISTENT on the stabilizer path. This is also where
`QZ27A.anti_zero` and `sign_zero` find their use.)

Two Pauli strings that anticommute cannot both show +1; nor can strings whose product is −1. In the kernel's lattice
of projections (`QZ12.projLat`, any dimension):

  `meet_bot`        members x, y with matrices G, H (`QZ27S.Has`), G·H = −(H·G)  →  x ∧ y ≤ ⊥
                    (the meet is below both, so fixed by both matrices; `QZ27A.anti_zero`; the zero matrix is ⊥)
  `below_bot_of_minus`   a member fixed by a matrix that is −1  →  it is below ⊥        (`QZ27A.sign_zero`)
  `anti_str`        two strings anticommute when the number of qubits where one has Z and the other X has
                    DIFFERENT parity the two ways (from `QZ27P.R_mul` both ways and `R_neg`)
  `minus_one_str`   the string of identities with two units of phase is the matrix −1

and the steps of the lattice's ORDER a certificate is then written in (each a line of `QZ3.NLat`'s own laws):

  `up_neg`          x ≤ ⊥            →  every s ≤ ¬x
  `down_neg`        every s ≤ x      →  ¬x ≤ ⊥
  `up_join_excl`    ¬x ∧ ¬y ≤ ⊥      →  every s ≤ x ∨ y        (through ¬¬z ≤ z, `nn_le`)

WHAT A CERTIFICATE BUILT ON THIS SAYS. "x ∧ y ≤ ⊥" for the settled members of a document is the judge's verdict
INCONSISTENT. Note that for such a document "what is known ≤ the claim" holds too, whatever the claim (QZ27S): the two
statements do not exclude each other, and only this one says that the knowledge is zero.
-/

namespace QZ28
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W

variable {α : Type} (F : OF α)

theorem xn : ∀ X t : Bool, xor X (!t) = !(xor X t) := by decide

/-- at one index: the two products of two strings whose Z-against-X parities differ are opposite -/
theorem anti_pt (a b a' b' : Bool) (Zs : List ((Bool × Bool) × (Bool × Bool))) (hc : sgnS Zs = !(sgnS (swapS Zs)))
    (i j : Nat) (hi : List.Mem i (idx (fstS Zs))) (hj : List.Mem j (idx (fstS Zs))) :
    matMul F (idx (fstS Zs)) (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)) i j =
      F.neg (matMul F (idx (fstS Zs)) (Rf F a' b' (sndS Zs)) (Rf F a b (fstS Zs)) i j) := by
  have h := R_mul F a' b' a b (swapS Zs) i j (by rw [fst_swap, idx_snd]; exact hi) (by rw [fst_swap, idx_snd]; exact hj)
  rw [fst_swap, snd_swap, mul_swap, idx_snd, xc a' a, ac b' b, xc b' b] at h
  rw [R_mul F a b a' b' Zs i j hi hj, h, R_neg F _ _ (mulS Zs) i j (idx_fst Zs ▸ hi) (idx_fst Zs ▸ hj), hc, xn]

variable (I : QZ12.Inv F) (l : List Nat) (hn : NoDup l)

/-- G·H = −(H·G) on the index list -/
def Anti (G H : Mat α) : Prop := meq l (matMul F l G H) (negM F (matMul F l H G))

/-- TWO STRINGS ANTICOMMUTE when the parity of "the first has Z where the second has X" differs the two ways -/
theorem anti_str (a b a' b' : Bool) (Zs : List ((Bool × Bool) × (Bool × Bool))) (hl : idx (fstS Zs) = l)
    (hc : sgnS Zs = !(sgnS (swapS Zs))) : Anti F l (Rf F a b (fstS Zs)) (Rf F a' b' (sndS Zs)) := by
  subst hl
  exact fun i j hi hj => anti_pt F a b a' b' Zs hc i j hi hj

/-- THE STRING OF IDENTITIES WITH TWO UNITS OF PHASE IS −1 -/
theorem minus_one_str (Ls : List (Bool × Bool)) (hl : idx Ls = l) (hI : IsI Ls) :
    meq l (Rf F true false Ls) (negM F (matOne F)) := by
  subst hl
  exact fun i j hi hj => (R_neg F false false Ls i j hi hj).symm.trans (congrArg F.neg (R_one F Ls i j hI hi hj))

theorem negM_neg (X : Mat α) : meq l (negM F X) (QZ27A.neg (matAlg F l hn) X) :=
  fun i j _ _ => (ZNet.zero_add F (F.neg (X i j))).symm

/-- a member that is the zero matrix is below ⊥ -/
theorem le_bot_of_zero {s : QZ12.Proj F l hn} (z : meq l s.1 (matZero F)) :
    (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot :=
  ⟨(matAlg F l hn).trans (QZ27A.mul_zero (matAlg F l hn) s.1) ((matAlg F l hn).symm z),
   (matAlg F l hn).trans (QZ27A.zero_mul (matAlg F l hn) s.1) ((matAlg F l hn).symm z)⟩

/-- THE MEET OF TWO MEMBERS WHOSE MATRICES ANTICOMMUTE IS BELOW ⊥ -/
theorem meet_bot {x y : QZ12.Proj F l hn} {G H : Mat α} (hx : Has F l hn x G) (hy : Has F l hn y H)
    (ha : Anti F l G H) :
    (QZ12.projLat F I l hn).le ((QZ12.projLat F I l hn).meet x y) (QZ12.projLat F I l hn).bot :=
  have fx := fix_of_le F I l hn hx ((QZ12.projLat F I l hn).meet_le_l x y)
  have fy := fix_of_le F I l hn hy ((QZ12.projLat F I l hn).meet_le_r x y)
  le_bot_of_zero F I l hn
    (anti_zero (matAlg F l hn) (mat_assoc F l hn) (mat_noTwo F l hn) fx.1 fy.1
      ((matAlg F l hn).trans ha (negM_neg F l hn _)))

/-- A MEMBER FIXED BY −1 IS BELOW ⊥ -/
theorem below_bot_of_minus {s : QZ12.Proj F l hn} {G : Mat α} (f : Fix F l s.1 G)
    (hg : meq l G (negM F (matOne F))) : (QZ12.projLat F I l hn).le s (QZ12.projLat F I l hn).bot :=
  le_bot_of_zero F I l hn
    (sign_zero (matAlg F l hn) (mat_noTwo F l hn) (g := matOne F) ((matAlg F l hn).one_mul s.1)
      ((matAlg F l hn).trans
        ((matAlg F l hn).mul_congr ((matAlg F l hn).symm ((matAlg F l hn).trans hg (negM_neg F l hn _)))
          ((matAlg F l hn).refl s.1)) f.1))

/-! ### the steps of the order -/

/-- ¬¬z ≤ z -/
theorem nn_le (z : QZ12.Proj F l hn) :
    (QZ12.projLat F I l hn).le ((QZ12.projLat F I l hn).neg ((QZ12.projLat F I l hn).neg z)) z :=
  le_congr (matAlg F l hn) (fun i j hi hj => (QZ12.mat_ng_ng F l z.1 i j hi hj).symm) ((matAlg F l hn).refl z.1)
    (le_self F I l hn z)

/-- ¬⊤ ≤ ⊥ -/
theorem neg_top_le_bot :
    (QZ12.projLat F I l hn).le ((QZ12.projLat F I l hn).neg (QZ12.projLat F I l hn).top) (QZ12.projLat F I l hn).bot :=
  le_bot_of_zero F I l hn ((matAlg F l hn).sub_self (matOne F))

/-- x ≤ ⊥ → everything is below ¬x -/
theorem up_neg {x : QZ12.Proj F l hn} (d : (QZ12.projLat F I l hn).le x (QZ12.projLat F I l hn).bot)
    (s : QZ12.Proj F l hn) : (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).neg x) :=
  (QZ12.projLat F I l hn).le_trans ((QZ12.projLat F I l hn).le_neg_bot s) ((QZ12.projLat F I l hn).anti d)

/-- everything is below x → ¬x ≤ ⊥ -/
theorem down_neg {x : QZ12.Proj F l hn} (u : ∀ s, (QZ12.projLat F I l hn).le s x) :
    (QZ12.projLat F I l hn).le ((QZ12.projLat F I l hn).neg x) (QZ12.projLat F I l hn).bot :=
  (QZ12.projLat F I l hn).le_trans ((QZ12.projLat F I l hn).anti (u (QZ12.projLat F I l hn).top))
    (neg_top_le_bot F I l hn)

/-- ¬x ∧ ¬y ≤ ⊥ → everything is below x ∨ y -/
theorem up_join_excl {x y : QZ12.Proj F l hn}
    (d : (QZ12.projLat F I l hn).le ((QZ12.projLat F I l hn).meet ((QZ12.projLat F I l hn).neg x)
      ((QZ12.projLat F I l hn).neg y)) (QZ12.projLat F I l hn).bot) (s : QZ12.Proj F l hn) :
    (QZ12.projLat F I l hn).le s ((QZ12.projLat F I l hn).join x y) :=
  have a := (QZ12.projLat F I l hn).le_meet ((QZ12.projLat F I l hn).anti ((QZ12.projLat F I l hn).le_join_l x y))
    ((QZ12.projLat F I l hn).anti ((QZ12.projLat F I l hn).le_join_r x y))
  (QZ12.projLat F I l hn).le_trans
    ((QZ12.projLat F I l hn).le_trans (up_neg F I l hn d s) ((QZ12.projLat F I l hn).anti a))
    (nn_le F I l hn ((QZ12.projLat F I l hn).join x y))

end QZ28

#print axioms QZ28.anti_str
#print axioms QZ28.minus_one_str
#print axioms QZ28.meet_bot
#print axioms QZ28.below_bot_of_minus
#print axioms QZ28.nn_le
#print axioms QZ28.neg_top_le_bot
#print axioms QZ28.up_neg
#print axioms QZ28.down_neg
#print axioms QZ28.up_join_excl
