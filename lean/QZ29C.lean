import QZ29
import QZ13

/-!
# QZ29C — CONTROL of QZ29: the code space of [[5,1,3]] is NOT zero; "I know Z, I ask X" is UNDETERMINED. Zero axioms.

(2026-11-29. Written with AI: Logic1. The file is what the certificate writer emits for the document below - the
prototype `try_cons.py` on top of `QZ/research/qz/qz_scert.py` - with this head and `check_sees` added by hand.)

The document: g1 = XZZXI, g2 = IXZZX, g3 = XIXZZ, g4 = ZXIXZ settled "+1" (names k1 … k4); the claim m = ZZXIX, their
product. The judge says TRUE IN THE LATTICE.

  `verdict`        what is known lies below the claim (QZ27: cells of signs).
  `t0` … `t4`      the trace of ⊤, then of ⊤·k1, ⊤·k1·k2, … is not zero: each settled string halves it, by a string
                   that anticommutes with it and commutes with the earlier ones (the writer finds the four strings;
                   the kernel checks 4 + 6 + 6 facts on bit-rows).
  `consistent`     what is known is NOT below ⊥.
  `not_opposite`   so what is known does NOT lie below ¬m: the verdict true is not vacuous.
  `check_sees`     the string the writer gave for k4 anticommutes with g4 by the test of `QZ28.anti_str`, and the
                   string of identities does not: a string that commutes cannot be passed off as one that halves.


SECOND CONTROL (`QZ29CU`, one qubit; also what the writer emits - the prototype `try_undet2.py`): Z settled "+1", the
claim X. The judge says the lattice verdict is undetermined, and no consistent document answers X in addition.

  `undetermined`   what is known lies below NEITHER X NOR ¬X: for the rows "X is +1" and "X is −1" the matrix
                   (the member of Z)·(the member of ±X) has a trace that is not zero - Z halves it once, by X, and
                   then ±X halves it again, by Z.

The limits said in QZ29's head hold: no probability; a document is declarations.
-/

namespace QZ29C
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W

def l : List Nat := idx [(false, false), (true, false), (false, true), (false, true), (true, false)]
theorem nd : NoDup l := idx_nodup _

/-- `k1` -/
def A0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(false, false), (true, false), (false, true), (false, true), (true, false)] rfl
/-- `k2` -/
def A1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(true, false), (false, true), (false, true), (true, false), (false, false)] rfl
/-- `k3` -/
def A2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(false, true), (false, true), (true, false), (false, false), (true, false)] rfl
/-- `k4` -/
def A3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(false, true), (true, false), (false, false), (true, false), (false, true)] rfl
/-- `m` -/
def A4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(true, false), (false, false), (true, false), (false, true), (false, true)] rfl
def val {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Nat → QZ12.Proj F l nd
  | 1 => A1 F I h1
  | 2 => A2 F I h1
  | 3 => A3 F I h1
  | 4 => A4 F I h1
  | _ => A0 F I h1

def Q0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(true, false), (false, false), (true, false), (false, true), (false, true)] rfl
def ps {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : List (Mat α) := [(Q0 F I h1).1]
/-- the claim's questions are projections that commute with one another (the strings commute as bit-rows) -/
theorem qs {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Qs (matAlg F l nd) (ps F I h1) :=
  ⟨(Q0 F I h1).2.pr, trivial, trivial⟩
theorem rq0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Q0 F I h1) (fun bs => nth bs 0) := rq F I l nd (ps F I h1) 0 (Q0 F I h1) rfl

/-- the claim `m` -/
def Claim : V.Fm := (.atom 4)
def ix : Nat → Nat × Bool
  | 4 => (0, false)
  | _ => (0, false)
theorem tied {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Tied (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (val F I h1) ix Claim :=
  rq0 F I h1

/-- what is known: the settled answers, starting from the whole space -/
def Know : V.Fm := (.conj (.conj (.conj (.conj .top (.atom 0)) (.atom 1)) (.atom 2)) (.atom 3))
def Kn {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := qe (QZ12.projLat F I l nd) (val F I h1) Know
/-- the knowledge is fixed by the matrix of the settled string of `k1` -/
theorem fk0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Fix F l (Kn F I h1).1 (Rf F false false [(false, false), (true, false), (false, true), (false, true), (true, false)]) :=
  fix_of_le F I l nd (has_mem F I l nd h1 false [(false, false), (true, false), (false, true), (false, true), (true, false)] rfl) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _))))
/-- the knowledge is fixed by the matrix of the settled string of `k2` -/
theorem fk1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Fix F l (Kn F I h1).1 (Rf F false false [(true, false), (false, true), (false, true), (true, false), (false, false)]) :=
  fix_of_le F I l nd (has_mem F I l nd h1 false [(true, false), (false, true), (false, true), (true, false), (false, false)] rfl) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _)))
/-- the knowledge is fixed by the matrix of the settled string of `k3` -/
theorem fk2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Fix F l (Kn F I h1).1 (Rf F false false [(false, true), (false, true), (true, false), (false, false), (true, false)]) :=
  fix_of_le F I l nd (has_mem F I l nd h1 false [(false, true), (false, true), (true, false), (false, false), (true, false)] rfl) ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _))
/-- the knowledge is fixed by the matrix of the settled string of `k4` -/
theorem fk3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Fix F l (Kn F I h1).1 (Rf F false false [(false, true), (true, false), (false, false), (true, false), (false, true)]) :=
  fix_of_le F I l nd (has_mem F I l nd h1 false [(false, true), (true, false), (false, false), (true, false), (false, true)] rfl) ((QZ12.projLat F I l nd).meet_le_r _ _)

/-- a common element: the product of the claim's questions [0] is the product of the settled strings [0, 1, 2, 3] -/
theorem ce0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (Kn F I h1) (Q0 F I h1) ∧ Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Q0 F I h1) (fun bs => nth bs 0) := by
  have hz := has_mem F I l nd h1 false [(true, false), (false, false), (true, false), (false, true), (false, true)] rfl
  have rz := rq0 F I h1
  have fk := fk0 F I h1
  have fk := fix_congr F l nd (fix_mul F l nd fk (fk1 F I h1)) (mul_str F l false false false false [((false, false), (true, false)), ((true, false), (false, true)), ((false, true), (false, true)), ((false, true), (true, false)), ((true, false), (false, false))] rfl)
  have fk := fix_congr F l nd (fix_mul F l nd fk (fk2 F I h1)) (mul_str F l true false false false [((true, false), (false, true)), ((true, true), (false, true)), ((false, false), (true, false)), ((true, true), (false, false)), ((true, false), (true, false))] rfl)
  have fk := fix_congr F l nd (fix_mul F l nd fk (fk3 F I h1)) (mul_str F l true false false false [((true, true), (false, true)), ((true, false), (true, false)), ((true, false), (false, false)), ((true, true), (true, false)), ((false, false), (false, true))] rfl)
  exact ⟨le_of_has F I l nd hz fk, rz⟩
/-- the knowledge lies below the member that reads "the row of signs agrees with every common element" -/
theorem below {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (Kn F I h1) (Q0 F I h1) ∧ Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Q0 F I h1) (fun bs => nth bs 0) :=
  ⟨(ce0 F I h1).1, (ce0 F I h1).2⟩

/-- THE VERDICT true: in the kernel's lattice of projections, what is known is below it -/
theorem verdict {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) (qe (QZ12.projLat F I l nd) (val F I h1) Claim) :=
  verdict_true F I l nd (qs F I h1) (val F I h1) ix Claim (tied F I h1) (below F I h1).1 (below F I h1).2 rfl

/-! ### the knowledge is NOT the zero subspace (QZ29): one settled string after another halves the trace -/

/-- the settled answer `k1` is the member of its string -/
theorem hs0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (A0 F I h1) (Rf F false false [(false, false), (true, false), (false, true), (false, true), (true, false)]) := has_mem F I l nd h1 false [(false, false), (true, false), (false, true), (false, true), (true, false)] rfl
/-- the settled answer `k2` is the member of its string -/
theorem hs1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (A1 F I h1) (Rf F false false [(true, false), (false, true), (false, true), (true, false), (false, false)]) := has_mem F I l nd h1 false [(true, false), (false, true), (false, true), (true, false), (false, false)] rfl
/-- the settled answer `k3` is the member of its string -/
theorem hs2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (A2 F I h1) (Rf F false false [(false, true), (false, true), (true, false), (false, false), (true, false)]) := has_mem F I l nd h1 false [(false, true), (false, true), (true, false), (false, false), (true, false)] rfl
/-- the settled answer `k4` is the member of its string -/
theorem hs3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (A3 F I h1) (Rf F false false [(false, true), (true, false), (false, false), (true, false), (false, true)]) := has_mem F I l nd h1 false [(false, true), (true, false), (false, false), (true, false), (false, true)] rfl
/-- the whole space has a trace that is not zero -/
theorem t0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (QZ12.projLat F I l nd).top.1 ≠ F.zero := QZ29.top_ne F I l nd h1 [(false, false), (true, false), (false, true), (false, true), (true, false)] rfl
theorem kz1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (QZ12.projLat F I l nd).top.1 (A0 F I h1).1 :=
  comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (A0 F I h1).1)
def K1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (QZ12.projLat F I l nd).top (A0 F I h1) (kz1 F I h1)
def M1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := (QZ12.projLat F I l nd).meet (QZ12.projLat F I l nd).top (A0 F I h1)
theorem t1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (K1 F I h1).1 ≠ F.zero :=
  QZ29.step_ne F l nd (hs0 F I h1) (QZ29.sq_str F l nd false [(false, false), (false, false), (true, false), (false, false), (false, false)] rfl) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, false), (false, false), (true, false), (false, false), (false, false)]))
    (QZ28.anti_str F l false false false false [((false, false), (false, false)), ((false, false), (true, false)), ((true, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false))] rfl rfl) (t0 F I h1)
theorem b1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (K1 F I h1) (M1 F I h1) :=
  (QZ12.projLat F I l nd).le_meet ((QZ12.projLat F I l nd).le_trans (QZ29.pm_le_l F I l nd _ _ _) ((QZ12.projLat F I l nd).le_top _)) (QZ29.pm_le_r F I l nd _ _ _)
theorem kz2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (K1 F I h1).1 (A1 F I h1).1 :=
  comm_mul (mat_assoc F l nd) (comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (A1 F I h1).1)) (QZ29.comm_mem F l nd (hs0 F I h1) (hs1 F I h1) (comm_str F l false false false false [((false, false), (true, false)), ((true, false), (false, true)), ((false, true), (false, true)), ((false, true), (true, false)), ((true, false), (false, false))] rfl rfl))
def K2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (K1 F I h1) (A1 F I h1) (kz2 F I h1)
def M2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := (QZ12.projLat F I l nd).meet (M1 F I h1) (A1 F I h1)
/-- the string (Rf F false false [(false, false), (true, false), (false, false), (false, false), (false, false)]) commutes with the settled strings before `k2` (and anticommutes with its own) -/
theorem dk2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (Rf F false false [(false, false), (true, false), (false, false), (false, false), (false, false)]) (K1 F I h1).1 :=
  QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, false), (true, false), (false, false), (false, false), (false, false)])) (QZ29.comm_has F l nd (hs0 F I h1) (comm_str F l false false false false [((false, false), (false, false)), ((true, false), (true, false)), ((false, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false))] rfl rfl))
theorem t2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (K2 F I h1).1 ≠ F.zero :=
  QZ29.step_ne F l nd (hs1 F I h1) (QZ29.sq_str F l nd false [(false, false), (true, false), (false, false), (false, false), (false, false)] rfl) (dk2 F I h1)
    (QZ28.anti_str F l false false false false [((false, false), (true, false)), ((true, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false)), ((false, false), (false, false))] rfl rfl) (t1 F I h1)
theorem b2 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (K2 F I h1) (M2 F I h1) :=
  (QZ12.projLat F I l nd).le_meet ((QZ12.projLat F I l nd).le_trans (QZ29.pm_le_l F I l nd _ _ _) (b1 F I h1)) (QZ29.pm_le_r F I l nd _ _ _)
theorem kz3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (K2 F I h1).1 (A2 F I h1).1 :=
  comm_mul (mat_assoc F l nd) (comm_mul (mat_assoc F l nd) (comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (A2 F I h1).1)) (QZ29.comm_mem F l nd (hs0 F I h1) (hs2 F I h1) (comm_str F l false false false false [((false, false), (false, true)), ((true, false), (false, true)), ((false, true), (true, false)), ((false, true), (false, false)), ((true, false), (true, false))] rfl rfl))) (QZ29.comm_mem F l nd (hs1 F I h1) (hs2 F I h1) (comm_str F l false false false false [((true, false), (false, true)), ((false, true), (false, true)), ((false, true), (true, false)), ((true, false), (false, false)), ((false, false), (true, false))] rfl rfl))
def K3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (K2 F I h1) (A2 F I h1) (kz3 F I h1)
def M3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := (QZ12.projLat F I l nd).meet (M2 F I h1) (A2 F I h1)
/-- the string (Rf F false false [(true, false), (false, false), (false, false), (false, false), (false, false)]) commutes with the settled strings before `k3` (and anticommutes with its own) -/
theorem dk3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (Rf F false false [(true, false), (false, false), (false, false), (false, false), (false, false)]) (K2 F I h1).1 :=
  QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(true, false), (false, false), (false, false), (false, false), (false, false)])) (QZ29.comm_has F l nd (hs0 F I h1) (comm_str F l false false false false [((true, false), (false, false)), ((false, false), (true, false)), ((false, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false))] rfl rfl))) (QZ29.comm_has F l nd (hs1 F I h1) (comm_str F l false false false false [((true, false), (true, false)), ((false, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false)), ((false, false), (false, false))] rfl rfl))
theorem t3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (K3 F I h1).1 ≠ F.zero :=
  QZ29.step_ne F l nd (hs2 F I h1) (QZ29.sq_str F l nd false [(true, false), (false, false), (false, false), (false, false), (false, false)] rfl) (dk3 F I h1)
    (QZ28.anti_str F l false false false false [((true, false), (false, true)), ((false, false), (false, true)), ((false, false), (true, false)), ((false, false), (false, false)), ((false, false), (true, false))] rfl rfl) (t2 F I h1)
theorem b3 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (K3 F I h1) (M3 F I h1) :=
  (QZ12.projLat F I l nd).le_meet ((QZ12.projLat F I l nd).le_trans (QZ29.pm_le_l F I l nd _ _ _) (b2 F I h1)) (QZ29.pm_le_r F I l nd _ _ _)
theorem kz4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (K3 F I h1).1 (A3 F I h1).1 :=
  comm_mul (mat_assoc F l nd) (comm_mul (mat_assoc F l nd) (comm_mul (mat_assoc F l nd) (comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (A3 F I h1).1)) (QZ29.comm_mem F l nd (hs0 F I h1) (hs3 F I h1) (comm_str F l false false false false [((false, false), (false, true)), ((true, false), (true, false)), ((false, true), (false, false)), ((false, true), (true, false)), ((true, false), (false, true))] rfl rfl))) (QZ29.comm_mem F l nd (hs1 F I h1) (hs3 F I h1) (comm_str F l false false false false [((true, false), (false, true)), ((false, true), (true, false)), ((false, true), (false, false)), ((true, false), (true, false)), ((false, false), (false, true))] rfl rfl))) (QZ29.comm_mem F l nd (hs2 F I h1) (hs3 F I h1) (comm_str F l false false false false [((false, true), (false, true)), ((false, true), (true, false)), ((true, false), (false, false)), ((false, false), (true, false)), ((true, false), (false, true))] rfl rfl))
def K4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (K3 F I h1) (A3 F I h1) (kz4 F I h1)
def M4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := (QZ12.projLat F I l nd).meet (M3 F I h1) (A3 F I h1)
/-- the string (Rf F false false [(true, false), (true, false), (true, false), (true, false), (false, false)]) commutes with the settled strings before `k4` (and anticommutes with its own) -/
theorem dk4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (Rf F false false [(true, false), (true, false), (true, false), (true, false), (false, false)]) (K3 F I h1).1 :=
  QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(true, false), (true, false), (true, false), (true, false), (false, false)])) (QZ29.comm_has F l nd (hs0 F I h1) (comm_str F l false false false false [((true, false), (false, false)), ((true, false), (true, false)), ((true, false), (false, true)), ((true, false), (false, true)), ((false, false), (true, false))] rfl rfl))) (QZ29.comm_has F l nd (hs1 F I h1) (comm_str F l false false false false [((true, false), (true, false)), ((true, false), (false, true)), ((true, false), (false, true)), ((true, false), (true, false)), ((false, false), (false, false))] rfl rfl))) (QZ29.comm_has F l nd (hs2 F I h1) (comm_str F l false false false false [((true, false), (false, true)), ((true, false), (false, true)), ((true, false), (true, false)), ((true, false), (false, false)), ((false, false), (true, false))] rfl rfl))
theorem t4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (K4 F I h1).1 ≠ F.zero :=
  QZ29.step_ne F l nd (hs3 F I h1) (QZ29.sq_str F l nd false [(true, false), (true, false), (true, false), (true, false), (false, false)] rfl) (dk4 F I h1)
    (QZ28.anti_str F l false false false false [((true, false), (false, true)), ((true, false), (true, false)), ((true, false), (false, false)), ((true, false), (true, false)), ((false, false), (false, true))] rfl rfl) (t3 F I h1)
theorem b4 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (K4 F I h1) (M4 F I h1) :=
  (QZ12.projLat F I l nd).le_meet ((QZ12.projLat F I l nd).le_trans (QZ29.pm_le_l F I l nd _ _ _) (b3 F I h1)) (QZ29.pm_le_r F I l nd _ _ _)

/-- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE: a member with a trace that is not zero lies below it -/
theorem consistent {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : ¬ (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) (QZ12.projLat F I l nd).bot :=
  QZ29.consistent F I l nd (t4 F I h1) (b4 F I h1)
/-- … so the verdict true is not vacuous: what is known does NOT lie below the claim's negation -/
theorem not_opposite {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : ¬ (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) ((QZ12.projLat F I l nd).neg (qe (QZ12.projLat F I l nd) (val F I h1) Claim)) :=
  QZ29.not_opposite F I l nd (consistent F I h1) (verdict F I h1)

/-- the test of anticommutation SEES: the writer's string for k4 passes it, the string of identities does not -/
theorem check_sees : (sgnS [((true, false), (false, true)), ((true, false), (true, false)), ((true, false), (false, false)), ((true, false), (true, false)), ((false, false), (false, true))] == !(sgnS (swapS [((true, false), (false, true)), ((true, false), (true, false)), ((true, false), (false, false)), ((true, false), (true, false)), ((false, false), (false, true))]))) = true
    ∧ (sgnS [((false, false), (false, true)), ((false, false), (true, false)), ((false, false), (false, false)), ((false, false), (true, false)), ((false, false), (false, true))] == !(sgnS (swapS [((false, false), (false, true)), ((false, false), (true, false)), ((false, false), (false, false)), ((false, false), (true, false)), ((false, false), (false, true))]))) = false := ⟨rfl, rfl⟩

end QZ29C

namespace QZ29CU
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W

def l : List Nat := idx [(false, true)]
theorem nd : NoDup l := idx_nodup _

/-- `a` -/
def A0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(false, true)] rfl
/-- `b` -/
def A1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(true, false)] rfl
def val {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Nat → QZ12.Proj F l nd
  | 1 => A1 F I h1
  | _ => A0 F I h1

def Q0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := mem F I l nd h1 false [(true, false)] rfl
def ps {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : List (Mat α) := [(Q0 F I h1).1]
/-- the claim's questions are projections that commute with one another (the strings commute as bit-rows) -/
theorem qs {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Qs (matAlg F l nd) (ps F I h1) :=
  ⟨(Q0 F I h1).2.pr, trivial, trivial⟩
theorem rq0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Q0 F I h1) (fun bs => nth bs 0) := rq F I l nd (ps F I h1) 0 (Q0 F I h1) rfl

/-- the claim `b` -/
def Claim : V.Fm := (.atom 1)
def ix : Nat → Nat × Bool
  | 1 => (0, false)
  | _ => (0, false)
theorem tied {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Tied (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (val F I h1) ix Claim :=
  rq0 F I h1

/-- what is known: the settled answers, starting from the whole space -/
def Know : V.Fm := (.conj .top (.atom 0))

/-! ### the knowledge is NOT the zero subspace (QZ29): one settled string after another halves the trace -/

/-- the settled answer `a` is the member of its string -/
theorem hs0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (A0 F I h1) (Rf F false false [(false, true)]) := has_mem F I l nd h1 false [(false, true)] rfl
/-- the whole space has a trace that is not zero -/
theorem t0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (QZ12.projLat F I l nd).top.1 ≠ F.zero := QZ29.top_ne F I l nd h1 [(false, true)] rfl
def M1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := (QZ12.projLat F I l nd).meet (QZ12.projLat F I l nd).top (A0 F I h1)
theorem kz1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (QZ12.projLat F I l nd).top.1 (A0 F I h1).1 :=
  comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (A0 F I h1).1)
def K1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (QZ12.projLat F I l nd).top (A0 F I h1) (kz1 F I h1)
theorem t1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (K1 F I h1).1 ≠ F.zero :=
  QZ29.step_ne F l nd (hs0 F I h1) (QZ29.sq_str F l nd false [(true, false)] rfl) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(true, false)]))
    (QZ28.anti_str F l false false false false [((true, false), (false, true))] rfl rfl) (t0 F I h1)
theorem b1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (K1 F I h1) (M1 F I h1) :=
  (QZ12.projLat F I l nd).le_meet ((QZ12.projLat F I l nd).le_trans (QZ29.pm_le_l F I l nd _ _ _) ((QZ12.projLat F I l nd).le_top _)) (QZ29.pm_le_r F I l nd _ _ _)

/-- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE: a member with a trace that is not zero lies below it -/
theorem consistent {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : ¬ (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) (QZ12.projLat F I l nd).bot :=
  QZ29.consistent F I l nd (t1 F I h1) (b1 F I h1)

/-! ### the row of signs +X: the claim is true on it -/
namespace Wt
theorem hq0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd (Q0 F I h1) (Rf F false false [(true, false)]) := has_mem F I l nd h1 false [(true, false)] rfl
theorem u0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (matMul F l (K1 F I h1).1 (QZ12.projLat F I l nd).top.1) ≠ F.zero := QZ29.start_w F I l nd (t1 F I h1)
theorem cz1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (QZ12.projLat F I l nd).top.1 (Q0 F I h1).1 :=
  comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) (Q0 F I h1).1)
def E1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (QZ12.projLat F I l nd).top (Q0 F I h1) (cz1 F I h1)
/-- question 0 does not follow from the settled strings and the questions before it: (Rf F false false [(false, true)]) anticommutes with it and commutes with them -/
theorem u1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (matMul F l (K1 F I h1).1 (E1 F I h1).1) ≠ F.zero :=
  QZ29.step_w F l nd (cz1 F I h1) (hq0 F I h1) (QZ29.sq_str F l nd false [(false, true)] rfl)
    (QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, true)])) (QZ29.comm_has F l nd (hs0 F I h1) (comm_str F l false false false false [((false, true), (false, true))] rfl rfl)))
    (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, true)]))
    (QZ28.anti_str F l false false false false [((false, true), (true, false))] rfl rfl) (u0 F I h1)
theorem row {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (E1 F I h1) (Q0 F I h1) ∧ Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) (Q0 F I h1) (fun bs => nth bs 0) :=
  ⟨QZ29.pm_le_r F I l nd _ _ _,
   rq0 F I h1⟩
theorem ev {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (E1 F I h1) (qe (QZ12.projLat F I l nd) (val F I h1) Claim) :=
  verdict_true F I l nd (qs F I h1) (val F I h1) ix Claim (tied F I h1) (row F I h1).1 (row F I h1).2 rfl
end Wt

/-! ### the row of signs -X: the claim is false on it -/
namespace Wf
theorem hq0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Has F l nd ((QZ12.projLat F I l nd).neg (Q0 F I h1)) (Rf F true false [(true, false)]) := has_congr F l nd (has_neg F I l nd (has_mem F I l nd h1 false [(true, false)] rfl)) (neg_str F l false false [(true, false)] rfl)
theorem u0 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (matMul F l (K1 F I h1).1 (QZ12.projLat F I l nd).top.1) ≠ F.zero := QZ29.start_w F I l nd (t1 F I h1)
theorem cz1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : Comm (matAlg F l nd) (QZ12.projLat F I l nd).top.1 ((QZ12.projLat F I l nd).neg (Q0 F I h1)).1 :=
  comm_symm (matAlg F l nd) (QZ27A.comm_one (matAlg F l nd) ((QZ12.projLat F I l nd).neg (Q0 F I h1)).1)
def E1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ12.Proj F l nd := QZ29.pm F l nd (QZ12.projLat F I l nd).top ((QZ12.projLat F I l nd).neg (Q0 F I h1)) (cz1 F I h1)
/-- question 0 does not follow from the settled strings and the questions before it: (Rf F false false [(false, true)]) anticommutes with it and commutes with them -/
theorem u1 {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : QZ29.trc F l (matMul F l (K1 F I h1).1 (E1 F I h1).1) ≠ F.zero :=
  QZ29.step_w F l nd (cz1 F I h1) (hq0 F I h1) (QZ29.sq_str F l nd false [(false, true)] rfl)
    (QZ27A.comm_mul_r (matAlg F l nd) (mat_assoc F l nd) (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, true)])) (QZ29.comm_has F l nd (hs0 F I h1) (comm_str F l false false false false [((false, true), (false, true))] rfl rfl)))
    (QZ27A.comm_one (matAlg F l nd) (Rf F false false [(false, true)]))
    (QZ28.anti_str F l false false true false [((false, true), (true, false))] rfl rfl) (u0 F I h1)
theorem row {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (E1 F I h1) ((QZ12.projLat F I l nd).neg (Q0 F I h1)) ∧ Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps F I h1) ((QZ12.projLat F I l nd).neg (Q0 F I h1)) (fun bs => !nth bs 0) :=
  ⟨QZ29.pm_le_r F I l nd _ _ _,
   rneg F I l nd (qs F I h1) (rq0 F I h1)⟩
theorem ev {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : (QZ12.projLat F I l nd).le (E1 F I h1) ((QZ12.projLat F I l nd).neg (qe (QZ12.projLat F I l nd) (val F I h1) Claim)) :=
  verdict_false F I l nd (qs F I h1) (val F I h1) ix Claim (tied F I h1) (row F I h1).1 (row F I h1).2 rfl
end Wf

/-- THE VERDICT undetermined: what is known lies below neither the claim nor its negation -/
theorem undetermined {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero) : ¬ (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) (qe (QZ12.projLat F I l nd) (val F I h1) Claim) ∧ ¬ (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (val F I h1) Know) ((QZ12.projLat F I l nd).neg (qe (QZ12.projLat F I l nd) (val F I h1) Claim)) :=
  ⟨QZ29.witness_not_le F I l nd (Wf.u1 F I h1) (b1 F I h1) (Wf.ev F I h1),
   QZ29.witness_not_le_neg F I l nd (Wt.u1 F I h1) (b1 F I h1) (Wt.ev F I h1)⟩
end QZ29CU

#print axioms QZ29C.verdict
#print axioms QZ29C.consistent
#print axioms QZ29C.not_opposite
#print axioms QZ29C.check_sees
#print axioms QZ29CU.undetermined
