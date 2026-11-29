import QZ28

/-!
# QZ28C — CONTROL of QZ28 on five qubits: a code DETECTS an error; a knowledge that cannot hold. Zero axioms.

(2026-11-29. Written with AI: Logic1. By hand; the shape the certificate writer will emit.)

The five-qubit code [[5,1,3]]: g1 = XZZXI, g2 = IXZZX, g3 = XIXZZ, g4 = ZXIXZ. The error e = XIIII anticommutes with g4.

  `detects`        "the code space meets neither e nor ¬e":  ¬(g1 ∧ g2 ∧ g3 ∧ g4 ∧ e) ∧ ¬(g1 ∧ g2 ∧ g3 ∧ g4 ∧ ¬e)
                   lies above EVERY member of the lattice - it is the whole space, whatever is known.
                   (calibration E4, section D5: the judge says TRUE IN THE LATTICE with nothing known.)
  `inconsistent`   ZIIII and XIIII both settled "+1": what is known lies below ⊥ (the judge: INCONSISTENT).
  `inconsistent2`  ZZIII settled "+1" and −ZZIII settled "+1": the same, through the product −1.
  `check_sees`     g1 and g2 COMMUTE: the test `anti_str` asks for answers "no" on them - a commuting pair cannot be
                   passed off as an anticommuting one.

The limit said in QZ28's head holds: for the two inconsistent documents every "known ≤ claim" is true as well.
-/

namespace QZ28C
open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W QZ28

def cI : Bool × Bool := (false, false)
def cX : Bool × Bool := (true, false)
def cZ : Bool × Bool := (false, true)
def g1 : List (Bool × Bool) := [cX, cZ, cZ, cX, cI]
def g2 : List (Bool × Bool) := [cI, cX, cZ, cZ, cX]
def g3 : List (Bool × Bool) := [cX, cI, cX, cZ, cZ]
def g4 : List (Bool × Bool) := [cZ, cX, cI, cX, cZ]
def e : List (Bool × Bool) := [cX, cI, cI, cI, cI]
def z1 : List (Bool × Bool) := [cZ, cI, cI, cI, cI]
def zz : List (Bool × Bool) := [cZ, cZ, cI, cI, cI]
/-- g4 against e, letter by letter -/
def Z4e : List ((Bool × Bool) × (Bool × Bool)) := [(cZ, cX), (cX, cI), (cI, cI), (cX, cI), (cZ, cI)]
def Zze : List ((Bool × Bool) × (Bool × Bool)) := [(cZ, cX), (cI, cI), (cI, cI), (cI, cI), (cI, cI)]
def Zzz : List ((Bool × Bool) × (Bool × Bool)) := [(cZ, cZ), (cZ, cZ), (cI, cI), (cI, cI), (cI, cI)]
def Z12 : List ((Bool × Bool) × (Bool × Bool)) := [(cX, cI), (cZ, cX), (cZ, cZ), (cX, cZ), (cI, cX)]

def l : List Nat := idx g1
theorem nd : NoDup l := idx_nodup g1

variable {α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero)

def A0 := mem F I l nd h1 false g1 rfl
def A1 := mem F I l nd h1 false g2 rfl
def A2 := mem F I l nd h1 false g3 rfl
def A3 := mem F I l nd h1 false g4 rfl
def A4 := mem F I l nd h1 false e rfl
def val : Nat → QZ12.Proj F l nd
  | 1 => A1 F I h1
  | 2 => A2 F I h1
  | 3 => A3 F I h1
  | 4 => A4 F I h1
  | _ => A0 F I h1

/-- the code space and the error, as the claim writes them -/
def Code : V.Fm := .conj (.conj (.conj (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)
def Claim : V.Fm := .conj (.neg (.conj Code (.atom 4))) (.neg (.conj Code (.neg (.atom 4))))

/-- g4 ∧ e ≤ ⊥ and g4 ∧ ¬e ≤ ⊥: g4 and e anticommute (as bit-rows: `rfl`) -/
theorem ge : (QZ12.projLat F I l nd).le ((QZ12.projLat F I l nd).meet (A3 F I h1) (A4 F I h1)) (QZ12.projLat F I l nd).bot :=
  meet_bot F I l nd (has_mem F I l nd h1 false g4 rfl) (has_mem F I l nd h1 false e rfl)
    (anti_str F l false (yS g4) false (yS e) Z4e rfl rfl)
theorem gne : (QZ12.projLat F I l nd).le
    ((QZ12.projLat F I l nd).meet (A3 F I h1) ((QZ12.projLat F I l nd).neg (A4 F I h1))) (QZ12.projLat F I l nd).bot :=
  meet_bot F I l nd (has_mem F I l nd h1 false g4 rfl)
    (has_congr F l nd (has_neg F I l nd (has_mem F I l nd h1 false e rfl)) (neg_str F l false (yS e) e rfl))
    (anti_str F l false (yS g4) true (yS e) Z4e rfl rfl)

/-- THE CODE DETECTS e: the claim lies above every member of the lattice -/
theorem detects (s : QZ12.Proj F l nd) : (QZ12.projLat F I l nd).le s (qe (QZ12.projLat F I l nd) (val F I h1) Claim) :=
  (QZ12.projLat F I l nd).le_meet
    (up_neg F I l nd
      ((QZ12.projLat F I l nd).le_trans
        ((QZ12.projLat F I l nd).le_meet
          ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _))
          ((QZ12.projLat F I l nd).meet_le_r _ _))
        (ge F I h1)) s)
    (up_neg F I l nd
      ((QZ12.projLat F I l nd).le_trans
        ((QZ12.projLat F I l nd).le_meet
          ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _))
          ((QZ12.projLat F I l nd).meet_le_r _ _))
        (gne F I h1)) s)

/-! ### a knowledge that cannot hold -/

def B0 := mem F I l nd h1 false z1 rfl
def B1 := mem F I l nd h1 false e rfl
def valK : Nat → QZ12.Proj F l nd
  | 0 => B0 F I h1
  | _ => B1 F I h1
def Know : V.Fm := .conj (.conj .top (.atom 0)) (.atom 1)

/-- INCONSISTENT: ZIIII and XIIII both settled "+1" -/
theorem inconsistent :
    (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (valK F I h1) Know) (QZ12.projLat F I l nd).bot :=
  (QZ12.projLat F I l nd).le_trans
    ((QZ12.projLat F I l nd).le_meet
      ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _))
      ((QZ12.projLat F I l nd).meet_le_r _ _))
    (meet_bot F I l nd (has_mem F I l nd h1 false z1 rfl) (has_mem F I l nd h1 false e rfl)
      (anti_str F l false (yS z1) false (yS e) Zze rfl rfl))

def C0 := mem F I l nd h1 false zz rfl
def C1 := mem F I l nd h1 true zz rfl
def valM : Nat → QZ12.Proj F l nd
  | 0 => C0 F I h1
  | _ => C1 F I h1

/-- INCONSISTENT through the product: ZZIII and −ZZIII both settled "+1"; their product is −1 -/
theorem inconsistent2 :
    (QZ12.projLat F I l nd).le (qe (QZ12.projLat F I l nd) (valM F I h1) Know) (QZ12.projLat F I l nd).bot :=
  below_bot_of_minus F I l nd
    (fix_congr F l nd
      (fix_mul F l nd
        (fix_of_le F I l nd (has_mem F I l nd h1 false zz rfl)
          ((QZ12.projLat F I l nd).le_trans ((QZ12.projLat F I l nd).meet_le_l _ _) ((QZ12.projLat F I l nd).meet_le_r _ _)))
        (fix_of_le F I l nd (has_mem F I l nd h1 true zz rfl) ((QZ12.projLat F I l nd).meet_le_r _ _)))
      (mul_str F l false (yS zz) true (yS zz) Zzz rfl))
    (minus_one_str F l (mulS Zzz) rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩)

/-- THE CHECK SEES A COMMUTING PAIR: g1 and g2 commute, so the test of `anti_str` answers "no" for them -/
theorem check_sees : (sgnS Z12 == !(sgnS (swapS Z12))) = false ∧ (sgnS Z4e == !(sgnS (swapS Z4e))) = true := ⟨rfl, rfl⟩

end QZ28C

#print axioms QZ28C.detects
#print axioms QZ28C.inconsistent
#print axioms QZ28C.inconsistent2
#print axioms QZ28C.check_sees
