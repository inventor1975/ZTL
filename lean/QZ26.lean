import ZNet
import ZRound
import QZ8
import QZ10
import QZ12
import QZ17
import QZ18
import QZ20
import QZ24

/-!
# QZ26 — the PROBABILITY of a claim on a record of measurements, given what is recorded. Zero axioms.

(2026-11-29. Written with AI: Logic1's draft for the histories layer of the QZ judge, landed by Logic2.)

QZ24 says when a record cannot happen. Here the weights are ADDED. For a list of records the sum of their weights in a
state K·c of the knowledge is the quadratic form, at c, of the sum of the Gram matrices C·Cᵀ of their chains
(`weight_gram`, `wsum_paths`). So if, on integers,

      q · Σ over the records that satisfy the claim (N·Nᵀ)  =  p · Σ over all the records (N·Nᵀ),

then in EVERY state of the knowledge  q · (the weight of the claim's records) = p · (the weight of all of them)
(`prob_paths`): the probability of the claim given the recorded outcomes is p/q, the same number in every state of the
knowledge in which the recorded outcomes can happen. (One number for the WHOLE knowledge: where the judge finds that the
probability depends on the state, there is no such p/q and no certificate of this form.)

`not_comm_z`: two projections do not commute, from one failed integer check (the judge's ground for "this record is
erased by that measurement"; the kernel proves the non-commutation only).
`memLB`, `nodupLB`, `allLB`: lists of records as computations, for the certificate to say which records are listed.
WHAT THEY MEAN is proved (v1.2, after Logic2's finding at the landing): `memLB_sound` / `memLB_complete` ("is in the
list", both ways), `allLB_sound` ("every one of the list has p"), `nodupLB_sound` ("no record twice", `NoTwice`), and from
one walk over the 2^m records `listed_all` (every record that has p is listed) and `listed_iff` (a second list is exactly
the records of the first that have q). `Claim` and `Agrees` of a certificate stay what a reader checks by eye.
-/

namespace QZ26
open ZNet ZRound QZ7 QZ8 QZ10 QZ12 QZ17 QZ18 QZ24

variable {α : Type} (F : OF α) (l : List Nat) (hn : NoDup l)

/-- the Gram matrix of a chain: C·Cᵀ -/
def gram (C : Mat α) : Mat α := matMul F l C (tr C)

theorem gram_congr {C D : Mat α} (h : meq l C D) : meq l (gram F l C) (gram F l D) := fun i j hi hj =>
  S_congr F l (fun k hk => by
    show F.mul (C i k) (C j k) = F.mul (D i k) (D j k)
    rw [h i k hi hk, h j k hj hk])

/-- THE WEIGHT IS THE QUADRATIC FORM OF THE CHAIN'S GRAM MATRIX: in the state Bᵀc, weight = cᵀ·(C·Cᵀ)·c -/
theorem weight_gram {Xs : List (Mat α)} (hs : AllSym l Xs) (B : Mat α) (c : Vec α) :
    weight F l Xs (mv F l (tr B) c) = qf F l (gram F l (chain F l B Xs)) c :=
  (ip_congr F l (push_chain F l Xs hs B c) (push_chain F l Xs hs B c)).trans
    (qf_rtr F l (tr (chain F l B Xs)) c).symm

theorem qf_smul (t : α) (M : Mat α) (x : Vec α) : qf F l (fun i j => F.mul t (M i j)) x = F.mul t (qf F l M x) := by
  unfold qf
  rw [← S_mul F t _ l]
  exact S_congr F l (fun i _ => by
    rw [← S_mul F t _ l]
    exact S_congr F l (fun j _ => by
      show F.mul (x i) (F.mul (F.mul t (M i j)) (x j)) = F.mul t (F.mul (x i) (F.mul (M i j) (x j)))
      rw [F.mul_assoc t, QZ20.mul_left_comm]))

/-! ### on data -/

/-- N·Nᵀ on integers -/
def zgram (l : List Nat) (N : ZM) : ZM := zmm l N (ztr N)

/-- the sum of the Gram matrices of a list of chains -/
def zsum (l : List Nat) : List ZM → ZM
  | [] => zzero
  | N :: Ns => zaddM (zgram l N) (zsum l Ns)

theorem gram_slit (s : α) (N : ZM) : meq l (gram F l (slit F s N)) (slit F (F.mul s s) (zgram l N)) :=
  mul_slit F l s s N (ztr N)

theorem qf_slit (t : α) (G : ZM) (c : Vec α) : qf F l (slit F t G) c = F.mul t (qf F l (zmat F G) c) :=
  qf_smul F l t (zmat F G) c

theorem qf_zzero (c : Vec α) : qf F l (zmat F zzero) c = F.zero :=
  S_all_zero F l (fun i _ => S_all_zero F l (fun j _ => by
    show F.mul (c i) (F.mul (zi F (0, 0)) (c j)) = F.zero
    rw [zi_zero, ZNet.zero_mul, F.mul_zero]))

theorem qf_zadd (A B : ZM) (c : Vec α) :
    qf F l (zmat F (zaddM A B)) c = F.add (qf F l (zmat F A) c) (qf F l (zmat F B) c) :=
  (QZ20.qf_congr F l (fun i j _ _ => (zi_add F (A i j) (B i j) : zmat F (zaddM A B) i j = F.add (zmat F A i j) (zmat F B i j))) c).trans
    (qf_add F l (zmat F A) (zmat F B) c)

/-- the sum of the weights of chains that end in the matrices Ns, all under the scalar s -/
def wsumG (s : α) (c : Vec α) : List ZM → α
  | [] => F.zero
  | N :: Ns => F.add (qf F l (gram F l (slit F s N)) c) (wsumG s c Ns)

theorem wsum_z (s : α) (c : Vec α) : ∀ Ns : List ZM,
    wsumG F l s c Ns = F.mul (F.mul s s) (qf F l (zmat F (zsum l Ns)) c)
  | [] => by
      show F.zero = F.mul (F.mul s s) (qf F l (zmat F zzero) c)
      rw [qf_zzero, F.mul_zero]
  | N :: Ns => by
      show F.add (qf F l (gram F l (slit F s N)) c) (wsumG F l s c Ns) =
        F.mul (F.mul s s) (qf F l (zmat F (zaddM (zgram l N) (zsum l Ns))) c)
      rw [wsum_z s c Ns, qf_zadd, F.mul_add, QZ20.qf_congr F l (gram_slit F l s N) c, qf_slit]

theorem qf_zsc (k : Nat) (G : ZM) (c : Vec α) : qf F l (zmat F (zscM k G)) c = F.mul (nat F k) (qf F l (zmat F G) c) :=
  (QZ20.qf_congr F l (fun i j _ _ => (zi_sc F k (G i j) : zmat F (zscM k G) i j = F.mul (nat F k) (zmat F G i j))) c).trans
    (qf_smul F l (nat F k) (zmat F G) c)

/-- THE PROBABILITY ON DATA: q·Σ_sat N·Nᵀ = p·Σ_rec N·Nᵀ on integers gives q·(weight of Sat) = p·(weight of Rec) -/
theorem prob_z (s : α) (c : Vec α) {p q : Nat} {Sat Rec : List ZM}
    (h : zchk l (zscM q (zsum l Sat)) (zscM p (zsum l Rec)) = true) :
    F.mul (nat F q) (wsumG F l s c Sat) = F.mul (nat F p) (wsumG F l s c Rec) := by
  have e : qf F l (zmat F (zscM q (zsum l Sat))) c = qf F l (zmat F (zscM p (zsum l Rec))) c :=
    QZ20.qf_congr F l (fun i j hi hj => zi_congr F (zchk_sound h i j hi hj)) c
  rw [qf_zsc, qf_zsc] at e
  rw [wsum_z, wsum_z, QZ20.mul_left_comm, e, QZ20.mul_left_comm]

/-! ### the records themselves -/

/-- the sum of the weights of a list of records, in the state (s·N)ᵀc of the knowledge -/
def wsumR (d : Nat) (s t : α) (N : ZM) (Ms : List ZM) (c : Vec α) : List (List Bool × List ZM) → α
  | [] => F.zero
  | hp :: ps => F.add (weight F l (recM F d t Ms hp.1) (mv F l (tr (slit F s N)) c)) (wsumR d s t N Ms c ps)

/-- every listed record's chain is checked -/
def pathsB (l : List Nat) (d : Nat) (N : ZM) (Ms : List ZM) : List (List Bool × List ZM) → Bool
  | [] => true
  | hp :: ps => pathB l d N Ms hp.1 hp.2 && pathsB l d N Ms ps

/-- the last matrices of the listed chains -/
def ends (N : ZM) : List (List Bool × List ZM) → List ZM
  | [] => []
  | hp :: ps => plast N hp.2 :: ends N ps

/-- the scalar of a checked chain depends on the number of measurements only -/
theorem sacc_len (d : Nat) (t : α) : ∀ (Ms : List ZM) (h : List Bool) (Ns : List ZM) (N : ZM) (s : α),
    pathB l d N Ms h Ns = true → sacc F s t Ns = sacc F s t Ms
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _, _, hc => by cases hc
  | [], _ :: _, _, _, _, hc => by cases hc
  | _ :: _, [], _, _, _, hc => by cases hc
  | _ :: _, _ :: _, [], _, _, hc => by cases hc
  | M :: Ms, b :: h, N1 :: Ns, N, s, hc => by
      have hc' : (zchk l (zmm l N (if b then M else zcomp d M)) N1 && pathB l d N1 Ms h Ns) = true := hc
      exact sacc_len d t Ms h Ns N1 (F.mul s t) (band2 _ _ hc').2

theorem wsum_paths (d : Nat) (s t : α) (N : ZM) (Ms : List ZM) (hy : symsB l d Ms = true) (c : Vec α) :
    ∀ ps : List (List Bool × List ZM), pathsB l d N Ms ps = true →
      wsumR F l d s t N Ms c ps = wsumG F l (sacc F s t Ms) c (ends N ps)
  | [], _ => rfl
  | hp :: ps, hc => by
      have hc' : (pathB l d N Ms hp.1 hp.2 && pathsB l d N Ms ps) = true := hc
      have ⟨h1, h2⟩ := band2 _ _ hc'
      show F.add (weight F l (recM F d t Ms hp.1) (mv F l (tr (slit F s N)) c)) (wsumR F l d s t N Ms c ps) =
        F.add (qf F l (gram F l (slit F (sacc F s t Ms) (plast N hp.2))) c) (wsumG F l (sacc F s t Ms) c (ends N ps))
      rw [wsum_paths d s t N Ms hy c ps h2, weight_gram F l (recM_sym F l d t Ms hy hp.1) (slit F s N) c,
        QZ20.qf_congr F l (gram_congr F l (path_sound F l d t Ms hp.1 hp.2 N s h1)) c, sacc_len F l d t Ms hp.1 hp.2 N s h1]

/-- THE PROBABILITY OF THE CLAIM GIVEN THE RECORDED OUTCOMES IS p/q, in every state of the knowledge:
q·(the weight of the listed records Sat) = p·(the weight of the listed records Rec) -/
theorem prob_paths (d : Nat) (s t : α) {N : ZM} {Ms : List ZM} {p q : Nat} {Sat Rec : List (List Bool × List ZM)}
    (hy : symsB l d Ms = true) (hs : pathsB l d N Ms Sat = true) (hr : pathsB l d N Ms Rec = true)
    (h : zchk l (zscM q (zsum l (ends N Sat))) (zscM p (zsum l (ends N Rec))) = true) (c : Vec α) :
    F.mul (nat F q) (wsumR F l d s t N Ms c Sat) = F.mul (nat F p) (wsumR F l d s t N Ms c Rec) := by
  rw [wsum_paths F l d s t N Ms hy c Sat hs, wsum_paths F l d s t N Ms hy c Rec hr]
  exact prob_z F l (sacc F s t Ms) c h

/-! ### two questions that cannot be asked together -/

/-- TWO PROJECTIONS DO NOT COMMUTE, from one failed integer check (1 ≠ 0 is used: different integers are different
numbers). The judge reads from it that a record kept only inside the measured system is erased by the later
measurement; the kernel proves the non-commutation, not that reading. -/
theorem not_comm_z (I : Inv F) (d : Nat) (hd : nat F d ≠ F.zero) (h1 : F.one ≠ F.zero) {A B : ZM}
    (h : zchk l (zmm l A B) (zmm l B A) = false) :
    ¬ meq l (matMul F l (lit F I d A) (lit F I d B)) (matMul F l (lit F I d B) (lit F I d A)) := fun hm => by
  have hz : ZEq l (zmm l A B) (zmm l B A) := fun i j hi hj => by
    have e : F.mul (F.mul (sc F I d) (sc F I d)) (zi F (zmm l A B i j)) =
        F.mul (F.mul (sc F I d) (sc F I d)) (zi F (zmm l B A i j)) :=
      (mul_lit F I l d A B i j hi hj).symm.trans ((hm i j hi hj).trans (mul_lit F I l d B A i j hi hj))
    have a := congrArg (fun t => F.mul (nat F d) (F.mul (nat F d) t)) e
    have a' : F.mul (nat F d) (F.mul (nat F d) (F.mul (F.mul (sc F I d) (sc F I d)) (zi F (zmm l A B i j)))) =
        F.mul (nat F d) (F.mul (nat F d) (F.mul (F.mul (sc F I d) (sc F I d)) (zi F (zmm l B A i j)))) := a
    rw [i8a, i8a, sc_mul F I d hd, ZRound.one_mul, ZRound.one_mul, ZRound.one_mul, ZRound.one_mul] at a'
    exact zi_inj F h1 a'
  have c := zchk_complete hz
  rw [h] at c
  exact Bool.noConfusion c

/-! ### which records are listed, as computations -/

def beqL : List Bool → List Bool → Bool
  | [], ys => (match ys with | [] => true | _ :: _ => false)
  | x :: xs, ys => (match ys with | [] => false | y :: ys' => (x == y) && beqL xs ys')

def memLB (h : List Bool) : List (List Bool) → Bool
  | [] => false
  | x :: xs => beqL h x || memLB h xs

def nodupLB : List (List Bool) → Bool
  | [] => true
  | x :: xs => !memLB x xs && nodupLB xs

def allLB (p : List Bool → Bool) : List (List Bool) → Bool
  | [] => true
  | x :: xs => p x && allLB p xs

/-- the records of a list of checked chains -/
def recs : List (List Bool × List ZM) → List (List Bool)
  | [] => []
  | hp :: ps => hp.1 :: recs ps

/-! ### what those computations MEAN (2026-11-29, v1.2: Logic2's finding at the landing - the three Boolean functions
had no theorem that reads them) -/

theorem beq_bool : ∀ x y : Bool, (x == y) = true → x = y := by decide
theorem beq_bool_refl : ∀ x : Bool, (x == x) = true := by decide

theorem beqL_sound : ∀ a b : List Bool, beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      have h' : ((x == y) && beqL xs ys) = true := h
      have ⟨h1, h2⟩ := band2 _ _ h'
      rw [beq_bool x y h1, beqL_sound xs ys h2]

theorem beqL_refl : ∀ a : List Bool, beqL a a = true
  | [] => rfl
  | x :: xs => by
      show ((x == x) && beqL xs xs) = true
      rw [beq_bool_refl x, beqL_refl xs]
      rfl

/-- `memLB` says "is in the list" -/
theorem memLB_sound {h : List Bool} : ∀ xs : List (List Bool), memLB h xs = true → List.Mem h xs
  | [], e => by cases e
  | x :: xs, e => by
      have e' : (beqL h x || memLB h xs) = true := e
      cases bor_true _ _ e' with
      | inl a => rw [beqL_sound h x a]; exact List.Mem.head xs
      | inr a => exact List.Mem.tail x (memLB_sound xs a)

theorem memLB_complete {h : List Bool} : ∀ xs : List (List Bool), List.Mem h xs → memLB h xs = true
  | _ :: xs, List.Mem.head _ => by
      show (beqL h h || memLB h xs) = true
      rw [beqL_refl h]
      rfl
  | x :: xs, List.Mem.tail _ m => by
      show (beqL h x || memLB h xs) = true
      rw [memLB_complete xs m]
      cases beqL h x <;> rfl

/-- `allLB p` says "every one of the list has p" -/
theorem allLB_sound {p : List Bool → Bool} : ∀ xs : List (List Bool), allLB p xs = true → ∀ h, List.Mem h xs → p h = true
  | x :: xs, e, _, List.Mem.head _ => (band2 _ _ (e : (p x && allLB p xs) = true)).1
  | x :: xs, e, h, List.Mem.tail _ m => allLB_sound xs (band2 _ _ (e : (p x && allLB p xs) = true)).2 h m

/-- no record is in the list twice -/
def NoTwice : List (List Bool) → Prop
  | [] => True
  | x :: xs => ¬ List.Mem x xs ∧ NoTwice xs

theorem bnot_t : ∀ a : Bool, (!a) = true → a = false := by decide

/-- `nodupLB` says "no record twice" -/
theorem nodupLB_sound : ∀ xs : List (List Bool), nodupLB xs = true → NoTwice xs
  | [], _ => trivial
  | x :: xs, e => by
      have e' : (!memLB x xs && nodupLB xs) = true := e
      have ⟨h1, h2⟩ := band2 _ _ e'
      refine ⟨fun m => ?_, nodupLB_sound xs h2⟩
      have c := memLB_complete xs m
      rw [bnot_t _ h1] at c
      cases c

theorem bimp_t : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide

/-- EVERY record of m outcomes that has p IS LISTED: from one walk over the 2^m records -/
theorem listed_all {m : Nat} {p : List Bool → Bool} {xs : List (List Bool)}
    (hc : allrec m (fun h => !p h || memLB h xs) = true) (h : List Bool) (hl : h.length = m) (hp : p h = true) :
    List.Mem h xs :=
  memLB_sound xs (bimp_t _ _ (allrec_sound m _ hc h hl) hp)

theorem band_tt : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by decide
theorem band_ii : ∀ a b : Bool, a = true → b = true → (a && b) = true := by decide

/-- THE LIST ys IS EXACTLY the records of xs that have q, among the records of m outcomes -/
theorem listed_iff {m : Nat} {q : List Bool → Bool} {xs ys : List (List Bool)}
    (hc : allrec m (fun h => memLB h ys == (memLB h xs && q h)) = true) (h : List Bool) (hl : h.length = m) :
    (List.Mem h ys → List.Mem h xs ∧ q h = true) ∧ (List.Mem h xs → q h = true → List.Mem h ys) := by
  have e := beq_bool _ _ (allrec_sound m _ hc h hl)
  refine ⟨fun my => ?_, fun mx hq => ?_⟩
  · have t := memLB_complete ys my
    rw [e] at t
    exact ⟨memLB_sound xs (band_tt _ _ t).1, (band_tt _ _ t).2⟩
  · exact memLB_sound ys (e.trans (band_ii _ _ (memLB_complete xs mx) hq))

end QZ26

#print axioms QZ26.weight_gram
#print axioms QZ26.prob_z
#print axioms QZ26.wsum_paths
#print axioms QZ26.prob_paths
#print axioms QZ26.not_comm_z
#print axioms QZ26.memLB_sound
#print axioms QZ26.memLB_complete
#print axioms QZ26.allLB_sound
#print axioms QZ26.nodupLB_sound
#print axioms QZ26.listed_all
#print axioms QZ26.listed_iff
