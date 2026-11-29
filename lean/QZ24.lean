import ZNet
import ZRound
import QZ8
import QZ9
import QZ10
import QZ12
import QZ14
import QZ17
import QZ18
import QZ20

/-!
# QZ24 — a RECORD of measurements made one after another: its weight, and when it cannot happen. Zero axioms.

(2026-11-29. Written with AI: Logic1's draft for the histories layer of the QZ judge, landed by Logic2.)

The judge's layer of histories (`research/qz/histories.py`) reads a document that says WHEN each question is asked.
The outcomes of measurements made one after another form a record; with the state updated after every outcome
(Lüders) a record `X₁, …, X_m` - each `X_t` a question's projection or its complement - has in a state ψ the weight

      ⟨ψ| X₁ X₂ ⋯ X_m X_m ⋯ X₂ X₁ |ψ⟩ .

1. `weight_sand`  THE WEIGHT IS THE SANDWICH, for ANY number of steps: ⟨X_m⋯X₁ψ, X_m⋯X₁ψ⟩ = ψᵀ·(X₁⋯X_m X_m⋯X₁)·ψ for
                  symmetric X_t (`push`: the state carried through the record; `sand`: the operator; the EARLIEST
                  question is the outer one). `QZLG.seq_expect` is the two-step EXPECTATION read as a correlation; the
                  bridge between the two (it needs X² = X) is not proved here.
2. `push_chain`   on the states of a KNOWLEDGE - the combinations `Bᵀc` of the rows of a matrix B - the carried state
                  is `(B·X₁⋯X_m)ᵀ c`: the record is the CHAIN of products `chain B Xs`, computed once for all states.
3. `impossible`   the chain is zero  ⇒  the weight is zero in EVERY state of the knowledge: the record cannot happen.
   `chain_app`, `chain_zero`: a zero chain stays zero under any further measurements - one zero PREFIX settles every
                  record that begins with it.
4. `possible`     an entry of the chain is not zero  ⇒  in SOME state of the knowledge the weight is not zero.

On data (the integer matrices of QZ18): the chain of literals `(s)·N₀`, `(t)·M₁`, …, checked one product at a time on
integers, is the literal `(s·tᵐ)·N_m` (`path_sound`). `verdict_tree`: a TREE of records, every product checked on integers - a whole
record without a property p has weight zero in every state of the knowledge (a `zero` node closes every record below it; a
`skip` node says every record below has p, walked on Booleans). `possible_path`: one record whose checked chain has an
entry that is not zero - it can happen.

BOUNDARY, said. What a record's weight MEANS (the Lüders update) is the definition `push`; the kernel proves what
follows from it, not that Nature updates so. Nothing here is about which records a CLAIM names - that is ordinary
Boolean reading of the record, done on data in the certificate.
-/

namespace QZ24
open ZNet ZRound QZ7 QZ8 QZ10 QZ12 QZ17 QZ18

variable {α : Type} (F : OF α) (l : List Nat) (hn : NoDup l)

/-- B·X₁·⋯·X_m -/
def chain : Mat α → List (Mat α) → Mat α
  | B, [] => B
  | B, X :: Xs => chain (matMul F l B X) Xs

/-- the state carried through the record: X_m ⋯ X₁ ψ -/
def push : List (Mat α) → Vec α → Vec α
  | [], ψ => ψ
  | X :: Xs, ψ => push Xs (mv F l X ψ)

/-- the record's operator: X₁ ⋯ X_m X_m ⋯ X₁ (the earliest question is the outer one) -/
def sand : List (Mat α) → Mat α
  | [] => matOne F
  | X :: Xs => matMul F l (matMul F l X (sand Xs)) X

/-- the weight of the record in the state ψ -/
def weight (Xs : List (Mat α)) (ψ : Vec α) : α := ip F l (push F l Xs ψ) (push F l Xs ψ)

/-- every matrix of the record is symmetric -/
def AllSym : List (Mat α) → Prop
  | [] => True
  | X :: Xs => sym l X ∧ AllSym Xs

theorem push_congr : ∀ (Xs : List (Mat α)) {u v : Vec α}, veq l u v → veq l (push F l Xs u) (push F l Xs v)
  | [], _, _, h => h
  | _ :: Xs, _, _, h => push_congr Xs (mv_congr F l (fun _ _ _ _ => rfl) h)

theorem weight_nonneg (Xs : List (Mat α)) (ψ : Vec α) : F.le F.zero (weight F l Xs ψ) :=
  S_nonneg F l (fun _ _ => F.sq_nonneg _)

include hn in
/-- THE WEIGHT IS THE SANDWICH: ⟨X_m⋯X₁ψ, X_m⋯X₁ψ⟩ = ψᵀ·(X₁⋯X_m X_m⋯X₁)·ψ -/
theorem weight_sand : ∀ (Xs : List (Mat α)), AllSym l Xs → ∀ ψ : Vec α, weight F l Xs ψ = qf F l (sand F l Xs) ψ
  | [], _, ψ => by
      show ip F l ψ ψ = qf F l (matOne F) ψ
      rw [QZ20.qf_ip]
      exact ip_congr F l (fun _ _ => rfl) (fun i hi => (QZ20.mv_one F l hn ψ i hi).symm)
  | X :: Xs, hs, ψ => by
      show weight F l Xs (mv F l X ψ) = qf F l (matMul F l (matMul F l X (sand F l Xs)) X) ψ
      rw [weight_sand Xs hs.2 (mv F l X ψ), QZ20.qf_ip, QZ20.qf_ip]
      -- ⟨ψ, (X·S·X)ψ⟩ = ⟨ψ, X(S(Xψ))⟩ = ⟨Xψ, S(Xψ)⟩
      have e : veq l (mv F l (matMul F l (matMul F l X (sand F l Xs)) X) ψ)
          (mv F l X (mv F l (sand F l Xs) (mv F l X ψ))) := fun i _ => by
        rw [mv_mul F l (matMul F l X (sand F l Xs)) X ψ i, mv_mul F l X (sand F l Xs) (mv F l X ψ) i]
      rw [ip_congr F l (fun _ _ => rfl) e, ip_comm F l ψ, ip_mv_sym F l hs.1, ip_comm]

/-- on the knowledge spanned by the rows of B the carried state is the chain's: X_m⋯X₁(Bᵀc) = (B·X₁⋯X_m)ᵀc -/
theorem push_chain : ∀ (Xs : List (Mat α)), AllSym l Xs → ∀ (B : Mat α) (c : Vec α),
    veq l (push F l Xs (mv F l (tr B) c)) (mv F l (tr (chain F l B Xs)) c)
  | [], _, _, _ => fun _ _ => rfl
  | X :: Xs, hs, B, c => by
      show veq l (push F l Xs (mv F l X (mv F l (tr B) c))) (mv F l (tr (chain F l (matMul F l B X) Xs)) c)
      have e : veq l (mv F l X (mv F l (tr B) c)) (mv F l (tr (matMul F l B X)) c) := fun i hi => by
        rw [← mv_mul F l X (tr B) c i]
        exact mv_congr F l (fun a b ha hb => by
          rw [tr_mul F l B X a b ha hb]
          exact S_congr F l (fun k hk => by
            show F.mul (X a k) (tr B k b) = F.mul (tr X a k) (tr B k b)
            rw [tr_of_sym l hs.1 a k ha hk])) (fun _ _ => rfl) i hi
      exact fun i hi => (push_congr F l Xs e i hi).trans (push_chain Xs hs.2 (matMul F l B X) c i hi)

/-- 3. THE RECORD CANNOT HAPPEN: a zero chain gives weight zero in every state of the knowledge -/
theorem impossible {Xs : List (Mat α)} (hs : AllSym l Xs) {B : Mat α} (h : meq l (chain F l B Xs) (matZero F))
    (c : Vec α) : weight F l Xs (mv F l (tr B) c) = F.zero := by
  have z : veq l (push F l Xs (mv F l (tr B) c)) (vzero F) := fun i hi =>
    (push_chain F l Xs hs B c i hi).trans (S_all_zero F l (fun k hk => by
      show F.mul (chain F l B Xs k i) (c k) = F.zero
      rw [h k i hk hi]
      exact ZNet.zero_mul F (c k)))
  exact ip_zero_l F l z _

theorem chain_congr : ∀ (Xs : List (Mat α)) {B B' : Mat α}, meq l B B' → meq l (chain F l B Xs) (chain F l B' Xs)
  | [], _, _, h => h
  | X :: Xs, _, _, h => chain_congr Xs (fun i j hi _ => S_congr F l (fun k hk => by
      show F.mul _ (X k j) = F.mul _ (X k j)
      rw [h i k hi hk]))

theorem chain_app : ∀ (Xs Ys : List (Mat α)) (B : Mat α), chain F l B (Xs ++ Ys) = chain F l (chain F l B Xs) Ys
  | [], _, _ => rfl
  | X :: Xs, Ys, B => chain_app Xs Ys (matMul F l B X)

theorem chain_zero : ∀ (Ys : List (Mat α)) {Z : Mat α}, meq l Z (matZero F) → meq l (chain F l Z Ys) (matZero F)
  | [], _, h => h
  | Y :: Ys, _, h => chain_zero Ys (fun i j hi _ => S_all_zero F l (fun k hk => by
      show F.mul _ (Y k j) = F.zero
      rw [h i k hi hk]
      exact ZNet.zero_mul F (Y k j)))

/-- A ZERO PREFIX: whatever is measured after it, the record stays impossible -/
theorem prefix_zero {Xs : List (Mat α)} {B : Mat α} (h : meq l (chain F l B Xs) (matZero F)) (Ys : List (Mat α)) :
    meq l (chain F l B (Xs ++ Ys)) (matZero F) := by
  rw [chain_app]
  exact chain_zero F l Ys h

include hn in
/-- 4. THE RECORD CAN HAPPEN: an entry of the chain that is not zero gives a state of the knowledge of weight ≠ 0 -/
theorem possible {Xs : List (Mat α)} (hs : AllSym l Xs) {B : Mat α} {i j : Nat} (hi : List.Mem i l) (hj : List.Mem j l)
    (h : chain F l B Xs i j ≠ F.zero) :
    weight F l Xs (mv F l (tr B) (fun k => if k = i then F.one else F.zero)) ≠ F.zero := fun w => by
  have z := zero_of_ip_self F _ l w j hj
  have e := push_chain F l Xs hs B (fun k => if k = i then F.one else F.zero) j hj
  rw [z] at e
  apply h
  have d : mv F l (tr (chain F l B Xs)) (fun k => if k = i then F.one else F.zero) j = chain F l B Xs i j :=
    S_delta F (fun k => chain F l B Xs k j) i l hn hi
  rw [← d]
  exact e.symm

/-! ### on data: the integer matrices of QZ18 -/

section Data
open QZ18

/-- (s)·N: an integer matrix under a scalar (`QZ18.lit F I d N` is `slit F (sc F I d) N`) -/
def slit (s : α) (N : ZM) : Mat α := fun i j => F.mul s (zi F (N i j))

def zzero : ZM := fun _ _ => (0, 0)

theorem band2 : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by decide

theorem slit_zero (s : α) {N : ZM} (h : ZEq l N zzero) : meq l (slit F s N) (matZero F) := fun i j hi hj => by
  show F.mul s (zi F (N i j)) = F.zero
  have e : zi F (N i j) = zi F ((0, 0) : Z2) := zi_congr F (h i j hi hj)
  rw [e, zi_zero, F.mul_zero]

theorem mul_slit (s t : α) (A B : ZM) :
    meq l (matMul F l (slit F s A) (slit F t B)) (slit F (F.mul s t) (zmm l A B)) := fun i j _ _ => by
  show S F l (fun k => F.mul (F.mul s (zi F (A i k))) (F.mul t (zi F (B k j)))) =
    F.mul (F.mul s t) (zi F (zS l (fun k => zmul (A i k) (B k j))))
  rw [zi_S, ← S_mul F (F.mul s t) (fun k => zi F (zmul (A i k) (B k j))) l]
  exact S_congr F l (fun k _ => by
    show F.mul (F.mul s (zi F (A i k))) (F.mul t (zi F (B k j))) = F.mul (F.mul s t) (zi F (zmul (A i k) (B k j)))
    rw [zi_mul, F.mul_assoc s, ← F.mul_assoc (zi F (A i k)) t, F.mul_comm (zi F (A i k)) t, F.mul_assoc t,
      ← F.mul_assoc s t])

/-- ONE STEP, CHECKED ON INTEGERS: N·M = N₁ gives (s·N)·(t·M) = (s·t)·N₁ -/
theorem step_z (s t : α) {N M N1 : ZM} (h : zchk l (zmm l N M) N1 = true) :
    meq l (matMul F l (slit F s N) (slit F t M)) (slit F (F.mul s t) N1) := fun i j hi hj =>
  (mul_slit F l s t N M i j hi hj).trans (by
    show F.mul (F.mul s t) (zi F (zmm l N M i j)) = F.mul (F.mul s t) (zi F (N1 i j))
    rw [zi_congr F (zchk_sound h i j hi hj)])

/-- the matrices of a record on data: for each question its matrix M (outcome yes) or d·1 − M (outcome no) -/
def recM (d : Nat) (t : α) : List ZM → List Bool → List (Mat α)
  | [], _ => []
  | M :: Ms, h => (match h with
      | [] => []
      | b :: h' => slit F t (if b then M else zcomp d M) :: recM d t Ms h')

/-- every question's matrix and its complement are symmetric (checked on integers) -/
def symsB (l : List Nat) (d : Nat) : List ZM → Bool
  | [] => true
  | M :: Ms => zchk l (ztr M) M && zchk l (ztr (zcomp d M)) (zcomp d M) && symsB l d Ms

theorem slit_sym (t : α) {M : ZM} (h : zchk l (ztr M) M = true) : sym l (slit F t M) := fun i j hi hj => by
  show F.mul t (zi F (M i j)) = F.mul t (zi F (M j i))
  have e : zi F (M i j) = zi F (M j i) := zi_congr F (zchk_sound h j i hj hi)
  rw [e]

theorem recM_sym (d : Nat) (t : α) : ∀ (Ms : List ZM), symsB l d Ms = true → ∀ h : List Bool, AllSym l (recM F d t Ms h)
  | [], _, _ => trivial
  | _ :: _, _, [] => trivial
  | M :: Ms, hs, b :: h => by
      have ⟨h1, h2, h3⟩ := band3 _ _ _ hs
      refine ⟨?_, recM_sym d t Ms h3 h⟩
      cases b
      · exact slit_sym F l t h2
      · exact slit_sym F l t h1

/-- every record of k outcomes has p (walked on Booleans - no matrix is touched) -/
def allrec : Nat → (List Bool → Bool) → Bool
  | 0, p => p []
  | k + 1, p => allrec k (fun r => p (true :: r)) && allrec k (fun r => p (false :: r))

theorem allrec_sound : ∀ (k : Nat) (p : List Bool → Bool), allrec k p = true → ∀ h : List Bool, h.length = k → p h = true
  | 0, _, hc, [], _ => hc
  | 0, _, _, _ :: _, hl => by cases hl
  | _ + 1, _, _, [], hl => by cases hl
  | k + 1, p, hc, b :: h, hl => by
      have hc' : (allrec k (fun r => p (true :: r)) && allrec k (fun r => p (false :: r))) = true := hc
      have ⟨h1, h2⟩ := band2 _ _ hc'
      cases b
      · exact allrec_sound k (fun r => p (false :: r)) h2 h (Nat.succ.inj hl)
      · exact allrec_sound k (fun r => p (true :: r)) h1 h (Nat.succ.inj hl)

/-- THE TREE OF RECORDS, on data. `zero`: the chain so far is the zero matrix - no record below can happen.
`skip`: every record below has the property (walked on Booleans) - nothing to prove, no matrix needed.
`leaf`: a whole record (every question answered) that is not shown impossible. `node Ny ty Nn tn`: the chain after
the next question answered yes (Ny) and no (Nn), each with its subtree. -/
inductive Tree where
  | zero : Tree
  | skip : Tree
  | leaf : Tree
  | node : ZM → Tree → ZM → Tree → Tree

/-- the check of a tree against a property p of whole records: every product is checked, every `zero` is a zero
matrix, and every whole record left as a `leaf` has p -/
def treeB (l : List Nat) (d : Nat) : Tree → (List Bool → Bool) → ZM → List ZM → Bool
  | .zero, _, N, _ => zchk l N zzero
  | .skip, p, _, Ms => allrec Ms.length p
  | .leaf, p, _, Ms => (match Ms with | [] => p [] | _ :: _ => false)
  | .node Ny ty Nn tn, p, N, Ms =>
      (match Ms with
       | [] => false
       | M :: Ms' => zchk l (zmm l N M) Ny && zchk l (zmm l N (zcomp d M)) Nn &&
           treeB l d ty (fun r => p (true :: r)) Ny Ms' && treeB l d tn (fun r => p (false :: r)) Nn Ms')

/-- THE TREE IS SOUND: a whole record without p has a zero chain on the knowledge (s)·N -/
theorem tree_sound (d : Nat) (t : α) : ∀ (T : Tree) (p : List Bool → Bool) (N : ZM) (Ms : List ZM) (s : α),
    treeB l d T p N Ms = true → ∀ h : List Bool, h.length = Ms.length → p h = false →
    meq l (chain F l (slit F s N) (recM F d t Ms h)) (matZero F)
  | .zero, _, _, _, s, hc, _, _, _ => chain_zero F l _ (slit_zero F l s (zchk_sound hc))
  | .skip, p, _, Ms, _, hc, h, hl, hp => by
      have e := allrec_sound Ms.length p hc h hl
      rw [e] at hp
      cases hp
  | .leaf, p, _, [], _, hc, [], _, hp => by
      have hc' : p [] = true := hc
      rw [hc'] at hp
      cases hp
  | .leaf, _, _, [], _, _, _ :: _, hl, _ => by cases hl
  | .leaf, _, _, _ :: _, _, hc, _, _, _ => by cases hc
  | .node _ _ _ _, _, _, [], _, hc, _, _, _ => by cases hc
  | .node _ _ _ _, _, _, _ :: _, _, _, [], hl, _ => by cases hl
  | .node Ny ty Nn tn, p, N, M :: Ms, s, hc, b :: h, hl, hp => by
      have hc' : (zchk l (zmm l N M) Ny && zchk l (zmm l N (zcomp d M)) Nn &&
           treeB l d ty (fun r => p (true :: r)) Ny Ms && treeB l d tn (fun r => p (false :: r)) Nn Ms) = true := hc
      have ⟨h1, h2, h3, h4⟩ := band4 _ _ _ _ hc'
      have hl' : h.length = Ms.length := Nat.succ.inj hl
      cases b
      · exact fun i j hi hj => (chain_congr F l (recM F d t Ms h) (step_z F l s t h2) i j hi hj).trans
          (tree_sound d t tn (fun r => p (false :: r)) Nn Ms (F.mul s t) h4 h hl' hp i j hi hj)
      · exact fun i j hi hj => (chain_congr F l (recM F d t Ms h) (step_z F l s t h1) i j hi hj).trans
          (tree_sound d t ty (fun r => p (true :: r)) Ny Ms (F.mul s t) h3 h hl' hp i j hi hj)

/-- THE VERDICT OF A TREE: a whole record without p has weight zero in EVERY state of the knowledge -/
theorem verdict_tree (d : Nat) (s t : α) {T : Tree} {p : List Bool → Bool} {NB : ZM} {Ms : List ZM}
    (hs : symsB l d Ms = true) (hc : treeB l d T p NB Ms = true) (h : List Bool) (hl : h.length = Ms.length)
    (hp : p h = false) (c : Vec α) :
    weight F l (recM F d t Ms h) (mv F l (tr (slit F s NB)) c) = F.zero :=
  impossible F l (recM_sym F l d t Ms hs h) (tree_sound F l d t T p NB Ms s hc h hl hp) c

/-- ONE RECORD, its chain checked step by step: the questions' matrices, the outcomes, the chain's matrices -/
def pathB (l : List Nat) (d : Nat) : ZM → List ZM → List Bool → List ZM → Bool
  | _, [], h, Ns => (match h with
      | [] => (match Ns with | [] => true | _ :: _ => false)
      | _ :: _ => false)
  | N, M :: Ms, h, Ns => (match h with
      | [] => false
      | b :: h' => (match Ns with
          | [] => false
          | N1 :: Ns' => zchk l (zmm l N (if b then M else zcomp d M)) N1 && pathB l d N1 Ms h' Ns'))

def plast : ZM → List ZM → ZM
  | N, [] => N
  | _, N1 :: Ns => plast N1 Ns

/-- the scalar of the chain: s·t·…·t -/
def sacc (s t : α) : List ZM → α
  | [] => s
  | _ :: Ns => sacc (F.mul s t) t Ns

theorem path_sound (d : Nat) (t : α) : ∀ (Ms : List ZM) (h : List Bool) (Ns : List ZM) (N : ZM) (s : α),
    pathB l d N Ms h Ns = true →
    meq l (chain F l (slit F s N) (recM F d t Ms h)) (slit F (sacc F s t Ns) (plast N Ns))
  | [], [], [], _, _, _ => fun _ _ _ _ => rfl
  | [], [], _ :: _, _, _, hc => by cases hc
  | [], _ :: _, _, _, _, hc => by cases hc
  | _ :: _, [], _, _, _, hc => by cases hc
  | _ :: _, _ :: _, [], _, _, hc => by cases hc
  | M :: Ms, b :: h, N1 :: Ns, N, s, hc => by
      have hc' : (zchk l (zmm l N (if b then M else zcomp d M)) N1 && pathB l d N1 Ms h Ns) = true := hc
      have ⟨h1, h2⟩ := band2 _ _ hc'
      exact fun i j hi hj => (chain_congr F l (recM F d t Ms h) (step_z F l s t h1) i j hi hj).trans
        (path_sound d t Ms h Ns N1 (F.mul s t) h2 i j hi hj)

theorem sacc_ne {t : α} (ht : t ≠ F.zero) : ∀ (Ns : List ZM) {s : α}, s ≠ F.zero → sacc F s t Ns ≠ F.zero
  | [], _, hs => hs
  | _ :: Ns, _, hs => sacc_ne ht Ns (fun e => (F.mul_eq_zero e).elim hs ht)

include hn in
/-- A RECORD THAT CAN HAPPEN: its chain, checked, has an entry that is not zero - so in some state of the knowledge
(the i-th row of it) its weight is not zero -/
theorem possible_path (h1 : F.one ≠ F.zero) (d : Nat) {s t : α} (hs : s ≠ F.zero) (ht : t ≠ F.zero)
    {Ms : List ZM} {h : List Bool} {Ns : List ZM} {N : ZM} (hy : symsB l d Ms = true)
    (hc : pathB l d N Ms h Ns = true) {i j : Nat} (hi : List.Mem i l) (hj : List.Mem j l)
    (hz : zeqB (plast N Ns i j) (0, 0) = false) :
    weight F l (recM F d t Ms h) (mv F l (tr (slit F s N)) (fun k => if k = i then F.one else F.zero)) ≠ F.zero :=
  possible F l hn (recM_sym F l d t Ms hy h) hi hj (fun e => by
    rw [path_sound F l d t Ms h Ns N s hc i j hi hj] at e
    have e' : F.mul (sacc F s t Ns) (zi F (plast N Ns i j)) = F.zero := e
    cases F.mul_eq_zero e' with
    | inl a => exact sacc_ne F ht Ns hs a
    | inr a =>
        have z : zeq (plast N Ns i j) (0, 0) := zi_inj F h1 (a.trans (zi_zero F).symm)
        rw [zeqB_complete z] at hz
        cases hz)

/-- the matrix of the outcome NO is the complement of the question's projection: (1/d)·(d·1 − M) = 1 − (1/d)·M -/
theorem recM_no (I : Inv F) (d : Nat) (hd : nat F d ≠ F.zero) (M : ZM) :
    meq l (slit F (sc F I d) (zcomp d M)) (QZ18.mng F (lit F I d M)) := lit_ng F I l d hd M

theorem bor_true : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by decide

/-- an index is in the list, as a computation -/
theorem mem_of {a : Nat} : ∀ l : List Nat, memB a l = true → List.Mem a l
  | [], h => by cases h
  | b :: l, h => by
      have h' : (decide (a = b) || memB a l) = true := h
      cases bor_true _ _ h' with
      | inl e => rw [of_decide_eq_true e]; exact List.Mem.head l
      | inr e => exact List.Mem.tail b (mem_of l e)

theorem sc_ne (I : Inv F) (h1 : F.one ≠ F.zero) (d : Nat) (hd : nat F d ≠ F.zero) : sc F I d ≠ F.zero := fun e => by
  have m := sc_mul F I d hd
  rw [e, ZNet.zero_mul] at m
  exact h1 m.symm

end Data

end QZ24

#print axioms QZ24.weight_sand
#print axioms QZ24.push_chain
#print axioms QZ24.impossible
#print axioms QZ24.prefix_zero
#print axioms QZ24.possible
#print axioms QZ24.verdict_tree
#print axioms QZ24.possible_path
#print axioms QZ24.recM_no
#print axioms QZ24.sc_ne
#print axioms QZ24.mem_of
