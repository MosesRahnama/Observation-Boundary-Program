/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ArithmeticConsequences
import Mathlib.NumberTheory.SumFourSquares

set_option autoImplicit false

/-!
# A single supplied test over two binary symbols on every natural tail

Four squares encode independent positive inputs relative to one
origin variable. The same variable supplies the base value for sums and products.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

/-- The origin has index zero. Four distinct coordinates encode each input. -/
def distSq (o x : ℕ) : ℕ := (((x : ℤ) - o) ^ 2).toNat

def readPos (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  distSq (a 0) (a (4*i+1)) + distSq (a 0) (a (4*i+2)) +
  distSq (a 0) (a (4*i+3)) + distSq (a 0) (a (4*i+4)) + 1

theorem readPos_surj (c : ℕ) (m : ℕ → ℕ) (hm : ∀ i, 1 ≤ m i) :
    ∃ a : ℕ → ℕ, (∀ i, c ≤ a i) ∧ readPos a = m := by
  choose u v s t h using fun i => Nat.sum_four_squares (m i - 1)
  let coord (i j : ℕ) := if j = 0 then u i else if j = 1 then v i
    else if j = 2 then s i else t i
  let a : ℕ → ℕ := fun k => if k = 0 then c else c + coord ((k-1)/4) ((k-1)%4)
  refine ⟨a,fun k => ?_,funext fun i => ?_⟩
  · dsimp [a]
    split <;> omega
  · have atIdx (k j : ℕ) (hk : k = 4*i + j + 1) (hj : j < 4) :
        a k = c + coord i j := by
      have hn : k ≠ 0 := by omega
      have hq : (k-1)/4 = i := by omega
      have hr : (k-1)%4 = j := by omega
      simp only [a, if_neg hn, hq, hr]
    have e (z : ℕ) : distSq c (c+z) = z ^ 2 := by
      rw [distSq, Nat.cast_add, add_sub_cancel_left, ← Nat.cast_pow]
      rfl
    rw [readPos, atIdx (4*i+1) 0 (by omega) (by decide), atIdx (4*i+2) 1 (by omega) (by decide),
        atIdx (4*i+3) 2 (by omega) (by decide), atIdx (4*i+4) 3 (by omega) (by decide)]
    have a0 : a 0 = c := rfl
    rw [a0, e, e, e, e]
    change u i ^ 2 + v i ^ 2 + s i ^ 2 + t i ^ 2 + 1 = m i
    rw [h, Nat.sub_add_cancel (hm i)]

def posAdd (p q : Input) : Input := (p.1 ++ q.1,p.2 ++ q.2)
def posMul (p q : Input) : Input :=
  (mulP p.1 q.1 ++ mulP p.2 q.2, mulP p.1 q.2 ++ mulP p.2 q.1)
def relSq (j : ℕ) : Input := ([[j,j],[0,0]],[[j,0],[j,0]])
def posSymbol (i : ℕ) : Input :=
  posAdd (posAdd (posAdd (posAdd (relSq (4*i+1)) (relSq (4*i+2)))
    (relSq (4*i+3))) (relSq (4*i+4))) ([[]],[])
def posWord (w : List ℕ) : Input := w.foldr (fun i z => posMul (posSymbol i) z) ([[]],[])
def posSum (p : List (List ℕ)) : Input := p.foldr (fun w z => posAdd (posWord w) z) ([],[])
def posEq (p : Input) : Input := posAdd (posSum p.1) (posSum p.2).swap

def shiftedVal (a : ℕ → ℕ) (i : ℕ) : ℕ := a i + 1

theorem diff_posAdd (p q : Input) (m : ℕ → ℕ) :
    difference (posAdd p q) m = difference p m + difference q m := by
  simp only [difference, posAdd, value_append, Nat.cast_add]
  ring

theorem diff_posMul (p q : Input) (m : ℕ → ℕ) :
    difference (posMul p q) m = difference p m * difference q m := by
  simp only [difference, posMul, value_append, value_mulP, Nat.cast_add, Nat.cast_mul]
  ring

theorem diff_relSq (j : ℕ) (a : ℕ → ℕ) :
    difference (relSq j) (shiftedVal a) = (distSq (a 0) (a j) : ℤ) := by
  rw [distSq, Int.toNat_of_nonneg (sq_nonneg _)]
  simp [difference, relSq, value, shiftedVal]
  ring

theorem diff_posSymbol (i : ℕ) (a : ℕ → ℕ) :
    difference (posSymbol i) (shiftedVal a) = (readPos a i : ℤ) := by
  simp only [posSymbol, diff_posAdd, diff_relSq, readPos, Nat.cast_add, Nat.cast_one]
  simp [difference, value]

theorem diff_posWord (w : List ℕ) (a : ℕ → ℕ) :
    difference (posWord w) (shiftedVal a) = ((w.map (readPos a)).prod : ℕ) := by
  induction w with
  | nil => simp [posWord, difference, value]
  | cons i w ih =>
    change difference (posMul (posSymbol i) (posWord w)) (shiftedVal a) = _
    rw [diff_posMul, diff_posSymbol, ih, List.map_cons, List.prod_cons, Nat.cast_mul]

theorem diff_posSum (p : List (List ℕ)) (a : ℕ → ℕ) :
    difference (posSum p) (shiftedVal a) = (value (readPos a) p : ℕ) := by
  induction p with
  | nil => simp [posSum, difference, value]
  | cons w p ih =>
    change difference (posAdd (posWord w) (posSum p)) (shiftedVal a) = _
    rw [diff_posAdd, diff_posWord, ih]
    simp [value]

theorem posEq_iff (p : Input) (a : ℕ → ℕ) :
    value (shiftedVal a) (posEq p).1 = value (shiftedVal a) (posEq p).2 ↔
    value (readPos a) p.1 = value (readPos a) p.2 := by
  have h := diff_posSum p.1 a
  have h' := diff_posSum p.2 a
  simp only [difference, posEq, posAdd, Prod.swap, value_append] at *
  omega

section
open Primrec

theorem posAdd_pr : Primrec₂ posAdd :=
  to₂ (pair (list_append.comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd)))

theorem posMul_pr : Primrec₂ posMul :=
  to₂ (pair
    (list_append.comp (mulP_flat_primrec.comp (fst.comp fst) (fst.comp snd))
      (mulP_flat_primrec.comp (snd.comp fst) (snd.comp snd)))
    (list_append.comp (mulP_flat_primrec.comp (fst.comp fst) (snd.comp snd))
      (mulP_flat_primrec.comp (snd.comp fst) (fst.comp snd))))

theorem posEq_pr : Primrec posEq := by
  have h0 : Primrec fun j : ℕ => [j,0] := list_cons.comp Primrec.id (const [0])
  have hj : Primrec fun j : ℕ => [j,j] :=
    list_cons.comp Primrec.id (list_cons.comp Primrec.id (const []))
  have hq : Primrec relSq :=
    pair (list_cons.comp hj (const [[0,0]])) (list_cons.comp h0 (list_cons.comp h0 (const [])))
  have ha (u : ℕ) : Primrec fun i : ℕ => relSq (4*i+u) :=
    hq.comp (nat_add.comp (nat_mul.comp (const 4) Primrec.id) (const u))
  have hs : Primrec posSymbol :=
    posAdd_pr.comp (posAdd_pr.comp (posAdd_pr.comp
      (posAdd_pr.comp (ha 1) (ha 2)) (ha 3)) (ha 4)) (const ([[]],[]))
  have hw : Primrec posWord :=
    list_foldr Primrec.id (const ([[]],[]))
      (h := fun _ q => posMul (posSymbol q.1) q.2)
      (posMul_pr.comp (hs.comp (fst.comp snd)) (snd.comp snd)).to₂
  have hp : Primrec posSum :=
    list_foldr Primrec.id (const ([],[]))
      (h := fun _ q => posAdd (posWord q.1) q.2)
      (posAdd_pr.comp (hw.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact posAdd_pr.comp (hp.comp fst) (pair (snd.comp (hp.comp snd)) (fst.comp (hp.comp snd)))

end

/-- The unused symbols only extend the two operations to the ambient signature. -/
def binaryFns (c : ℕ) (aff : Bool) : Fns where
  o := c
  z := c
  a x y := x+y+1
  b x y := if aff then 2*x+y+1 else x*y+x+y
  u _ x := x

theorem binary_mono (c : ℕ) (aff : Bool) : Mono (binaryFns c aff) c where
  o := le_rfl
  z := le_rfl
  a x y hx _ := by change c ≤ x+y+1; omega
  b x y hx _ := by cases aff <;> simp only [binaryFns, Bool.false_eq_true, ↓reduceIte] <;> omega
  u _ _ hx := hx
  a_left x x' y _ _ h := by change x+y+1 < x'+y+1; omega
  a_right x y y' _ _ h := by change x+y+1 < x+y'+1; omega
  b_left x x' y _ _ h := by
    have he := Nat.mul_le_mul_right y h.le
    cases aff <;> simp only [binaryFns, Bool.false_eq_true, ↓reduceIte] <;> omega
  b_right x y y' _ _ h := by
    have he := Nat.mul_le_mul_left x h.le
    cases aff <;> simp only [binaryFns, Bool.false_eq_true, ↓reduceIte] <;> omega
  u_lt _ _ _ _ h := h

def binaryI (c : ℕ) (aff : Bool) : NatAlgebra (sig ℕ) c := (binary_mono c aff).alg

theorem binary_exponential (c : ℕ) (aff : Bool) : (binaryI c aff).Exponential := by
  apply (binary_mono c aff).alg_exponential (.add (.add .fst .snd) (.const 1))
  · cases aff
    · exact .add (.add (.mul .fst .snd) .fst) .snd
    · exact .add (.add (.mul (.const 2) .fst) .snd) (.const 1)
  · exact fun _ => .id

inductive BinaryOnly : Term (sig ℕ) ℕ → Prop
  | var (i : ℕ) : BinaryOnly (.var i)
  | a {s t} : BinaryOnly s → BinaryOnly t → BinaryOnly (aT s t)
  | b {s t} : BinaryOnly s → BinaryOnly t → BinaryOnly (bT s t)

def binWord (w : List ℕ) : Term (sig ℕ) ℕ := w.foldr (fun i t => bT (.var i) t) (.var 0)
def binSum (p : List (List ℕ)) : Term (sig ℕ) ℕ :=
  p.foldr (fun w t => aT (binWord w) t) (.var 0)

theorem binWord_eval (c : ℕ) (a : ℕ → ℕ) (w : List ℕ) :
    (binaryI c false).eval a (binWord w) + 1 = (a 0 + 1) * (w.map (shiftedVal a)).prod := by
  induction w with
  | nil => simp [binWord, NatAlgebra.eval]
  | cons i w ih =>
    have he : (binaryI c false).eval a (binWord (i :: w)) + 1 =
        shiftedVal a i * ((binaryI c false).eval a (binWord w) + 1) := by
      change (binaryI c false).eval a (bT (.var i) (binWord w)) + 1 = _
      rw [NatAlgebra.eval_bT]
      generalize (binaryI c false).eval a (binWord w) = y
      change a i * y + a i + y + 1 = (a i + 1) * (y+1)
      ring
    rw [he, ih, List.map_cons, List.prod_cons]
    ring

theorem binSum_eval (c : ℕ) (a : ℕ → ℕ) (p : List (List ℕ)) :
    (binaryI c false).eval a (binSum p) + 1 =
      (a 0 + 1) * (value (shiftedVal a) p + 1) := by
  induction p with
  | nil => simp [value, binSum, NatAlgebra.eval]
  | cons w p ih =>
    have h : (binaryI c false).eval a (binSum (w :: p)) + 1 =
        ((binaryI c false).eval a (binWord w) + 1) + ((binaryI c false).eval a (binSum p) + 1) := by
      change (binaryI c false).eval a (aT (binWord w) (binSum p)) + 1 = _
      rw [NatAlgebra.eval_aT]
      generalize (binaryI c false).eval a (binWord w) = x
      generalize (binaryI c false).eval a (binSum p) = y
      change x+y+1+1 = x+1+(y+1)
      omega
    rw [h,binWord_eval,ih]
    simp only [value,List.map_cons,List.sum_cons]
    ring

def leftSum (p : Input) : Term (sig ℕ) ℕ :=
  binSum (mulP p.1 p.1 ++ mulP p.2 p.2)
def rightSum (p : Input) : Term (sig ℕ) ℕ :=
  binSum (mulP p.1 p.2 ++ mulP p.1 p.2)

def binaryL (p : Input) := bT (aT (leftSum (posEq p)) (rightSum (posEq p))) (.var 0)
def binaryR (p : Input) := bT (.var 0) (aT (rightSum (posEq p)) (rightSum (posEq p)))
def binaryCode (p : Input) : Rule := (code (binaryL p),code (binaryR p))

theorem binary_point (c : ℕ) (a : ℕ → ℕ) (p : Input) :
    (binaryI c false).eval a (binaryR p) < (binaryI c false).eval a (binaryL p) ↔
    value (readPos a) p.1 ≠ value (readPos a) p.2 := by
  have outer (l r : Term (sig ℕ) ℕ) :
      (binaryI c false).eval a (bT (.var 0) (aT r r)) <
      (binaryI c false).eval a (bT (aT l r) (.var 0)) ↔
      (binaryI c false).eval a r < (binaryI c false).eval a l := by
    rw [NatAlgebra.eval_bT,NatAlgebra.eval_bT,NatAlgebra.eval_aT,NatAlgebra.eval_aT]
    generalize (binaryI c false).eval a l = x
    generalize (binaryI c false).eval a r = y
    change a 0*(y+y+1)+a 0+(y+y+1) < (x+y+1)*a 0+(x+y+1)+a 0 ↔ y < x
    rw [show a 0*(y+y+1)+a 0+(y+y+1) = (a 0+1)*(y+y+1)+a 0 by ring,
        show (x+y+1)*a 0+(x+y+1)+a 0 = (a 0+1)*(x+y+1)+a 0 by ring,
        Nat.add_lt_add_iff_right, Nat.mul_lt_mul_left (Nat.succ_pos _)]
    omega
  rw [binaryL, binaryR, outer]
  refine Iff.trans ?_ (not_congr (posEq_iff p a))
  have shift_lt (x y : ℕ) : x < y ↔ x+1 < y+1 := by omega
  rw [leftSum, rightSum, shift_lt, binSum_eval, binSum_eval,
      Nat.mul_lt_mul_left (Nat.succ_pos _), Nat.add_lt_add_iff_right,
      value_append, value_append, value_mulP, value_mulP, value_mulP, square_lt]

theorem binary_iff (c : ℕ) (p : Input) :
    (binaryI c false).Orients (binaryL p) (binaryR p) ↔ ¬ SolvablePos ℕ p := by
  constructor
  · rintro h ⟨m,hm,he⟩
    obtain ⟨a,ha,ea⟩ := readPos_surj c m hm
    exact ((binary_point c a p).mp (h a ha)) (by rw [ea]; exact he)
  · intro h a _
    exact (binary_point c a p).mpr fun he =>
      h ⟨readPos a,fun _ => Nat.succ_pos _,he⟩

theorem binary_affine (c : ℕ) (p : Input) :
    (binaryI c true).Orients (binaryL p) (binaryR p) := by
  intro a _
  have hx (q : List (List ℕ)) : a 0 ≤ (binaryI c true).eval a (binSum q) := by
    induction q with
    | nil => exact le_rfl
    | cons w q ih =>
      change _ ≤ (binaryI c true).eval a (aT (binWord w) (binSum q))
      rw [NatAlgebra.eval_aT]
      change _ ≤ (binaryI c true).eval a (binWord w) + (binaryI c true).eval a (binSum q) + 1
      omega
  have hl : a 0 ≤ (binaryI c true).eval a (leftSum (posEq p)) := hx _
  rw [binaryL, binaryR, NatAlgebra.eval_bT, NatAlgebra.eval_bT,
      NatAlgebra.eval_aT, NatAlgebra.eval_aT]
  generalize (binaryI c true).eval a (leftSum (posEq p)) = x at *
  generalize (binaryI c true).eval a (rightSum (posEq p)) = y
  change 2*a 0 + (y+y+1) + 1 < 2*(x+y+1) + a 0 + 1
  omega

theorem binary_terminates (p : Input) (Y : Type) :
    WellFounded fun t' t : Term (sig ℕ) Y => RuleStep (binaryL p) (binaryR p) t t' :=
  (binaryI 0 true).terminates (binary_affine 0 p)

theorem binary_legal (p : Input) :
    BinaryOnly (binaryL p) ∧ BinaryOnly (binaryR p) ∧ (∀ x, binaryL p ≠ .var x) ∧
    binaryL p ≠ binaryR p ∧ ∀ x, Occurs x (binaryR p) → Occurs x (binaryL p) := by
  have hw (w : List ℕ) : BinaryOnly (binWord w) := by
    induction w with
    | nil => exact .var 0
    | cons i w ih => exact .b (.var i) ih
  have hs (q : List (List ℕ)) : BinaryOnly (binSum q) := by
    induction q with
    | nil => exact .var 0
    | cons w q ih => exact .a (hw w) ih
  refine ⟨.b (.a (hs _) (hs _)) (.var 0), .b (.var 0) (.a (hs _) (hs _)),
    (fun _ h => by cases h), ?_, ?_⟩
  · intro eq
    have he := binary_affine 0 p (fun _ => 0) (fun _ => le_rfl)
    rw [eq] at he
    exact (lt_irrefl _ he)
  · intro x
    simp only [binaryL, binaryR, occ_binary, occ_add]
    tauto

def binWordCode (w : List ℕ) : List ℕ := w.flatMap (fun i => [3,2*i+5]) ++ [5]

theorem binWord_code (w : List ℕ) : code (binWord w) = binWordCode w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change code (bT (.var i) (binWord w)) = _
    rw [code_bT, ih]
    rfl

theorem binSum_code (p : List (List ℕ)) :
    code (binSum p) = (p.flatMap fun w => 2 :: binWordCode w) ++ [5] := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    change code (aT (binWord w) (binSum p)) = _
    rw [code_aT, ih, binWord_code, List.flatMap_cons]
    simp only [List.cons_append, List.append_assoc]

section
open Primrec

theorem binSum_pr : Primrec (fun p => code (binSum p)) := by
  have h : Primrec₂ fun (_ : List ℕ) (i : ℕ) => [3,2*i+5] :=
    (list_cons.comp (const 3) (list_cons.comp
      (nat_add.comp (nat_mul.comp (const 2) snd) (const 5)) (const []))).to₂
  have hw : Primrec binWordCode := list_append.comp (list_flatMap Primrec.id h) (const [5])
  have hs : Primrec₂ fun (_ : List (List ℕ)) (w : List ℕ) => 2 :: binWordCode w :=
    (list_cons.comp (const 2) (hw.comp snd)).to₂
  exact (list_append.comp (list_flatMap Primrec.id hs) (const [5])).of_eq fun p =>
    (binSum_code p).symm

theorem binary_primrec : Primrec binaryCode := by
  have ha : Primrec fun p => (posEq p).1 := fst.comp posEq_pr
  have hb : Primrec fun p => (posEq p).2 := snd.comp posEq_pr
  have hl : Primrec fun p => code (leftSum (posEq p)) :=
    binSum_pr.comp (list_append.comp (mulP_flat_primrec.comp ha ha) (mulP_flat_primrec.comp hb hb))
  have hr : Primrec fun p => code (rightSum (posEq p)) :=
    binSum_pr.comp (list_append.comp (mulP_flat_primrec.comp ha hb) (mulP_flat_primrec.comp ha hb))
  refine pair (f := fun p => code (binaryL p)) (g := fun p => code (binaryR p)) ?_ ?_
  · exact (list_cons.comp (const 3) (list_append.comp
      (list_cons.comp (const 2) (list_append.comp hl hr)) (const [5]))).of_eq fun p => by
        rw [binaryL, code_bT, code_aT]
        rfl
  · exact (list_cons.comp (const 3) (list_append.comp (const [5])
      (list_cons.comp (const 2) (list_append.comp hr hr)))).of_eq fun p => by
        rw [binaryR, code_bT, code_aT]
        rfl

end

/-- One equation and one rule suffice for every choice of the lower bound.
The affine assignment is a common proof of termination in both cases. -/
theorem binary_between {X : Term (sig ℕ) ℕ → Term (sig ℕ) ℕ → Prop}
    (all_to : ∀ p, (∀ c, (binaryI c false).Orients (binaryL p) (binaryR p)) →
      X (binaryL p) (binaryR p))
    (to_some : ∀ p, X (binaryL p) (binaryR p) →
      ∃ c, (binaryI c false).Orients (binaryL p) (binaryR p)) :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧ ∀ p, ∃ b, b ∈ f (binaryCode p) ∧
      (b = true ↔ X (binaryL p) (binaryR p)) := by
  rintro ⟨f,hf,h⟩
  apply no_partial (H := fun p => ¬ SolvablePos ℕ p)
    (fun hp => positive_undecidable (hp.not.of_eq fun _ => not_not)) binary_primrec.to_comp hf
  intro p
  obtain ⟨b,hb,hb'⟩ := h p
  refine ⟨b,hb,hb'.trans ⟨?_,fun hn => all_to p fun c => (binary_iff c p).mpr hn⟩⟩
  intro hx
  obtain ⟨c,hc⟩ := to_some p hx
  exact (binary_iff c p).mp hc

/-- Even the two binary operations alone have no decision procedure at any fixed cutoff. -/
theorem binary_test (c : ℕ) :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧
      ∀ l r : Term (sig ℕ) ℕ, BinaryOnly l → BinaryOnly r → (∀ x, l ≠ .var x) → l ≠ r →
      (∀ x, Occurs x r → Occurs x l) → (∀ d, (binaryI d true).Orients l r) →
      ∃ b, b ∈ f (code l,code r) ∧ (b = true ↔ (binaryI c false).Orients l r) := by
  rintro ⟨f,hf,h⟩
  apply binary_between (X := (binaryI c false).Orients (X := ℕ))
    (fun _ h => h c) (fun _ he => ⟨c,he⟩)
  refine ⟨f,hf,fun p => ?_⟩
  obtain ⟨hl,hr,hn,hne,hv⟩ := binary_legal p
  exact h _ _ hl hr hn hne hv (fun d => binary_affine d p)

end ObservationBoundary.Meta.MatrixTermination.Problem28
