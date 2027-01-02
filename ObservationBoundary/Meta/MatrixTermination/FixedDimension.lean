/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.NNRat.Order
import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# One rewrite rule and matrix interpretations of a fixed dimension

A matrix interpretation of dimension `D` over an ordered semiring `R` gives each symbol of arity `n` a
function `x ↦ M₁ x₁ + ⋯ + Mₙ xₙ + c` on the vectors of length `D`. For two polynomials `P` and `Q` with
natural coefficients the file defines one rewrite rule. A matrix interpretation of dimension `D` orients
the rule if and only if `P = Q` has a solution in `R`, and a monotone one orients it if and only if
`P = Q` has a solution with every unknown at least one. The coefficients are an Archimedean ordered
semiring inside a field, so the statement covers `ℕ`, `ℚ≥0` and `ℝ≥0`. Over `ℕ`, Matiyasevich's theorem
then excludes an algorithm for the orientation of one rule, for every fixed dimension.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Terms, matrix interpretations and orientation -/

/-- A signature: symbols with arities. -/
structure Signature where
  Sym : Type
  arity : Sym → ℕ

/-- First-order terms over a signature with variables from `X`. -/
inductive Term (S : Signature) (X : Type) : Type
  | var : X → Term S X
  | app : (s : S.Sym) → (Fin (S.arity s) → Term S X) → Term S X

/-- A matrix interpretation of dimension `D` with coefficients in `R`: one matrix for each argument and
one vector for each symbol. -/
structure Interpretation (R : Type*) (S : Signature) (D : ℕ) where
  mat : (s : S.Sym) → Fin (S.arity s) → Matrix (Fin D) (Fin D) R
  const : (s : S.Sym) → Fin D → R

section General

variable {R : Type*} [CommSemiring R] {S : Signature} {X : Type} {D : ℕ}

/-- The function of a symbol. -/
def Interpretation.apply (I : Interpretation R S D) (s : S.Sym)
    (xs : Fin (S.arity s) → Fin D → R) : Fin D → R :=
  (∑ p, I.mat s p *ᵥ xs p) + I.const s

/-- The value of a term. -/
def Interpretation.eval (I : Interpretation R S D) (α : X → Fin D → R) : Term S X → Fin D → R
  | .var x => α x
  | .app s ts => I.apply s fun p => I.eval α (ts p)

/-- The strict order on vectors for a set `J` of coordinates and a step `δ`: no entry is smaller, and one
entry of `J` is larger by at least `δ`. For `J = {0}`, `δ = 1` and natural numbers this is the order of
Endrullis, Waldmann and Zantema. -/
def Above [LE R] (J : Set (Fin D)) (δ : R) (x y : Fin D → R) : Prop :=
  (∀ i, y i ≤ x i) ∧ ∃ i ∈ J, y i + δ ≤ x i

/-- For each strict coordinate `i`, every matrix has an entry of at least one in column `i` and in a row
of `J`. For `J = {0}` this is the condition on the corner entry. -/
def Interpretation.IsMonotone [LE R] (J : Set (Fin D)) (I : Interpretation R S D) : Prop :=
  ∀ s p, ∀ i ∈ J, ∃ j ∈ J, 1 ≤ I.mat s p j i

/-- The value of the left side is above the value of the right side for every assignment. -/
def Interpretation.Orients [LE R] (J : Set (Fin D)) (δ : R) (I : Interpretation R S D)
    (l r : Term S X) : Prop :=
  ∀ α, Above J δ (I.eval α l) (I.eval α r)

/-- The matrix of the variable `x` in a term. -/
def Interpretation.coeff [DecidableEq X] (I : Interpretation R S D) (x : X) :
    Term S X → Matrix (Fin D) (Fin D) R
  | .var y => if y = x then 1 else 0
  | .app s ts => ∑ p, I.mat s p * I.coeff x (ts p)

theorem sum_mulVec_right {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin D) (Fin D) R)
    (x : Fin D → R) : (∑ i ∈ s, f i) *ᵥ x = ∑ i ∈ s, f i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- The value of a term at an assignment with one nonzero vector. -/
theorem Interpretation.eval_single [DecidableEq X] (I : Interpretation R S D) (x : X)
    (v : Fin D → R) (t : Term S X) :
    I.eval (Pi.single x v) t = I.coeff x t *ᵥ v + I.eval 0 t := by
  induction t with
  | var y =>
    show (Pi.single x v : X → Fin D → R) y =
      (if y = x then (1 : Matrix (Fin D) (Fin D) R) else 0) *ᵥ v + 0
    by_cases h : y = x
    · subst h
      rw [Pi.single_eq_same, if_pos rfl, Matrix.one_mulVec, add_zero]
    · rw [Pi.single_eq_of_ne h, if_neg h, Matrix.zero_mulVec, add_zero]
  | app s ts ih =>
    show (∑ p, I.mat s p *ᵥ I.eval (Pi.single x v) (ts p)) + I.const s =
      (∑ p, I.mat s p * I.coeff x (ts p)) *ᵥ v + ((∑ p, I.mat s p *ᵥ I.eval 0 (ts p)) + I.const s)
    rw [sum_mulVec_right, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih p, Matrix.mulVec_add, Matrix.mulVec_mulVec]

theorem mulVec_single_apply (M : Matrix (Fin D) (Fin D) R) (j : Fin D) (c : R) (i : Fin D) :
    (M *ᵥ Pi.single j c) i = M i j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

section Order

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

theorem mulVec_mono (M : Matrix (Fin D) (Fin D) R) {x y : Fin D → R} (h : ∀ i, y i ≤ x i)
    (i : Fin D) : (M *ᵥ y) i ≤ (M *ᵥ x) i := by
  show ∑ j, M i j * y j ≤ ∑ j, M i j * x j
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (zero_le _)

/-- The condition on the entries says that every function of the interpretation is strictly
monotone in every argument. -/
theorem Interpretation.isMonotone_iff (I : Interpretation R S D) {J : Set (Fin D)} {δ : R}
    (hδ : 0 < δ) :
    I.IsMonotone J ↔ ∀ s p xs x y, Above J δ x y →
      Above J δ (I.apply s (Function.update xs p x)) (I.apply s (Function.update xs p y)) := by
  have split : ∀ s p xs x, I.apply s (Function.update xs p x) =
      I.mat s p *ᵥ x + ((∑ q ∈ Finset.univ.erase p, I.mat s q *ᵥ xs q) + I.const s) := by
    intro s p xs x
    unfold Interpretation.apply
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun q hq => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  constructor
  · intro h s p xs x y hxy
    rw [split, split]
    refine ⟨fun q => add_le_add_right (mulVec_mono _ hxy.1 q) _, ?_⟩
    obtain ⟨i, hi, hd⟩ := hxy.2
    obtain ⟨j, hj, hm⟩ := h s p i hi
    refine ⟨j, hj, ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_right_comm]
    refine add_le_add_right ?_ _
    show (∑ q, I.mat s p j q * y q) + δ ≤ ∑ q, I.mat s p j q * x q
    rw [← Finset.add_sum_erase Finset.univ (fun q => I.mat s p j q * y q) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun q => I.mat s p j q * x q) (Finset.mem_univ i),
      add_right_comm]
    refine add_le_add ?_
      (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hxy.1 q) (zero_le _))
    have h1 : δ ≤ I.mat s p j i * δ := by
      have h2 := mul_le_mul_of_nonneg_right hm hδ.le
      rwa [one_mul] at h2
    calc I.mat s p j i * y i + δ ≤ I.mat s p j i * y i + I.mat s p j i * δ := add_le_add_left h1 _
      _ = I.mat s p j i * (y i + δ) := (mul_add _ _ _).symm
      _ ≤ I.mat s p j i * x i := mul_le_mul_of_nonneg_left hd (zero_le _)
  · intro h s p i hi
    obtain ⟨j, hj, h1⟩ := (h s p 0 (Pi.single i δ) 0
      ⟨fun q => zero_le _, i, hi, by rw [Pi.zero_apply, zero_add, Pi.single_eq_same]⟩).2
    refine ⟨j, hj, ?_⟩
    rw [split, split, Pi.add_apply, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, zero_add,
      add_comm _ δ] at h1
    have h2 := le_of_add_le_add_right h1
    rw [mulVec_single_apply] at h2
    refine le_of_mul_le_mul_right ?_ hδ
    rwa [one_mul]

/-- If `L v + c` is at least `M v + c'` in every entry for every vector `v`, then `M` is at most `L` in
every entry. -/
theorem entry_le [Archimedean R] {L M : Matrix (Fin D) (Fin D) R} {c c' : Fin D → R}
    (h : ∀ v i, (M *ᵥ v + c') i ≤ (L *ᵥ v + c) i) (i j : Fin D) : M i j ≤ L i j := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨e, he⟩ := exists_add_of_le hlt.le
  have hpos : 0 < e := by
    rcases eq_or_lt_of_le (zero_le e) with h0 | h0
    · rw [he, ← h0, add_zero] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact h0
  obtain ⟨n, hn⟩ := Archimedean.arch (c i + 1) hpos
  have h1 := h (Pi.single j (n : R)) i
  rw [Pi.add_apply, Pi.add_apply, mulVec_single_apply, mulVec_single_apply, he, add_mul,
    add_assoc] at h1
  have h2 := le_of_add_le_add_left h1
  have h3 : c i + 1 ≤ e * n := by rwa [nsmul_eq_mul, mul_comm] at hn
  have h4 : c i + 1 ≤ c i := h3.trans ((le_add_of_nonneg_right (zero_le _)).trans h2)
  exact absurd h4 (not_le_of_gt (lt_add_of_pos_right _ zero_lt_one))

/-- An oriented rule compares the matrices of each variable. -/
theorem Interpretation.Orients.coeff_le [Archimedean R] [DecidableEq X] {I : Interpretation R S D}
    {J : Set (Fin D)} {δ : R} {l r : Term S X} (h : I.Orients J δ l r) (x : X) (i j : Fin D) :
    I.coeff x r i j ≤ I.coeff x l i j := by
  refine entry_le (c := I.eval 0 l) (c' := I.eval 0 r) (fun v i => ?_) i j
  have h1 := (h (Pi.single x v)).1 i
  rwa [I.eval_single, I.eval_single] at h1

end Order

end General

/-! ## The rule of a list of equations -/

/-- The symbols: constants `o` and `z`, binary symbols `a` and `b`, and a unary symbol for each name in
`U`. The one rule below uses `a`; the rule of `PolynomiallyOriented.lean` also uses `b`. -/
inductive Op (U : Type) : Type
  | o | z | a | b
  | u (s : U)

/-- The signature with the unary symbols `U`. -/
def sig (U : Type) : Signature where
  Sym := Op U
  arity
    | .o => 0
    | .z => 0
    | .a => 2
    | .b => 2
    | .u _ => 1

section Rule

variable {U : Type}

/-- The constant `o`. -/
def oT : Term (sig U) ℕ := .app (S := sig U) Op.o fun i => (show Fin 0 from i).elim0
/-- The constant `z`. -/
def zT : Term (sig U) ℕ := .app (S := sig U) Op.z fun i => (show Fin 0 from i).elim0
/-- The binary symbol `a`. -/
def aT (s t : Term (sig U) ℕ) : Term (sig U) ℕ :=
  .app (S := sig U) Op.a (show Fin 2 → Term (sig U) ℕ from ![s, t])
/-- The binary symbol `b`. -/
def bT (s t : Term (sig U) ℕ) : Term (sig U) ℕ :=
  .app (S := sig U) Op.b (show Fin 2 → Term (sig U) ℕ from ![s, t])
/-- The unary symbol `s`. -/
def uT (s : U) (t : Term (sig U) ℕ) : Term (sig U) ℕ := .app (S := sig U) (Op.u s) fun _ => t

/-- A word of unary symbols in front of a variable. -/
def wordT : List U → ℕ → Term (sig U) ℕ
  | [], x => .var x
  | s :: w, x => uT s (wordT w x)

/-- The list `a(t₁, a(t₂, … a(tₙ, z)))`. -/
def listT : List (Term (sig U) ℕ) → Term (sig U) ℕ
  | [] => zT
  | t :: ts => aT t (listT ts)

/-- An equation between two sums of words. -/
abbrev Equation (U : Type) := List (List U) × List (List U)

/-- The entries of the left side: each equation contributes its left sum in one new variable and its
right sum in another new variable. The new variables start at `c`. -/
def itemsL (c : ℕ) : List (Equation U) → List (Term (sig U) ℕ)
  | [] => []
  | e :: es => (e.1.map fun w => wordT w (2 * es.length + c)) ++
      (e.2.map fun w => wordT w (2 * es.length + c + 1)) ++ itemsL c es

/-- The entries of the right side: the two sums of each equation change places. -/
def itemsR (c : ℕ) : List (Equation U) → List (Term (sig U) ℕ)
  | [] => []
  | e :: es => (e.2.map fun w => wordT w (2 * es.length + c)) ++
      (e.1.map fun w => wordT w (2 * es.length + c + 1)) ++ itemsR c es

/-- The left side of the rule. -/
def ruleL (es : List (Equation U)) : Term (sig U) ℕ :=
  listT (.var 0 :: .var 1 :: oT :: itemsL 2 es)

/-- The right side of the rule. -/
def ruleR (es : List (Equation U)) : Term (sig U) ℕ :=
  listT (.var 1 :: .var 0 :: zT :: itemsR 2 es)

variable {R : Type*} [CommSemiring R] {D : ℕ}

/-- The matrix of a word. -/
def matW (μ : U → Matrix (Fin D) (Fin D) R) (w : List U) : Matrix (Fin D) (Fin D) R := (w.map μ).prod

/-- The matrix of a sum of words. -/
def sumW (μ : U → Matrix (Fin D) (Fin D) R) (ws : List (List U)) : Matrix (Fin D) (Fin D) R :=
  (ws.map (matW μ)).sum

variable (I : Interpretation R (sig U) D)

/-- The two matrices of `a`. -/
def matA (p : Fin 2) : Matrix (Fin D) (Fin D) R := I.mat Op.a p
/-- The two matrices of `b`. -/
def matB (p : Fin 2) : Matrix (Fin D) (Fin D) R := I.mat Op.b p
/-- The matrix of a unary symbol. -/
def matU (s : U) : Matrix (Fin D) (Fin D) R := I.mat (Op.u s) (0 : Fin 1)

theorem coeff_zT (x : ℕ) : I.coeff x zT = 0 := by
  show (∑ p : Fin 0, _) = _
  exact Finset.sum_empty

theorem coeff_oT (x : ℕ) : I.coeff x oT = 0 := by
  show (∑ p : Fin 0, _) = _
  exact Finset.sum_empty

theorem coeff_aT (x : ℕ) (s t : Term (sig U) ℕ) :
    I.coeff x (aT s t) = matA I 0 * I.coeff x s + matA I 1 * I.coeff x t := by
  show (∑ p : Fin 2, matA I p * I.coeff x ((![s, t] : Fin 2 → Term (sig U) ℕ) p)) = _
  rw [Fin.sum_univ_two]
  rfl

theorem coeff_bT (x : ℕ) (s t : Term (sig U) ℕ) :
    I.coeff x (bT s t) = matB I 0 * I.coeff x s + matB I 1 * I.coeff x t := by
  show (∑ p : Fin 2, matB I p * I.coeff x ((![s, t] : Fin 2 → Term (sig U) ℕ) p)) = _
  rw [Fin.sum_univ_two]
  rfl

theorem coeff_uT (x : ℕ) (s : U) (t : Term (sig U) ℕ) :
    I.coeff x (uT s t) = matU I s * I.coeff x t := by
  show (∑ p : Fin 1, I.mat (Op.u s) p * I.coeff x t) = _
  rw [Fin.sum_univ_one]
  rfl

theorem coeff_wordT (x : ℕ) (w : List U) (y : ℕ) :
    I.coeff x (wordT w y) = if y = x then matW (matU I) w else 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show I.coeff x (uT s (wordT w y)) = _
    rw [coeff_uT, ih]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, mul_zero]

theorem coeff_words (x : ℕ) (ws : List (List U)) (y : ℕ) :
    ((ws.map fun w => wordT w y).map (I.coeff x)).sum = if y = x then sumW (matU I) ws else 0 := by
  induction ws with
  | nil => simp [sumW]
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, coeff_wordT]
    by_cases h : y = x
    · rw [if_pos h, if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem coeff_itemsL_new {c x : ℕ} (es : List (Equation U)) (hx : 2 * es.length + c ≤ x) :
    ((itemsL c es).map (I.coeff x)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons] at hx
    rw [itemsL, List.map_append, List.map_append, List.sum_append, List.sum_append, coeff_words,
      coeff_words, if_neg (by omega), if_neg (by omega), ih (by omega), add_zero, add_zero]

theorem coeff_itemsR_new {c x : ℕ} (es : List (Equation U)) (hx : 2 * es.length + c ≤ x) :
    ((itemsR c es).map (I.coeff x)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons] at hx
    rw [itemsR, List.map_append, List.map_append, List.sum_append, List.sum_append, coeff_words,
      coeff_words, if_neg (by omega), if_neg (by omega), ih (by omega), add_zero, add_zero]

/-- Each equation has a variable with its left sum on the left side and its right sum on the right side,
and a second variable with the two sums in the other order. -/
theorem coeff_items (c : ℕ) {es : List (Equation U)} {e : Equation U} (he : e ∈ es) :
    (∃ x, c ≤ x ∧ x < 2 * es.length + c ∧ ((itemsL c es).map (I.coeff x)).sum = sumW (matU I) e.1 ∧
      ((itemsR c es).map (I.coeff x)).sum = sumW (matU I) e.2) ∧
    ∃ x, c ≤ x ∧ x < 2 * es.length + c ∧ ((itemsL c es).map (I.coeff x)).sum = sumW (matU I) e.2 ∧
      ((itemsR c es).map (I.coeff x)).sum = sumW (matU I) e.1 := by
  induction es with
  | nil => exact absurd he List.not_mem_nil
  | cons e' es ih =>
    have expandL : ∀ x, ((itemsL c (e' :: es)).map (I.coeff x)).sum =
        (if 2 * es.length + c = x then sumW (matU I) e'.1 else 0) +
          (if 2 * es.length + c + 1 = x then sumW (matU I) e'.2 else 0) +
            ((itemsL c es).map (I.coeff x)).sum := by
      intro x
      rw [itemsL, List.map_append, List.map_append, List.sum_append, List.sum_append, coeff_words,
        coeff_words]
    have expandR : ∀ x, ((itemsR c (e' :: es)).map (I.coeff x)).sum =
        (if 2 * es.length + c = x then sumW (matU I) e'.2 else 0) +
          (if 2 * es.length + c + 1 = x then sumW (matU I) e'.1 else 0) +
            ((itemsR c es).map (I.coeff x)).sum := by
      intro x
      rw [itemsR, List.map_append, List.map_append, List.sum_append, List.sum_append, coeff_words,
        coeff_words]
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨⟨2 * es.length + c, by omega, by rw [List.length_cons]; omega, ?_, ?_⟩,
        2 * es.length + c + 1, by omega, by rw [List.length_cons]; omega, ?_, ?_⟩
      · rw [expandL, if_pos rfl, if_neg (by omega), coeff_itemsL_new I es (by omega), add_zero,
          add_zero]
      · rw [expandR, if_pos rfl, if_neg (by omega), coeff_itemsR_new I es (by omega), add_zero,
          add_zero]
      · rw [expandL, if_neg (by omega), if_pos rfl, coeff_itemsL_new I es (by omega), add_zero,
          zero_add]
      · rw [expandR, if_neg (by omega), if_pos rfl, coeff_itemsR_new I es (by omega), add_zero,
          zero_add]
    · obtain ⟨⟨x, h2, h3, hL, hR⟩, y, h4, h5, hL', hR'⟩ := ih he
      refine ⟨⟨x, h2, by rw [List.length_cons]; omega, ?_, ?_⟩,
        y, h4, by rw [List.length_cons]; omega, ?_, ?_⟩
      · rw [expandL, if_neg (by omega), if_neg (by omega), hL, zero_add, zero_add]
      · rw [expandR, if_neg (by omega), if_neg (by omega), hR, zero_add, zero_add]
      · rw [expandL, if_neg (by omega), if_neg (by omega), hL', zero_add, zero_add]
      · rw [expandR, if_neg (by omega), if_neg (by omega), hR', zero_add, zero_add]

theorem coeff_listT_old {x : ℕ} {ts : List (Term (sig U) ℕ)} (h : ∀ t ∈ ts, I.coeff x t = 0) :
    I.coeff x (listT ts) = 0 := by
  induction ts with
  | nil => exact coeff_zT I x
  | cons t ts ih =>
    show I.coeff x (aT t (listT ts)) = 0
    rw [coeff_aT, h t List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht), mul_zero,
      mul_zero, add_zero]

theorem coeff_itemsL_old {c x : ℕ} (hx : x < c) (es : List (Equation U)) :
    ∀ t ∈ itemsL c es, I.coeff x t = 0 := by
  induction es with
  | nil => exact fun t ht => absurd ht List.not_mem_nil
  | cons e es ih =>
    intro t ht
    rw [itemsL, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩) | ht
    · rw [coeff_wordT, if_neg (by omega)]
    · rw [coeff_wordT, if_neg (by omega)]
    · exact ih t ht

theorem coeff_itemsR_old {c x : ℕ} (hx : x < c) (es : List (Equation U)) :
    ∀ t ∈ itemsR c es, I.coeff x t = 0 := by
  induction es with
  | nil => exact fun t ht => absurd ht List.not_mem_nil
  | cons e es ih =>
    intro t ht
    rw [itemsR, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩) | ht
    · rw [coeff_wordT, if_neg (by omega)]
    · rw [coeff_wordT, if_neg (by omega)]
    · exact ih t ht

theorem length_items (c : ℕ) (es : List (Equation U)) :
    (itemsL c es).length = (itemsR c es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [itemsL, itemsR, List.length_append, List.length_map, ih]
    omega

theorem coeff_var (x y : ℕ) :
    I.coeff x (.var y : Term (sig U) ℕ) = if y = x then 1 else 0 := rfl

/-- After `A₁ A₀ = A₀` each entry of a list has the same matrix `A₀` in front. -/
theorem coeff_listT (h : matA I 1 * matA I 0 = matA I 0) (x : ℕ) (ts : List (Term (sig U) ℕ)) :
    I.coeff x (listT ts) = matA I 0 * (ts.map (I.coeff x)).sum := by
  induction ts with
  | nil =>
    show I.coeff x zT = matA I 0 * 0
    rw [coeff_zT, mul_zero]
  | cons t ts ih =>
    show I.coeff x (aT t (listT ts)) = _
    rw [coeff_aT, ih, ← mul_assoc, h, List.map_cons, List.sum_cons, mul_add]

/-- The part of the constant vector of a list that comes from `a` and `z`. -/
def restA : ℕ → Fin D → R
  | 0 => I.const Op.z
  | k + 1 => matA I 1 *ᵥ restA k + I.const Op.a

theorem eval_aT (α : ℕ → Fin D → R) (s t : Term (sig U) ℕ) :
    I.eval α (aT s t) = matA I 0 *ᵥ I.eval α s + matA I 1 *ᵥ I.eval α t + I.const Op.a := by
  show (∑ p : Fin 2, matA I p *ᵥ I.eval α ((![s, t] : Fin 2 → Term (sig U) ℕ) p)) + _ = _
  rw [Fin.sum_univ_two]
  rfl

theorem eval_zT (α : ℕ → Fin D → R) : I.eval α zT = I.const Op.z := by
  show (∑ p : Fin 0, _) + I.const Op.z = _
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

theorem eval_oT (α : ℕ → Fin D → R) : I.eval α oT = I.const Op.o := by
  show (∑ p : Fin 0, _) + I.const Op.o = _
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

theorem eval_listT (h : matA I 1 * matA I 0 = matA I 0) (α : ℕ → Fin D → R)
    (ts : List (Term (sig U) ℕ)) :
    I.eval α (listT ts) = matA I 0 *ᵥ (ts.map (I.eval α)).sum + restA I ts.length := by
  induction ts with
  | nil =>
    show I.eval α zT = matA I 0 *ᵥ 0 + I.const Op.z
    rw [eval_zT, Matrix.mulVec_zero, zero_add]
  | cons t ts ih =>
    show I.eval α (aT t (listT ts)) = _ + (matA I 1 *ᵥ restA I ts.length + I.const Op.a)
    rw [eval_aT, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, h, List.map_cons, List.sum_cons,
      Matrix.mulVec_add]
    simp only [add_assoc]

section Order

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
variable {J : Set (Fin D)} {δ : R}

/-- The first two entries of the two lists are two variables in the two orders, so
`A₁ A₀ = A₀`. -/
theorem swap_eq {es : List (Equation U)} (h : I.Orients J δ (ruleL es) (ruleR es)) :
    matA I 1 * matA I 0 = matA I 0 := by
  have zL : ∀ x < 2, I.coeff x (listT (itemsL 2 es)) = 0 := fun x hx =>
    coeff_listT_old I (coeff_itemsL_old I hx es)
  have zR : ∀ x < 2, I.coeff x (listT (itemsR 2 es)) = 0 := fun x hx =>
    coeff_listT_old I (coeff_itemsR_old I hx es)
  have eL : ∀ x < 2, I.coeff x (ruleL es) = matA I 0 * (if 0 = x then 1 else 0) +
      matA I 1 * (matA I 0 * (if 1 = x then 1 else 0)) := by
    intro x hx
    show I.coeff x (aT (.var 0) (aT (.var 1) (aT oT (listT (itemsL 2 es))))) = _
    rw [coeff_aT, coeff_aT, coeff_aT, coeff_oT, zL x hx, coeff_var, coeff_var]
    simp only [mul_zero, add_zero]
  have eR : ∀ x < 2, I.coeff x (ruleR es) = matA I 0 * (if 1 = x then 1 else 0) +
      matA I 1 * (matA I 0 * (if 0 = x then 1 else 0)) := by
    intro x hx
    show I.coeff x (aT (.var 1) (aT (.var 0) (aT zT (listT (itemsR 2 es))))) = _
    rw [coeff_aT, coeff_aT, coeff_aT, coeff_zT, zR x hx, coeff_var, coeff_var]
    simp only [mul_zero, add_zero]
  ext i j
  refine le_antisymm ?_ ?_
  · have h1 := h.coeff_le 0 i j
    rw [eL 0 (by omega), eR 0 (by omega)] at h1
    simpa using h1
  · have h1 := h.coeff_le 1 i j
    rw [eL 1 (by omega), eR 1 (by omega)] at h1
    simpa using h1

/-- First part. Each equation holds behind the matrix `A₀`. -/
theorem equations_of_orients {es : List (Equation U)} (h : I.Orients J δ (ruleL es) (ruleR es))
    {e : Equation U} (he : e ∈ es) :
    matA I 0 * sumW (matU I) e.1 = matA I 0 * sumW (matU I) e.2 := by
  have hA := swap_eq I h
  have eL : ∀ x, 2 ≤ x → I.coeff x (ruleL es) = matA I 0 * ((itemsL 2 es).map (I.coeff x)).sum := by
    intro x hx
    rw [ruleL, coeff_listT I hA, List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, coeff_var, coeff_var, coeff_oT, if_neg (by omega),
      if_neg (by omega), zero_add, zero_add, zero_add]
  have eR : ∀ x, 2 ≤ x → I.coeff x (ruleR es) = matA I 0 * ((itemsR 2 es).map (I.coeff x)).sum := by
    intro x hx
    rw [ruleR, coeff_listT I hA, List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, coeff_var, coeff_var, coeff_zT, if_neg (by omega),
      if_neg (by omega), zero_add, zero_add, zero_add]
  obtain ⟨⟨x, hx, _, hL, hR⟩, y, hy, _, hL', hR'⟩ := coeff_items I 2 he
  ext i j
  refine le_antisymm ?_ ?_
  · have h1 := h.coeff_le y i j
    rwa [eL y hy, eR y hy, hL', hR'] at h1
  · have h1 := h.coeff_le x i j
    rwa [eL x hx, eR x hx, hL, hR] at h1

/-- Second part. The matrix `A₀` has a nonzero entry. -/
theorem exists_entry (hδ : 0 < δ) {es : List (Equation U)}
    (h : I.Orients J δ (ruleL es) (ruleR es)) : ∃ i j, matA I 0 i j ≠ 0 := by
  have hA := swap_eq I h
  obtain ⟨i, _, hi⟩ := (h 0).2
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ v : Fin D → R, (matA I 0 *ᵥ v) i = 0 := fun v => by
    show ∑ j, matA I 0 i j * v j = 0
    exact Finset.sum_eq_zero fun j _ => by rw [hcon i j, zero_mul]
  rw [ruleL, ruleR, eval_listT I hA, eval_listT I hA, Pi.add_apply, Pi.add_apply, h0, h0, zero_add,
    zero_add] at hi
  simp only [List.length_cons, length_items 2 es] at hi
  exact absurd hi (not_le_of_gt (lt_add_of_pos_right _ hδ))

end Order

/-! ## Matrices that solve the equations -/

/-- The matrices of an interpretation with given matrices for the unary symbols. -/
def solMat (μ : U → Matrix (Fin D) (Fin D) R) : (s : Op U) → Fin ((sig U).arity s) →
    Matrix (Fin D) (Fin D) R
  | .o, p => (show Fin 0 from p).elim0
  | .z, p => (show Fin 0 from p).elim0
  | .a, _ => 1
  | .b, _ => 1
  | .u s, _ => μ s

/-- The constant vectors: `δ` in the coordinate `j` for `o`, and zero for the other symbols. -/
def solConst (δ : R) (j : Fin D) : Op U → Fin D → R
  | .o => Pi.single j δ
  | _ => 0

/-- The interpretation with given matrices for the unary symbols. -/
def solI (μ : U → Matrix (Fin D) (Fin D) R) (δ : R) (j : Fin D) : Interpretation R (sig U) D where
  mat := solMat μ
  const := solConst δ j

variable (μ : U → Matrix (Fin D) (Fin D) R) (δ : R) (j : Fin D)

theorem solI_eval_aT (α : ℕ → Fin D → R) (s t : Term (sig U) ℕ) :
    (solI μ δ j).eval α (aT s t) = (solI μ δ j).eval α s + (solI μ δ j).eval α t := by
  rw [eval_aT]
  show (1 : Matrix (Fin D) (Fin D) R) *ᵥ _ + (1 : Matrix (Fin D) (Fin D) R) *ᵥ _ + 0 = _
  rw [Matrix.one_mulVec, Matrix.one_mulVec, add_zero]

theorem solI_eval_bT (α : ℕ → Fin D → R) (s t : Term (sig U) ℕ) :
    (solI μ δ j).eval α (bT s t) = (solI μ δ j).eval α s + (solI μ δ j).eval α t := by
  show (∑ p : Fin 2, (1 : Matrix (Fin D) (Fin D) R) *ᵥ
    (solI μ δ j).eval α ((![s, t] : Fin 2 → Term (sig U) ℕ) p)) + 0 = _
  rw [Fin.sum_univ_two, Matrix.one_mulVec, Matrix.one_mulVec, add_zero]
  rfl

theorem solI_eval_listT (α : ℕ → Fin D → R) (ts : List (Term (sig U) ℕ)) :
    (solI μ δ j).eval α (listT ts) = (ts.map ((solI μ δ j).eval α)).sum := by
  induction ts with
  | nil => exact eval_zT _ α
  | cons t ts ih =>
    show (solI μ δ j).eval α (aT t (listT ts)) = _
    rw [solI_eval_aT, ih, List.map_cons, List.sum_cons]

theorem solI_eval_wordT (α : ℕ → Fin D → R) (w : List U) (x : ℕ) :
    (solI μ δ j).eval α (wordT w x) = matW μ w *ᵥ α x := by
  induction w with
  | nil => exact (Matrix.one_mulVec _).symm
  | cons s w ih =>
    show (∑ p : Fin 1, solMat μ (Op.u s) p *ᵥ (solI μ δ j).eval α (wordT w x)) + 0 = _
    rw [Fin.sum_univ_one, ih, add_zero]
    show μ s *ᵥ (matW μ w *ᵥ α x) = _
    rw [Matrix.mulVec_mulVec]
    rfl

theorem solI_eval_words (α : ℕ → Fin D → R) (ws : List (List U)) (x : ℕ) :
    ((ws.map fun w => wordT w x).map ((solI μ δ j).eval α)).sum = sumW μ ws *ᵥ α x := by
  induction ws with
  | nil => exact (Matrix.zero_mulVec _).symm
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, solI_eval_wordT, ← Matrix.add_mulVec]
    rfl

theorem solI_eval_items (c : ℕ) (α : ℕ → Fin D → R) {es : List (Equation U)}
    (h : ∀ e ∈ es, sumW μ e.1 = sumW μ e.2) :
    ((itemsL c es).map ((solI μ δ j).eval α)).sum =
      ((itemsR c es).map ((solI μ δ j).eval α)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [itemsL, itemsR, List.map_append, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append, List.sum_append, solI_eval_words,
      solI_eval_words, solI_eval_words, solI_eval_words, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- Matrices that solve the equations orient the rule. -/
theorem orients_of_equations [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {J : Set (Fin D)} (hj : j ∈ J) {es : List (Equation U)}
    (h : ∀ e ∈ es, sumW μ e.1 = sumW μ e.2) :
    (solI μ δ j).Orients J δ (ruleL es) (ruleR es) := by
  intro α
  have hv : ∀ x : ℕ, (solI μ δ j).eval α (.var x : Term (sig U) ℕ) = α x := fun _ => rfl
  have ho : (solI μ δ j).eval α (oT : Term (sig U) ℕ) = Pi.single j δ := eval_oT _ α
  have hz : (solI μ δ j).eval α (zT : Term (sig U) ℕ) = 0 := eval_zT _ α
  have e1 : (solI μ δ j).eval α (ruleL es) = (solI μ δ j).eval α (ruleR es) + Pi.single j δ := by
    rw [ruleL, ruleR, solI_eval_listT, solI_eval_listT]
    simp only [List.map_cons, List.sum_cons, hv, ho, hz, solI_eval_items μ δ j 2 α h]
    abel
  rw [e1]
  refine ⟨fun i => ?_, j, hj, ?_⟩
  · rw [Pi.add_apply]
    exact le_add_of_nonneg_right (zero_le _)
  · rw [Pi.add_apply, Pi.single_eq_same]

theorem solI_monotone [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {J : Set (Fin D)} (h : ∀ s, ∀ i ∈ J, ∃ q ∈ J, 1 ≤ μ s q i) : (solI μ δ j).IsMonotone J := by
  intro s p i hi
  cases s with
  | o => exact (show Fin 0 from p).elim0
  | z => exact (show Fin 0 from p).elim0
  | a => exact ⟨i, hi, le_of_eq (Matrix.one_apply_eq i).symm⟩
  | b => exact ⟨i, hi, le_of_eq (Matrix.one_apply_eq i).symm⟩
  | u s => exact h s i hi

end Rule

/-! ## Matrix units over a field -/

section Units

variable {K : Type*} [Field K] {D : ℕ}

/-- Let `F` have a nonzero entry in row `r`, and let the matrices `E i j` satisfy the relations of
matrix units behind `F`. Then the rows `r` of the matrices `F * E p j` for one `p` form an invertible
matrix `B`, and `B` takes each `E k l` to the standard matrix unit. -/
theorem units_conjugate {F : Matrix (Fin D) (Fin D) K} {r s : Fin D} (hF : F r s ≠ 0)
    {E : Fin D → Fin D → Matrix (Fin D) (Fin D) K}
    (h1 : ∀ i j k l, F * (E i j * E k l) = if j = k then F * E i l else 0)
    (h3 : F * ∑ i, E i i = F) :
    ∃ p, ∃ B : (Matrix (Fin D) (Fin D) K)ˣ,
      (∀ j l, (B : Matrix (Fin D) (Fin D) K) j l = (F * E p j) r l) ∧
        ∀ k l, (B : Matrix (Fin D) (Fin D) K) * E k l =
          single k l 1 * (B : Matrix (Fin D) (Fin D) K) := by
  have hp : ∃ p l, (F * E p p) r l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun (congrFun h3 r) s
    rw [Finset.mul_sum, Matrix.sum_apply] at h
    rw [Finset.sum_eq_zero fun i _ => hcon i s] at h
    exact hF h.symm
  obtain ⟨p, l0, hp⟩ := hp
  let B : Matrix (Fin D) (Fin D) K := Matrix.of fun j l => (F * E p j) r l
  have hB : ∀ k l, B * E k l = single k l 1 * B := by
    intro k l
    ext j m
    have e1 : (B * E k l) j m = (F * E p j * E k l) r m := rfl
    rw [e1, Matrix.mul_assoc, h1]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, single_mul_apply_same, one_mul]
      rfl
    · rw [if_neg hjk, single_mul_apply_of_ne _ _ _ _ _ hjk]
      rfl
  have hinj : Function.Injective B.vecMul := by
    intro v w hvw
    have h0 : (v - w) ᵥ* B = 0 := by
      rw [Matrix.sub_vecMul]
      exact sub_eq_zero.2 hvw
    funext k
    have h2 : ((v - w) ᵥ* (B * E k p)) l0 = 0 := by
      rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
      rfl
    rw [hB, ← Matrix.vecMul_vecMul] at h2
    have h3' : (v - w) ᵥ* single k p (1 : K) = Pi.single p ((v - w) k) := by
      funext q
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single k]
      · by_cases hq : p = q
        · subst hq
          rw [single_apply_same, mul_one, Pi.single_eq_same]
        · rw [single_apply_of_col_ne _ _ hq, mul_zero, Pi.single_eq_of_ne (Ne.symm hq)]
      · intro b _ hb
        rw [single_apply_of_row_ne (Ne.symm hb), mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h3', Matrix.single_vecMul] at h2
    have h4 : (v - w) k * (F * E p p) r l0 = 0 := h2
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 hp
  obtain ⟨u, hu⟩ := Matrix.vecMul_injective_iff_isUnit.1 hinj
  refine ⟨p, u, fun j l => ?_, fun k l => ?_⟩
  · rw [hu]
    rfl
  · rw [hu]
    exact hB k l

/-- A matrix that commutes with every `E k l` is a scalar matrix. -/
theorem scalar_of_commute {B : (Matrix (Fin D) (Fin D) K)ˣ}
    {E : Fin D → Fin D → Matrix (Fin D) (Fin D) K}
    (hB : ∀ k l, (B : Matrix (Fin D) (Fin D) K) * E k l =
      single k l 1 * (B : Matrix (Fin D) (Fin D) K))
    {V : Matrix (Fin D) (Fin D) K} (hV : ∀ k l, V * E k l = E k l * V) :
    ∃ c : K, V = c • (1 : Matrix (Fin D) (Fin D) K) := by
  have hs : ∀ k l, single k l (1 : K) = (B : Matrix _ _ K) * E k l * (↑B⁻¹ : Matrix _ _ K) := by
    intro k l
    rw [hB, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hc : ∀ k l, Commute (single k l (1 : K))
      ((B : Matrix _ _ K) * V * (↑B⁻¹ : Matrix _ _ K)) := by
    intro k l
    show single k l (1 : K) * _ = _ * single k l (1 : K)
    rw [hs]
    have e : ∀ X Y : Matrix (Fin D) (Fin D) K,
        (B : Matrix _ _ K) * X * (↑B⁻¹ : Matrix _ _ K) *
          ((B : Matrix _ _ K) * Y * (↑B⁻¹ : Matrix _ _ K)) =
          (B : Matrix _ _ K) * (X * Y) * (↑B⁻¹ : Matrix _ _ K) := by
      intro X Y
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [e, e, hV]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 hc
  refine ⟨c, ?_⟩
  have h1 : (B : Matrix _ _ K) * V * (↑B⁻¹ : Matrix _ _ K) =
      c • (1 : Matrix (Fin D) (Fin D) K) := by
    rw [← hc, Matrix.smul_one_eq_diagonal]
    rfl
  calc V = (↑B⁻¹ : Matrix _ _ K) * ((B : Matrix _ _ K) * V * (↑B⁻¹ : Matrix _ _ K)) *
          (B : Matrix (Fin D) (Fin D) K) := by
        simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    _ = c • (1 : Matrix (Fin D) (Fin D) K) := by
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_mul]

end Units

/-! ## The equations of two polynomials -/

/-- The names of the unary symbols: a pair `(i, j)` for a matrix unit, or an unknown. -/
abbrev Nm (D : ℕ) (κ : Type) := (Fin D × Fin D) ⊕ κ

section Polynomials

variable {D : ℕ} {κ : Type}

/-- The value of a polynomial. A polynomial is a list of monomials, a monomial a list of unknowns. -/
def value {R : Type*} [CommSemiring R] (m : κ → R) (P : List (List κ)) : R :=
  (P.map fun w => (w.map m).prod).sum

/-- The empty word or one symbol `g i j`. -/
def ctxW : Option (Fin D × Fin D) → List (Nm D κ)
  | none => []
  | some p => [.inl p]

/-- `g i j g k l + 1 = g i j + g k l` for `j ≠ k`, and `g i j g j l + 1 + 1 = g i j + g j l + g i l`. -/
def unitE (i j k l : Fin D) : Equation (Nm D κ) :=
  ([.inl (i, j), .inl (k, l)] :: [] :: (if j = k then [[]] else []),
    [.inl (i, j)] :: [.inl (k, l)] :: (if j = k then [[.inl (i, l)]] else []))

/-- The sum of the symbols `g i i` is `D + 1`. -/
def oneE : Equation (Nm D κ) :=
  ((List.finRange D).map fun i => [.inl (i, i)], List.replicate (D + 1) [])

/-- An unknown commutes with the symbols `g i j`, behind the empty word and behind each `g b c`. -/
def commE (W : Option (Fin D × Fin D)) (k : κ) (p : Fin D × Fin D) : Equation (Nm D κ) :=
  ([ctxW W ++ [.inr k, .inl p]], [ctxW W ++ [.inl p, .inr k]])

/-- The equation `P = Q`. -/
def polyE (P Q : List (List κ)) : Equation (Nm D κ) :=
  (P.map (List.map .inr), Q.map (List.map .inr))

/-- All pairs of coordinates. -/
def pairs (D : ℕ) : List (Fin D × Fin D) :=
  (List.finRange D).flatMap fun i => (List.finRange D).map fun j => (i, j)

theorem mem_pairs (p : Fin D × Fin D) : p ∈ pairs D :=
  List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, List.mem_map.2 ⟨p.2, List.mem_finRange _, rfl⟩⟩

/-- The equations of the matrix units. -/
def unitEs (D : ℕ) (κ : Type) : List (Equation (Nm D κ)) :=
  (pairs D).flatMap fun p => (pairs D).map fun q => unitE p.1 p.2 q.1 q.2

/-- The equations of commutation for a list of unknowns. -/
def commEs (D : ℕ) (ks : List κ) : List (Equation (Nm D κ)) :=
  ks.flatMap fun k => (none :: (pairs D).map some).flatMap fun W => (pairs D).map (commE W k)

/-- The equations of two polynomials in dimension `D`. -/
def eqs (D : ℕ) (P Q : List (List κ)) : List (Equation (Nm D κ)) :=
  polyE P Q :: oneE :: (unitEs D κ ++ commEs D (P ++ Q).flatten)

/-- New names for the unary symbols of an equation. -/
def mapE {U V : Type} (nm : U → V) (e : Equation U) : Equation V :=
  (e.1.map (List.map nm), e.2.map (List.map nm))

theorem sumW_map {U V : Type} {R : Type*} [CommSemiring R] (nm : U → V)
    (μ : V → Matrix (Fin D) (Fin D) R) (ws : List (List U)) :
    sumW μ (ws.map (List.map nm)) = sumW (μ ∘ nm) ws := by
  unfold sumW
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  show ((w.map nm).map μ).prod = (w.map (μ ∘ nm)).prod
  rw [List.map_map]

end Polynomials

/-! ## Matrices that satisfy the equations give a solution -/

section Main

variable {R : Type*} [CommSemiring R] {K : Type*} [Field K] {D : ℕ} {κ U : Type}

/-- The matrices. Matrices behind a matrix with a nonzero entry that satisfy the equations of `P`
and `Q` give a solution: each unknown of `P` and `Q` is a scalar matrix, and the scalars solve `P = Q`. -/
theorem solution_of_matrices (φ : R →+* K) (hφ : Function.Injective φ) {P Q : List (List κ)}
    {A : Matrix (Fin D) (Fin D) R} {r s : Fin D} (hA : A r s ≠ 0)
    {μ : Nm D κ → Matrix (Fin D) (Fin D) R}
    (h : ∀ e ∈ eqs D P Q, A * sumW μ e.1 = A * sumW μ e.2) :
    (∀ k ∈ (P ++ Q).flatten, ∀ i j, μ (.inr k) i j = if i = j then μ (.inr k) r r else 0) ∧
      value (fun k => μ (.inr k) r r) P = value (fun k => μ (.inr k) r r) Q := by
  let T : Matrix (Fin D) (Fin D) R →+* Matrix (Fin D) (Fin D) K := φ.mapMatrix
  have hT : ∀ (M : Matrix (Fin D) (Fin D) R) i j, T M i j = φ (M i j) := fun _ _ _ => rfl
  have hq : ∀ e ∈ eqs D P Q, T A * T (sumW μ e.1) = T A * T (sumW μ e.2) := by
    intro e he
    rw [← map_mul, h e he, map_mul]
  generalize hFdef : T A = F at hq
  have hF : F r s ≠ 0 := by
    rw [← hFdef, hT]
    exact fun h0 => hA (hφ (h0.trans (map_zero φ).symm))
  let G : Fin D → Fin D → Matrix (Fin D) (Fin D) K := fun i j => T (μ (.inl (i, j)))
  let V : κ → Matrix (Fin D) (Fin D) K := fun k => T (μ (.inr k))
  -- membership of the equations
  have mUnit : ∀ i j k l, (unitE i j k l : Equation (Nm D κ)) ∈ eqs D P Q := fun i j k l =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨(i, j), mem_pairs _, List.mem_map.2 ⟨(k, l), mem_pairs _, rfl⟩⟩)))
  have mOne : (oneE : Equation (Nm D κ)) ∈ eqs D P Q :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have mComm : ∀ W, ∀ k ∈ (P ++ Q).flatten, ∀ p, (commE W k p : Equation (Nm D κ)) ∈ eqs D P Q := by
    intro W k hk p
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨W, ?_, List.mem_map.2 ⟨p, mem_pairs _, rfl⟩⟩⟩)))
    cases W with
    | none => exact List.mem_cons_self
    | some b => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, mem_pairs _, rfl⟩)
  -- the relations of the matrix units
  let E : Fin D → Fin D → Matrix (Fin D) (Fin D) K := fun i j => G i j - 1
  have hE1 : ∀ i j k l, F * (E i j * E k l) = if j = k then F * E i l else 0 := by
    intro i j k l
    have e := hq _ (mUnit i j k l)
    have x : F * (E i j * E k l) = F * (G i j * G k l) - F * G i j - F * G k l + F := by
      show F * ((G i j - 1) * (G k l - 1)) = _
      noncomm_ring
    by_cases hjk : j = k
    · rw [if_pos hjk]
      have e' : F * (G i j * G k l) + (F + F) = F * G i j + (F * G k l + F * G i l) := by
        simpa [unitE, hjk, sumW, matW, map_add, map_mul, mul_add, G] using e
      have y : F * E i l = F * G i l - F := by
        show F * (G i l - 1) = _
        rw [mul_sub, mul_one]
      rw [x, y, eq_sub_of_add_eq e']
      abel
    · rw [if_neg hjk]
      have e' : F * (G i j * G k l) + F = F * G i j + F * G k l := by
        simpa [unitE, hjk, sumW, matW, map_add, map_mul, mul_add, G] using e
      rw [x, eq_sub_of_add_eq e']
      abel
  have hE3 : F * ∑ i, E i i = F := by
    have e := hq _ mOne
    have e1 : sumW μ (oneE : Equation (Nm D κ)).1 = ∑ i, μ (.inl (i, i)) := by
      show (((List.finRange D).map fun i => [Sum.inl (i, i)]).map (matW μ)).sum = _
      rw [List.map_map, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      show ([μ (.inl (i, i))] : List _).prod = _
      rw [List.prod_singleton]
    have e2 : sumW μ (oneE : Equation (Nm D κ)).2 = (D + 1) • 1 := by
      show ((List.replicate (D + 1) ([] : List (Nm D κ))).map (matW μ)).sum = _
      rw [List.map_replicate, List.sum_replicate]
      rfl
    rw [e1, e2, map_sum, map_nsmul, map_one, mul_smul_comm, mul_one] at e
    have e3 : F * ∑ i, E i i = ∑ i, (F * G i i - F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show F * (G i i - 1) = _
      rw [mul_sub, mul_one]
    rw [e3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    show F * ∑ i, T (μ (.inl (i, i))) - _ = _
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, succ_nsmul, add_sub_cancel_left]
  obtain ⟨p, B, hrow, hBE⟩ := units_conjugate hF hE1 hE3
  -- an equation behind `F` and behind every `F * G b c` is an equation of matrices
  have cancel : ∀ X Y : Matrix (Fin D) (Fin D) K, F * X = F * Y →
      (∀ b c, F * G b c * X = F * G b c * Y) → X = Y := by
    intro X Y h1 h2
    refine (Units.mul_right_inj B).1 ?_
    ext j m
    have e : ∀ Z : Matrix (Fin D) (Fin D) K,
        ((B : Matrix (Fin D) (Fin D) K) * Z) j m = (F * E p j * Z) r m := by
      intro Z
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun q _ => by rw [hrow]
    have e2 : ∀ Z : Matrix (Fin D) (Fin D) K, F * E p j * Z = F * G p j * Z - F * Z := by
      intro Z
      show F * (G p j - 1) * Z = _
      rw [mul_sub, mul_one, sub_mul]
    rw [e, e, e2, e2, h1, h2]
  have hcomm : ∀ k ∈ (P ++ Q).flatten, ∀ i j, V k * G i j = G i j * V k := by
    intro k hk i j
    refine cancel _ _ ?_ fun b c => ?_
    · have e := hq _ (mComm none k hk (i, j))
      simpa [commE, ctxW, sumW, matW, map_mul, G, V] using e
    · have e := hq _ (mComm (some (b, c)) k hk (i, j))
      simpa [commE, ctxW, sumW, matW, map_mul, mul_assoc, G, V] using e
  have hscalar : ∀ k ∈ (P ++ Q).flatten, V k =
      φ (μ (.inr k) r r) • (1 : Matrix (Fin D) (Fin D) K) := by
    intro k hk
    obtain ⟨c, hc⟩ := scalar_of_commute hBE (V := V k) fun i j => by
      show V k * (G i j - 1) = (G i j - 1) * V k
      rw [mul_sub, sub_mul, mul_one, one_mul, hcomm k hk]
    have h1 : φ (μ (.inr k) r r) = c := by
      have h2 := congrFun (congrFun hc r) r
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
      exact h2
    rw [h1]
    exact hc
  -- the polynomials
  have hword : ∀ w : List κ, (∀ k ∈ w, k ∈ (P ++ Q).flatten) →
      T (matW μ (w.map .inr)) =
        φ ((w.map fun k => μ (.inr k) r r).prod) • (1 : Matrix (Fin D) (Fin D) K) := by
    intro w
    induction w with
    | nil =>
      intro _
      show T 1 = _
      rw [map_one, List.map_nil, List.prod_nil, map_one, one_smul]
    | cons k w ih =>
      intro hw
      show T (μ (.inr k) * matW μ (w.map .inr)) = _
      rw [map_mul, ih fun k hk => hw k (List.mem_cons_of_mem _ hk)]
      show V k * _ = _
      rw [hscalar k (hw k List.mem_cons_self), Matrix.smul_mul, Matrix.one_mul, smul_smul,
        List.map_cons, List.prod_cons, map_mul]
  have hpoly : ∀ L : List (List κ), (∀ w ∈ L, ∀ k ∈ w, k ∈ (P ++ Q).flatten) →
      F * T (sumW μ (L.map (List.map .inr))) = φ (value (fun k => μ (.inr k) r r) L) • F := by
    intro L
    induction L with
    | nil =>
      intro _
      show F * T 0 = φ 0 • F
      rw [map_zero, map_zero, mul_zero, zero_smul]
    | cons w L ih =>
      intro hL
      show F * T (matW μ (w.map .inr) + sumW μ (L.map (List.map .inr))) =
        φ ((w.map fun k => μ (.inr k) r r).prod + value (fun k => μ (.inr k) r r) L) • F
      rw [map_add, mul_add, ih fun w hw => hL w (List.mem_cons_of_mem _ hw),
        hword w (hL w List.mem_cons_self), Matrix.mul_smul, Matrix.mul_one, map_add, add_smul]
  refine ⟨fun k hk i j => hφ ?_, hφ ?_⟩
  · have h1 := congrFun (congrFun (hscalar k hk) i) j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    have h2 : φ (μ (.inr k) i j) = φ (μ (.inr k) r r) * if i = j then 1 else 0 := h1
    rw [h2]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, map_zero]
  · have e : F * T (sumW μ (P.map (List.map .inr))) = F * T (sumW μ (Q.map (List.map .inr))) :=
      hq _ (List.mem_cons_self : (polyE P Q : Equation (Nm D κ)) ∈ eqs D P Q)
    have hmem : ∀ L ⊆ P ++ Q, ∀ w ∈ L, ∀ k ∈ w, k ∈ (P ++ Q).flatten := fun L hL w hw k hk =>
      List.mem_flatten.2 ⟨w, hL hw, hk⟩
    rw [hpoly P (hmem P (List.subset_append_left _ _)),
      hpoly Q (hmem Q (List.subset_append_right _ _))] at e
    have e1 := congrFun (congrFun e r) s
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at e1
    exact mul_right_cancel₀ hF e1

/-! ## The matrices of a solution -/

/-- The matrices of a solution: the identity plus a standard matrix unit for `g i j`, and `m k` times the
identity for the unknown `k`. -/
def solMu (D : ℕ) (m : κ → R) : Nm D κ → Matrix (Fin D) (Fin D) R
  | .inl p => 1 + single p.1 p.2 1
  | .inr k => m k • 1

theorem solMu_word (m : κ → R) (w : List κ) :
    matW (solMu D m) (w.map .inr) = (w.map m).prod • 1 := by
  induction w with
  | nil =>
    show (1 : Matrix (Fin D) (Fin D) R) = _
    rw [List.map_nil, List.prod_nil, one_smul]
  | cons k w ih =>
    show m k • (1 : Matrix (Fin D) (Fin D) R) * matW (solMu D m) (w.map .inr) = _
    rw [ih, Matrix.smul_mul, Matrix.one_mul, smul_smul, List.map_cons, List.prod_cons]

theorem solMu_poly (m : κ → R) (L : List (List κ)) :
    sumW (solMu D m) (L.map (List.map .inr)) = value m L • 1 := by
  induction L with
  | nil => exact (zero_smul R _).symm
  | cons w L ih =>
    show matW (solMu D m) (w.map .inr) + sumW (solMu D m) (L.map (List.map .inr)) =
      ((w.map m).prod + value m L) • 1
    rw [solMu_word, ih, add_smul]

theorem sum_single_diag : ∑ i : Fin D, single i i (1 : R) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_eq_single a]
    · exact single_apply_same _ _ _
    · intro c _ hc
      exact single_apply_of_row_ne hc _ _ _
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [if_neg hab]
    exact Finset.sum_eq_zero fun c _ =>
      single_apply_of_ne _ _ _ _ _ fun h => hab (h.1.symm.trans h.2)

/-- The matrices of a solution satisfy the equations. -/
theorem solMu_eqs {m : κ → R} {P Q : List (List κ)} (h : value m P = value m Q) :
    ∀ e ∈ eqs D P Q, sumW (solMu D m) e.1 = sumW (solMu D m) e.2 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · show sumW (solMu D m) (P.map (List.map .inr)) = sumW (solMu D m) (Q.map (List.map .inr))
    rw [solMu_poly, solMu_poly, h]
  rcases List.mem_cons.1 he with rfl | he
  · have e1 : sumW (solMu D m) (oneE : Equation (Nm D κ)).1 =
        ∑ i : Fin D, (1 + single i i (1 : R)) := by
      show (((List.finRange D).map fun i => [Sum.inl (i, i)]).map (matW (solMu D m))).sum = _
      rw [List.map_map, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      show ([1 + single i i 1] : List (Matrix (Fin D) (Fin D) R)).prod = _
      rw [List.prod_singleton]
    have e2 : sumW (solMu D m) (oneE : Equation (Nm D κ)).2 = (D + 1) • 1 := by
      show ((List.replicate (D + 1) ([] : List (Nm D κ))).map (matW (solMu D m))).sum = _
      rw [List.map_replicate, List.sum_replicate]
      rfl
    rw [e1, e2, Finset.sum_add_distrib, sum_single_diag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    exact (succ_nsmul _ _).symm
  rcases List.mem_append.1 he with he | he
  · obtain ⟨⟨i, j⟩, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨k, l⟩, _, rfl⟩ := List.mem_map.1 he
    show sumW (solMu D m) (unitE i j k l).1 = sumW (solMu D m) (unitE i j k l).2
    by_cases hjk : j = k
    · subst hjk
      have e1 : sumW (solMu D m) (unitE i j j l : Equation (Nm D κ)).1 =
          (1 + single i j 1) * (1 + single j l 1) + (1 + 1) := by
        simp [unitE, sumW, matW, solMu]
      have e2 : sumW (solMu D m) (unitE i j j l : Equation (Nm D κ)).2 =
          (1 + single i j 1) + ((1 + single j l 1) + (1 + single i l 1)) := by
        simp [unitE, sumW, matW, solMu]
      rw [e1, e2, add_mul, mul_add, mul_add, single_mul_single_same]
      simp only [mul_one, one_mul]
      abel
    · have e1 : sumW (solMu D m) (unitE i j k l : Equation (Nm D κ)).1 =
          (1 + single i j 1) * (1 + single k l 1) + 1 := by
        simp [unitE, hjk, sumW, matW, solMu]
      have e2 : sumW (solMu D m) (unitE i j k l : Equation (Nm D κ)).2 =
          (1 + single i j 1) + (1 + single k l 1) := by
        simp [unitE, hjk, sumW, matW, solMu]
      rw [e1, e2, add_mul, mul_add, mul_add, single_mul_single_of_ne _ _ _ _ hjk]
      simp only [mul_one, one_mul]
      abel
  · obtain ⟨k, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨W, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    show matW (solMu D m) (ctxW W ++ [.inr k, .inl p]) + 0 =
      matW (solMu D m) (ctxW W ++ [.inl p, .inr k]) + 0
    unfold matW
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    congr 2
    simp [solMu]

/-! ## The one rule: an orientation gives a solution -/

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]

omit [Archimedean R] in
/-- The scalars of a monotone interpretation are at least one. -/
theorem positive_solution {J : Set (Fin D)} (hJ : J.Nonempty) {P Q : List (List κ)}
    {nm : Nm D κ → U} {I : Interpretation R (sig U) D} (hm : I.IsMonotone J) {r : Fin D}
    (hsc : ∀ k ∈ (P ++ Q).flatten, ∀ i j, (matU I ∘ nm) (.inr k) i j =
      if i = j then (matU I ∘ nm) (.inr k) r r else 0)
    (hval : value (fun k => (matU I ∘ nm) (.inr k) r r) P =
      value (fun k => (matU I ∘ nm) (.inr k) r r) Q) :
    ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q := by
  classical
  obtain ⟨i, hi⟩ := hJ
  refine ⟨fun k => if k ∈ (P ++ Q).flatten then (matU I ∘ nm) (.inr k) r r else 1, fun k => ?_, ?_⟩
  · show 1 ≤ if k ∈ (P ++ Q).flatten then (matU I ∘ nm) (.inr k) r r else 1
    split_ifs with hk
    · obtain ⟨j, _, h1⟩ := hm (Op.u (nm (.inr k)))
        (show Fin ((sig U).arity (Op.u (nm (.inr k)))) from (0 : Fin 1)) i hi
      have h2 : 1 ≤ (matU I ∘ nm) (.inr k) j i := h1
      rw [hsc k hk j i] at h2
      split_ifs at h2
      · exact h2
      · exact absurd h2 (not_le_of_gt zero_lt_one)
    · exact le_refl 1
  · have hcongr : ∀ L ⊆ P ++ Q,
        value (fun k => if k ∈ (P ++ Q).flatten then (matU I ∘ nm) (.inr k) r r else 1) L =
          value (fun k => (matU I ∘ nm) (.inr k) r r) L := by
      intro L hL
      unfold value
      congr 1
      refine List.map_congr_left fun w hw => ?_
      congr 1
      refine List.map_congr_left fun k hk => ?_
      exact if_pos (List.mem_flatten.2 ⟨w, hL hw, hk⟩)
    rw [hcongr P (List.subset_append_left _ _), hcongr Q (List.subset_append_right _ _), hval]

/-- An orientation of the rule of `P` and `Q` gives a solution, and a monotone orientation gives a
solution with every unknown at least one. -/
theorem solution_of_orients (φ : R →+* K) (hφ : Function.Injective φ) {J : Set (Fin D)} {δ : R}
    (hδ : 0 < δ) {P Q : List (List κ)} (nm : Nm D κ → U) {I : Interpretation R (sig U) D}
    (h : I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) :
    (∃ m : κ → R, value m P = value m Q) ∧
      (J.Nonempty → I.IsMonotone J → ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q) := by
  obtain ⟨r, s, hrs⟩ := exists_entry I hδ h
  have heq : ∀ e ∈ eqs D P Q,
      matA I 0 * sumW (matU I ∘ nm) e.1 = matA I 0 * sumW (matU I ∘ nm) e.2 := by
    intro e he
    have h1 := equations_of_orients I h (List.mem_map.2 ⟨e, he, rfl⟩ : mapE nm e ∈ _)
    rwa [show (mapE nm e).1 = e.1.map (List.map nm) from rfl,
      show (mapE nm e).2 = e.2.map (List.map nm) from rfl, sumW_map, sumW_map] at h1
  obtain ⟨hsc, hval⟩ := solution_of_matrices φ hφ hrs heq
  exact ⟨⟨_, hval⟩, fun hJ hm => positive_solution hJ hm hsc hval⟩

/-! ## A solution gives an orientation -/

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The matrices of a solution satisfy the equations under every injective choice of names. -/
theorem extend_eqs {P Q : List (List κ)} {nm : Nm D κ → U} (hnm : Function.Injective nm) {m : κ → R}
    (h : value m P = value m Q) :
    ∀ e ∈ (eqs D P Q).map (mapE nm),
      sumW (Function.extend nm (solMu D m) 1) e.1 = sumW (Function.extend nm (solMu D m) 1) e.2 := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  show sumW _ (e'.1.map (List.map nm)) = sumW _ (e'.2.map (List.map nm))
  rw [sumW_map, sumW_map, Function.extend_comp hnm]
  exact solMu_eqs h e' he'

omit [Archimedean R] in
/-- The matrices of a solution with every unknown at least one are monotone. -/
theorem extend_monotone {J : Set (Fin D)} {nm : Nm D κ → U} (hnm : Function.Injective nm) {m : κ → R}
    (hm : ∀ k, 1 ≤ m k) :
    ∀ s, ∀ i ∈ J, ∃ q ∈ J, 1 ≤ Function.extend nm (solMu D m) 1 s q i := by
  intro s i hi
  refine ⟨i, hi, ?_⟩
  by_cases hs : ∃ a, nm a = s
  · obtain ⟨a, rfl⟩ := hs
    rw [hnm.extend_apply]
    cases a with
    | inl p =>
      show 1 ≤ (1 : Matrix (Fin D) (Fin D) R) i i + single p.1 p.2 1 i i
      rw [Matrix.one_apply_eq]
      exact le_add_of_nonneg_right (zero_le _)
    | inr k =>
      show 1 ≤ m k * (1 : Matrix (Fin D) (Fin D) R) i i
      rw [Matrix.one_apply_eq, mul_one]
      exact hm k
  · rw [Function.extend_apply' _ _ _ hs, Pi.one_apply, Matrix.one_apply_eq]

omit [Archimedean R] in
/-- A solution gives an orientation, and a solution with every unknown at least one gives a
monotone orientation. -/
theorem orients_of_solution {J : Set (Fin D)} (hJ : J.Nonempty) (δ : R) {P Q : List (List κ)}
    {nm : Nm D κ → U} (hnm : Function.Injective nm) {m : κ → R} (h : value m P = value m Q) :
    ∃ I : Interpretation R (sig U) D,
      I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm))) ∧
        ((∀ k, 1 ≤ m k) → I.IsMonotone J) := by
  obtain ⟨j, hj⟩ := hJ
  exact ⟨solI (Function.extend nm (solMu D m) 1) δ j,
    orients_of_equations _ δ j hj (extend_eqs hnm h),
    fun hm => solI_monotone _ δ j (extend_monotone hnm hm)⟩

/-! ## The equivalences -/

/-- Weakly monotone. For every dimension `D`, every nonempty set `J` of strict coordinates and
every step `δ > 0`, a matrix interpretation of dimension `D` over `R` orients the one rule of `P` and `Q`
if and only if `P = Q` has a solution in `R`. -/
theorem one_rule_iff (φ : R →+* K) (hφ : Function.Injective φ) {J : Set (Fin D)} (hJ : J.Nonempty)
    {δ : R} (hδ : 0 < δ) (P Q : List (List κ)) {nm : Nm D κ → U} (hnm : Function.Injective nm) :
    (∃ I : Interpretation R (sig U) D,
      I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) ↔
      ∃ m : κ → R, value m P = value m Q :=
  ⟨fun ⟨_, h⟩ => (solution_of_orients φ hφ hδ nm h).1, fun ⟨_, h⟩ =>
    let ⟨I, h1, _⟩ := orients_of_solution hJ δ hnm h
    ⟨I, h1⟩⟩

/-- Monotone. For every dimension `D`, every nonempty set `J` of strict coordinates and every step
`δ > 0`, a monotone matrix interpretation of dimension `D` over `R` orients the one rule of `P` and `Q` if
and only if `P = Q` has a solution with every unknown at least one. -/
theorem one_rule_monotone_iff (φ : R →+* K) (hφ : Function.Injective φ) {J : Set (Fin D)}
    (hJ : J.Nonempty) {δ : R} (hδ : 0 < δ) (P Q : List (List κ)) {nm : Nm D κ → U}
    (hnm : Function.Injective nm) :
    (∃ I : Interpretation R (sig U) D, I.IsMonotone J ∧
      I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) ↔
      ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q :=
  ⟨fun ⟨_, hm, h⟩ => (solution_of_orients φ hφ hδ nm h).2 hJ hm, fun ⟨_, hm, h⟩ =>
    let ⟨I, h1, h2⟩ := orients_of_solution hJ δ hnm h
    ⟨I, h2 hm, h1⟩⟩

end Main

/-! ## The natural, the rational and the real numbers -/

section Cases

open scoped NNReal

variable {D : ℕ} {κ U : Type} {J : Set (Fin D)}

/-- `ℕ`. One rule and monotone matrix interpretations of dimension `D` over the natural
numbers. -/
theorem one_rule_nat (hJ : J.Nonempty) (P Q : List (List κ)) {nm : Nm D κ → U}
    (hnm : Function.Injective nm) :
    (∃ I : Interpretation ℕ (sig U) D, I.IsMonotone J ∧
      I.Orients J 1 (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) ↔
      ∃ m : κ → ℕ, (∀ k, 1 ≤ m k) ∧ value m P = value m Q :=
  one_rule_monotone_iff (Nat.castRingHom ℚ) Nat.cast_injective hJ one_pos P Q hnm

/-- `ℚ≥0`. One rule and monotone matrix interpretations of dimension `D` over the nonnegative
rational numbers. -/
theorem one_rule_nnrat (hJ : J.Nonempty) {δ : ℚ≥0} (hδ : 0 < δ) (P Q : List (List κ))
    {nm : Nm D κ → U} (hnm : Function.Injective nm) :
    (∃ I : Interpretation ℚ≥0 (sig U) D, I.IsMonotone J ∧
      I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) ↔
      ∃ m : κ → ℚ≥0, (∀ k, 1 ≤ m k) ∧ value m P = value m Q :=
  one_rule_monotone_iff NNRat.coeHom NNRat.coe_injective hJ hδ P Q hnm

/-- `ℝ≥0`. One rule and monotone matrix interpretations of dimension `D` over the nonnegative
real numbers. -/
theorem one_rule_nnreal (hJ : J.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) (P Q : List (List κ))
    {nm : Nm D κ → U} (hnm : Function.Injective nm) :
    (∃ I : Interpretation ℝ≥0 (sig U) D, I.IsMonotone J ∧
      I.Orients J δ (ruleL ((eqs D P Q).map (mapE nm))) (ruleR ((eqs D P Q).map (mapE nm)))) ↔
      ∃ m : κ → ℝ≥0, (∀ k, 1 ≤ m k) ∧ value m P = value m Q :=
  one_rule_monotone_iff NNReal.toRealHom NNReal.coe_injective hJ hδ P Q hnm

end Cases

end ObservationBoundary.Meta.MatrixTermination
