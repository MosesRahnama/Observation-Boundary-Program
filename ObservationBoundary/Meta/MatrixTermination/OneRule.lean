/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.PolynomiallyOriented

set_option autoImplicit false

/-!
# One rewrite rule for a list of equations, in every dimension

For a finite list `E` of equations between sums of words of unary symbols the file defines one rewrite
rule. The rule has an outer list built with `b` and one inner list built with `a`. An orientation by a
matrix interpretation of any dimension gives a matrix `F` that is not zero, with `F F = F`, such that every
equation of `E` holds behind `F` and the row space of `F` is closed under the chosen unary symbols.
Matrices that solve `E` orient the rule. The interpretation `[b](x, y) = x y + x + y`,
`[a](x, y) = x + y` over the natural numbers orients the rule for every `E` with nonempty sides.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Frames, entries and the rule -/

/-- A context with one hole: a binary symbol with the constant `z` in the other argument, or a unary
symbol. -/
inductive Frame (U : Type) : Type
  | al | ar | bl | br
  | u (s : U)

section Rule

variable {U : Type}

/-- The term with `t` in the hole of a frame. -/
def Frame.fill : Frame U → Term (sig U) ℕ → Term (sig U) ℕ
  | .al, t => aT t zT
  | .ar, t => aT zT t
  | .bl, t => bT t zT
  | .br, t => bT zT t
  | .u s, t => uT s t

/-- A word of frames in front of a variable. -/
def wordF : List (Frame U) → ℕ → Term (sig U) ℕ
  | [], x => .var x
  | f :: w, x => f.fill (wordF w x)

/-- The entries of a list of equations: each equation contributes its left sum in one new variable and its
right sum in another new variable. The new variables start at `c`. -/
def ent (c : ℕ) : List (Equation (Frame U)) → List (Term (sig U) ℕ)
  | [] => []
  | e :: es => (e.1.map fun w => wordF w (2 * es.length + c)) ++
      (e.2.map fun w => wordF w (2 * es.length + c + 1)) ++ ent c es

/-- The list `b(t₁, b(t₂, … b(tₙ, z)))`. -/
def listB : List (Term (sig U) ℕ) → Term (sig U) ℕ
  | [] => zT
  | t :: ts => bT t (listB ts)

/-- One side of the rule: two variables, the constant `k` with the inner list of `E`, and the entries of
the outer equations `O`. -/
def side (x y : ℕ) (k : Term (sig U) ℕ) (E O : List (Equation (Frame U))) : Term (sig U) ℕ :=
  listB (.var x :: .var y :: bT k (listT (ent (2 * O.length + 2) E)) :: ent 2 O)

/-- The left side of the rule. -/
def tauL (E O : List (Equation (Frame U))) : Term (sig U) ℕ := side 0 1 oT E O

/-- The right side of the rule: the two variables change places, `o` becomes `z`, and the two sums of each
equation change places. -/
def tauR (E O : List (Equation (Frame U))) : Term (sig U) ℕ :=
  side 1 0 zT (E.map Prod.swap) (O.map Prod.swap)

/-! ## The matrices of the entries -/

variable {R : Type*} [CommSemiring R] {D : ℕ} (I : Interpretation R (sig U) D)

/-- The matrix of a frame. -/
def matF : Frame U → Matrix (Fin D) (Fin D) R
  | .al => matA I 0
  | .ar => matA I 1
  | .bl => matB I 0
  | .br => matB I 1
  | .u s => matU I s

theorem coeff_fill (x : ℕ) (f : Frame U) (t : Term (sig U) ℕ) :
    I.coeff x (f.fill t) = matF I f * I.coeff x t := by
  cases f with
  | al =>
    show I.coeff x (aT t zT) = matA I 0 * I.coeff x t
    rw [coeff_aT, coeff_zT, mul_zero, add_zero]
  | ar =>
    show I.coeff x (aT zT t) = matA I 1 * I.coeff x t
    rw [coeff_aT, coeff_zT, mul_zero, zero_add]
  | bl =>
    show I.coeff x (bT t zT) = matB I 0 * I.coeff x t
    rw [coeff_bT, coeff_zT, mul_zero, add_zero]
  | br =>
    show I.coeff x (bT zT t) = matB I 1 * I.coeff x t
    rw [coeff_bT, coeff_zT, mul_zero, zero_add]
  | u s => exact coeff_uT I x s t

theorem coeff_wordF (x : ℕ) (w : List (Frame U)) (y : ℕ) :
    I.coeff x (wordF w y) = if y = x then matW (matF I) w else 0 := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    show I.coeff x (f.fill (wordF w y)) = _
    rw [coeff_fill, ih]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, mul_zero]

theorem coeff_wordsF (x : ℕ) (ws : List (List (Frame U))) (y : ℕ) :
    ((ws.map fun w => wordF w y).map (I.coeff x)).sum = if y = x then sumW (matF I) ws else 0 := by
  induction ws with
  | nil => simp [sumW]
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, coeff_wordF]
    by_cases h : y = x
    · rw [if_pos h, if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

/-- A variable outside the range of the entries has the matrix zero in every entry. -/
theorem coeff_ent_out {c x : ℕ} (es : List (Equation (Frame U)))
    (hx : x < c ∨ 2 * es.length + c ≤ x) : ∀ t ∈ ent c es, I.coeff x t = 0 := by
  induction es with
  | nil => exact fun t ht => absurd ht List.not_mem_nil
  | cons e es ih =>
    intro t ht
    rw [List.length_cons] at hx
    rw [ent, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩) | ht
    · rw [coeff_wordF, if_neg (by omega)]
    · rw [coeff_wordF, if_neg (by omega)]
    · exact ih (by omega) t ht

theorem sum_coeff_zero {x : ℕ} {ts : List (Term (sig U) ℕ)} (h : ∀ t ∈ ts, I.coeff x t = 0) :
    (ts.map (I.coeff x)).sum = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, h t List.mem_cons_self,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht), add_zero]

/-- Each equation has a variable with its left sum on the left side and its right sum on the right side,
and a second variable with the two sums in the other order. -/
theorem coeff_ent (c : ℕ) {es : List (Equation (Frame U))} {e : Equation (Frame U)} (he : e ∈ es) :
    (∃ x, c ≤ x ∧ x < 2 * es.length + c ∧
      ((ent c es).map (I.coeff x)).sum = sumW (matF I) e.1 ∧
      ((ent c (es.map Prod.swap)).map (I.coeff x)).sum = sumW (matF I) e.2) ∧
    ∃ x, c ≤ x ∧ x < 2 * es.length + c ∧
      ((ent c es).map (I.coeff x)).sum = sumW (matF I) e.2 ∧
      ((ent c (es.map Prod.swap)).map (I.coeff x)).sum = sumW (matF I) e.1 := by
  induction es with
  | nil => exact absurd he List.not_mem_nil
  | cons e' es ih =>
    have expandL : ∀ x, ((ent c (e' :: es)).map (I.coeff x)).sum =
        (if 2 * es.length + c = x then sumW (matF I) e'.1 else 0) +
          (if 2 * es.length + c + 1 = x then sumW (matF I) e'.2 else 0) +
            ((ent c es).map (I.coeff x)).sum := by
      intro x
      rw [ent, List.map_append, List.map_append, List.sum_append, List.sum_append, coeff_wordsF,
        coeff_wordsF]
    have expandR : ∀ x, ((ent c ((e' :: es).map Prod.swap)).map (I.coeff x)).sum =
        (if 2 * es.length + c = x then sumW (matF I) e'.2 else 0) +
          (if 2 * es.length + c + 1 = x then sumW (matF I) e'.1 else 0) +
            ((ent c (es.map Prod.swap)).map (I.coeff x)).sum := by
      intro x
      rw [List.map_cons, ent, List.map_append, List.map_append, List.sum_append, List.sum_append,
        coeff_wordsF, coeff_wordsF, List.length_map]
      rfl
    have outL : ∀ x, 2 * es.length + c ≤ x → ((ent c es).map (I.coeff x)).sum = 0 := fun x hx =>
      sum_coeff_zero I (coeff_ent_out I es (Or.inr hx))
    have outR : ∀ x, 2 * es.length + c ≤ x →
        ((ent c (es.map Prod.swap)).map (I.coeff x)).sum = 0 := fun x hx =>
      sum_coeff_zero I (coeff_ent_out I _ (Or.inr (by rwa [List.length_map])))
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨⟨2 * es.length + c, by omega, by rw [List.length_cons]; omega, ?_, ?_⟩,
        2 * es.length + c + 1, by omega, by rw [List.length_cons]; omega, ?_, ?_⟩
      · rw [expandL, if_pos rfl, if_neg (by omega), outL _ le_rfl, add_zero, add_zero]
      · rw [expandR, if_pos rfl, if_neg (by omega), outR _ le_rfl, add_zero, add_zero]
      · rw [expandL, if_neg (by omega), if_pos rfl, outL _ (by omega), add_zero, zero_add]
      · rw [expandR, if_neg (by omega), if_pos rfl, outR _ (by omega), add_zero, zero_add]
    · obtain ⟨⟨x, h2, h3, hL, hR⟩, y, h4, h5, hL', hR'⟩ := ih he
      refine ⟨⟨x, h2, by rw [List.length_cons]; omega, ?_, ?_⟩,
        y, h4, by rw [List.length_cons]; omega, ?_, ?_⟩
      · rw [expandL, if_neg (by omega), if_neg (by omega), hL, zero_add, zero_add]
      · rw [expandR, if_neg (by omega), if_neg (by omega), hR, zero_add, zero_add]
      · rw [expandL, if_neg (by omega), if_neg (by omega), hL', zero_add, zero_add]
      · rw [expandR, if_neg (by omega), if_neg (by omega), hR', zero_add, zero_add]

theorem length_ent (c : ℕ) (es : List (Equation (Frame U))) :
    (ent c es).length = (ent c (es.map Prod.swap)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [ent, List.map_cons, List.length_append, List.length_map, ih, Prod.fst_swap,
      Prod.snd_swap]
    omega

theorem coeff_listB_zero {x : ℕ} {ts : List (Term (sig U) ℕ)} (h : ∀ t ∈ ts, I.coeff x t = 0) :
    I.coeff x (listB ts) = 0 := by
  induction ts with
  | nil => exact coeff_zT I x
  | cons t ts ih =>
    show I.coeff x (bT t (listB ts)) = 0
    rw [coeff_bT, h t List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht), mul_zero,
      mul_zero, add_zero]

/-- After `B₁ B₀ = B₀` each entry of the outer list has the same matrix `B₀` in front. -/
theorem coeff_listB (h : matB I 1 * matB I 0 = matB I 0) (x : ℕ) (ts : List (Term (sig U) ℕ)) :
    I.coeff x (listB ts) = matB I 0 * (ts.map (I.coeff x)).sum := by
  induction ts with
  | nil =>
    show I.coeff x zT = matB I 0 * 0
    rw [coeff_zT, mul_zero]
  | cons t ts ih =>
    show I.coeff x (bT t (listB ts)) = _
    rw [coeff_bT, ih, ← mul_assoc, h, List.map_cons, List.sum_cons, mul_add]

/-- Behind a matrix `F` with `F A₀ = F` and `F A₁ = F` the inner list is the sum of its entries. -/
theorem front_listT {F : Matrix (Fin D) (Fin D) R} (h0 : F * matA I 0 = F) (h1 : F * matA I 1 = F)
    (x : ℕ) (ts : List (Term (sig U) ℕ)) :
    F * I.coeff x (listT ts) = F * (ts.map (I.coeff x)).sum := by
  induction ts with
  | nil =>
    show F * I.coeff x zT = F * 0
    rw [coeff_zT]
  | cons t ts ih =>
    show F * I.coeff x (aT t (listT ts)) = _
    rw [coeff_aT, mul_add, ← mul_assoc, ← mul_assoc, h0, h1, ih, List.map_cons, List.sum_cons,
      mul_add]

/-- The part of the constant vector of an outer list that comes from `b` and `z`. -/
def restB : ℕ → Fin D → R
  | 0 => I.const Op.z
  | k + 1 => matB I 1 *ᵥ restB k + I.const Op.b

theorem eval_bT (α : ℕ → Fin D → R) (s t : Term (sig U) ℕ) :
    I.eval α (bT s t) = matB I 0 *ᵥ I.eval α s + matB I 1 *ᵥ I.eval α t + I.const Op.b := by
  show (∑ p : Fin 2, matB I p *ᵥ I.eval α ((![s, t] : Fin 2 → Term (sig U) ℕ) p)) + _ = _
  rw [Fin.sum_univ_two]
  rfl

theorem eval_listB (h : matB I 1 * matB I 0 = matB I 0) (α : ℕ → Fin D → R)
    (ts : List (Term (sig U) ℕ)) :
    I.eval α (listB ts) = matB I 0 *ᵥ (ts.map (I.eval α)).sum + restB I ts.length := by
  induction ts with
  | nil =>
    show I.eval α zT = matB I 0 *ᵥ 0 + I.const Op.z
    rw [eval_zT, Matrix.mulVec_zero, zero_add]
  | cons t ts ih =>
    show I.eval α (bT t (listB ts)) = _ + (matB I 1 *ᵥ restB I ts.length + I.const Op.b)
    rw [eval_bT, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, h, List.map_cons, List.sum_cons,
      Matrix.mulVec_add]
    simp only [add_assoc]

/-- The matrix of the constant with the inner list. -/
theorem coeff_special (x : ℕ) {k : Term (sig U) ℕ} (hk : I.coeff x k = 0)
    (E : List (Equation (Frame U))) (c : ℕ) :
    I.coeff x (bT k (listT (ent c E))) = matB I 1 * I.coeff x (listT (ent c E)) := by
  rw [coeff_bT, hk, mul_zero, zero_add]

/-- The matrix of one of the first two variables. -/
theorem coeff_side_small {x p q : ℕ} (hx : x < 2) {k : Term (sig U) ℕ} (hk : I.coeff x k = 0)
    (E O : List (Equation (Frame U))) :
    I.coeff x (side p q k E O) = matB I 0 * (if p = x then 1 else 0) +
      matB I 1 * (matB I 0 * (if q = x then 1 else 0)) := by
  have h1 : I.coeff x (listB (bT k (listT (ent (2 * O.length + 2) E)) :: ent 2 O)) = 0 := by
    refine coeff_listB_zero I fun t ht => ?_
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [coeff_special I x hk, coeff_listT_old I (coeff_ent_out I E (Or.inl (by omega))), mul_zero]
    · exact coeff_ent_out I O (Or.inl (by omega)) t ht
  show I.coeff x (bT (.var p) (bT (.var q) (listB (bT k (listT (ent (2 * O.length + 2) E)) ::
    ent 2 O)))) = _
  rw [coeff_bT, coeff_bT, h1, coeff_var, coeff_var, mul_zero, add_zero]

/-- The matrix of a variable of the equations. -/
theorem coeff_side_large (h : matB I 1 * matB I 0 = matB I 0) {x p q : ℕ} (hp : p < 2) (hq : q < 2)
    (hx : 2 ≤ x) {k : Term (sig U) ℕ} (hk : I.coeff x k = 0) (E O : List (Equation (Frame U))) :
    I.coeff x (side p q k E O) = matB I 0 *
      (matB I 1 * I.coeff x (listT (ent (2 * O.length + 2) E)) + ((ent 2 O).map (I.coeff x)).sum) := by
  rw [side, coeff_listB I h, List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
    List.sum_cons, coeff_var, coeff_var, if_neg (by omega), if_neg (by omega), zero_add, zero_add,
    coeff_special I x hk]

/-! ## An orientation gives the equations behind one matrix -/

section Order

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
variable {J : Set (Fin D)} {δ : R} {E O : List (Equation (Frame U))}

/-- The swap. The first two entries are two variables in the two orders, so `B₁ B₀ = B₀`. -/
theorem swapB_eq (h : I.Orients J δ (tauL E O) (tauR E O)) :
    matB I 1 * matB I 0 = matB I 0 := by
  ext i j
  refine le_antisymm ?_ ?_
  · have h1 := h.coeff_le 0 i j
    rw [tauL, tauR, coeff_side_small I (by omega) (coeff_oT I 0),
      coeff_side_small I (by omega) (coeff_zT I 0)] at h1
    simpa using h1
  · have h1 := h.coeff_le 1 i j
    rw [tauL, tauR, coeff_side_small I (by omega) (coeff_oT I 1),
      coeff_side_small I (by omega) (coeff_zT I 1)] at h1
    simpa using h1

/-- The outer equations. Each outer equation holds behind `B₀`. -/
theorem outer_eq (h : I.Orients J δ (tauL E O) (tauR E O)) {e : Equation (Frame U)} (he : e ∈ O) :
    matB I 0 * sumW (matF I) e.1 = matB I 0 * sumW (matF I) e.2 := by
  have hB := swapB_eq I h
  have inner0 : ∀ x, x < 2 * O.length + 2 → I.coeff x (listT (ent (2 * O.length + 2) E)) = 0 :=
    fun x hx => coeff_listT_old I (coeff_ent_out I E (Or.inl hx))
  have inner1 : ∀ x, x < 2 * O.length + 2 →
      I.coeff x (listT (ent (2 * (O.map Prod.swap).length + 2) (E.map Prod.swap))) = 0 :=
    fun x hx => coeff_listT_old I (coeff_ent_out I _ (Or.inl (by rwa [List.length_map])))
  have eL : ∀ x, 2 ≤ x → x < 2 * O.length + 2 →
      I.coeff x (tauL E O) = matB I 0 * ((ent 2 O).map (I.coeff x)).sum := by
    intro x hx hx'
    rw [tauL, coeff_side_large I hB (by omega) (by omega) hx (coeff_oT I x), inner0 x hx', mul_zero,
      zero_add]
  have eR : ∀ x, 2 ≤ x → x < 2 * O.length + 2 →
      I.coeff x (tauR E O) = matB I 0 * ((ent 2 (O.map Prod.swap)).map (I.coeff x)).sum := by
    intro x hx hx'
    rw [tauR, coeff_side_large I hB (by omega) (by omega) hx (coeff_zT I x), inner1 x hx', mul_zero,
      zero_add]
  obtain ⟨⟨x, hx, hx', hL, hR⟩, y, hy, hy', hL', hR'⟩ := coeff_ent I 2 he
  ext i j
  refine le_antisymm ?_ ?_
  · have h1 := h.coeff_le y i j
    rwa [eL y hy hy', eR y hy hy', hL', hR'] at h1
  · have h1 := h.coeff_le x i j
    rwa [eL x hx hx', eR x hx hx', hL, hR] at h1

/-- The inner equations. If the outer equations give `B₀ B₁ = B₀`, `B₀ A₀ = B₀` and
`B₀ A₁ = B₀`, then each inner equation holds behind `B₀`. -/
theorem inner_eq (h : I.Orients J δ (tauL E O) (tauR E O)) (h1 : matB I 0 * matB I 1 = matB I 0)
    (h2 : matB I 0 * matA I 0 = matB I 0) (h3 : matB I 0 * matA I 1 = matB I 0)
    {e : Equation (Frame U)} (he : e ∈ E) :
    matB I 0 * sumW (matF I) e.1 = matB I 0 * sumW (matF I) e.2 := by
  have hB := swapB_eq I h
  have outer0 : ∀ x, 2 * O.length + 2 ≤ x → ((ent 2 O).map (I.coeff x)).sum = 0 := fun x hx =>
    sum_coeff_zero I (coeff_ent_out I O (Or.inr hx))
  have outer1 : ∀ x, 2 * O.length + 2 ≤ x →
      ((ent 2 (O.map Prod.swap)).map (I.coeff x)).sum = 0 := fun x hx =>
    sum_coeff_zero I (coeff_ent_out I _ (Or.inr (by rwa [List.length_map])))
  have eL : ∀ x, 2 * O.length + 2 ≤ x → I.coeff x (tauL E O) =
      matB I 0 * ((ent (2 * O.length + 2) E).map (I.coeff x)).sum := by
    intro x hx
    rw [tauL, coeff_side_large I hB (by omega) (by omega) (by omega) (coeff_oT I x), outer0 x hx,
      add_zero, ← mul_assoc, h1, front_listT I h2 h3]
  have eR : ∀ x, 2 * O.length + 2 ≤ x → I.coeff x (tauR E O) =
      matB I 0 * ((ent (2 * O.length + 2) (E.map Prod.swap)).map (I.coeff x)).sum := by
    intro x hx
    rw [tauR, coeff_side_large I hB (by omega) (by omega) (by omega) (coeff_zT I x), outer1 x hx,
      add_zero, ← mul_assoc, h1, front_listT I h2 h3, List.length_map]
  obtain ⟨⟨x, hx, _, hL, hR⟩, y, hy, _, hL', hR'⟩ := coeff_ent I (2 * O.length + 2) he
  ext i j
  refine le_antisymm ?_ ?_
  · have h4 := h.coeff_le y i j
    rwa [eL y hy, eR y hy, hL', hR'] at h4
  · have h4 := h.coeff_le x i j
    rwa [eL x hx, eR x hx, hL, hR] at h4

/-- The entry. The matrix `B₀` has a nonzero entry. -/
theorem frontB_entry (hδ : 0 < δ) (h : I.Orients J δ (tauL E O) (tauR E O)) :
    ∃ i j, matB I 0 i j ≠ 0 := by
  have hB := swapB_eq I h
  obtain ⟨i, _, hi⟩ := (h 0).2
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ v : Fin D → R, (matB I 0 *ᵥ v) i = 0 := fun v => by
    show ∑ j, matB I 0 i j * v j = 0
    exact Finset.sum_eq_zero fun j _ => by rw [hcon i j, zero_mul]
  rw [tauL, tauR, side, side, eval_listB I hB, eval_listB I hB, Pi.add_apply, Pi.add_apply, h0, h0,
    zero_add, zero_add] at hi
  simp only [List.length_cons, length_ent 2 O] at hi
  exact absurd hi (not_le_of_gt (lt_add_of_pos_right _ hδ))

end Order

/-! ## Matrices that solve the equations give an orientation -/

variable (μ : U → Matrix (Fin D) (Fin D) R) (δ : R) (j : Fin D)

/-- The matrices of the frames for given matrices of the unary symbols: the identity for `a` and `b`. -/
def solF : Frame U → Matrix (Fin D) (Fin D) R
  | .u s => μ s
  | _ => 1

theorem solI_eval_fill (α : ℕ → Fin D → R) (f : Frame U) (t : Term (sig U) ℕ) :
    (solI μ δ j).eval α (f.fill t) = solF μ f *ᵥ (solI μ δ j).eval α t := by
  have hz : (solI μ δ j).eval α (zT : Term (sig U) ℕ) = 0 := eval_zT _ α
  cases f with
  | al =>
    show (solI μ δ j).eval α (aT t zT) = (1 : Matrix (Fin D) (Fin D) R) *ᵥ _
    rw [solI_eval_aT, hz, add_zero, Matrix.one_mulVec]
  | ar =>
    show (solI μ δ j).eval α (aT zT t) = (1 : Matrix (Fin D) (Fin D) R) *ᵥ _
    rw [solI_eval_aT, hz, zero_add, Matrix.one_mulVec]
  | bl =>
    show (solI μ δ j).eval α (bT t zT) = (1 : Matrix (Fin D) (Fin D) R) *ᵥ _
    rw [solI_eval_bT, hz, add_zero, Matrix.one_mulVec]
  | br =>
    show (solI μ δ j).eval α (bT zT t) = (1 : Matrix (Fin D) (Fin D) R) *ᵥ _
    rw [solI_eval_bT, hz, zero_add, Matrix.one_mulVec]
  | u s =>
    show (∑ p : Fin 1, solMat μ (Op.u s) p *ᵥ (solI μ δ j).eval α t) + 0 = _
    rw [Fin.sum_univ_one, add_zero]
    rfl

theorem solI_eval_wordF (α : ℕ → Fin D → R) (w : List (Frame U)) (x : ℕ) :
    (solI μ δ j).eval α (wordF w x) = matW (solF μ) w *ᵥ α x := by
  induction w with
  | nil => exact (Matrix.one_mulVec _).symm
  | cons f w ih =>
    show (solI μ δ j).eval α (f.fill (wordF w x)) = _
    rw [solI_eval_fill, ih, Matrix.mulVec_mulVec]
    rfl

theorem solI_eval_wordsF (α : ℕ → Fin D → R) (ws : List (List (Frame U))) (x : ℕ) :
    ((ws.map fun w => wordF w x).map ((solI μ δ j).eval α)).sum = sumW (solF μ) ws *ᵥ α x := by
  induction ws with
  | nil => exact (Matrix.zero_mulVec _).symm
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, solI_eval_wordF, ← Matrix.add_mulVec]
    rfl

theorem solI_eval_ent (c : ℕ) (α : ℕ → Fin D → R) {es : List (Equation (Frame U))}
    (h : ∀ e ∈ es, sumW (solF μ) e.1 = sumW (solF μ) e.2) :
    ((ent c es).map ((solI μ δ j).eval α)).sum =
      ((ent c (es.map Prod.swap)).map ((solI μ δ j).eval α)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, ent, ent, List.map_append, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append, List.sum_append, solI_eval_wordsF,
      solI_eval_wordsF, solI_eval_wordsF, solI_eval_wordsF, Prod.fst_swap, Prod.snd_swap,
      List.length_map, h e List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]

theorem solI_eval_listB (α : ℕ → Fin D → R) (ts : List (Term (sig U) ℕ)) :
    (solI μ δ j).eval α (listB ts) = (ts.map ((solI μ δ j).eval α)).sum := by
  induction ts with
  | nil => exact eval_zT _ α
  | cons t ts ih =>
    show (solI μ δ j).eval α (bT t (listB ts)) = _
    rw [solI_eval_bT, ih, List.map_cons, List.sum_cons]

/-- Matrices that solve the inner and the outer equations orient the rule. -/
theorem tau_orients [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {J : Set (Fin D)} (hj : j ∈ J) {E O : List (Equation (Frame U))}
    (hE : ∀ e ∈ E, sumW (solF μ) e.1 = sumW (solF μ) e.2)
    (hO : ∀ e ∈ O, sumW (solF μ) e.1 = sumW (solF μ) e.2) :
    (solI μ δ j).Orients J δ (tauL E O) (tauR E O) := by
  intro α
  have hv : ∀ x : ℕ, (solI μ δ j).eval α (.var x : Term (sig U) ℕ) = α x := fun _ => rfl
  have ho : (solI μ δ j).eval α (oT : Term (sig U) ℕ) = Pi.single j δ := eval_oT _ α
  have hz : (solI μ δ j).eval α (zT : Term (sig U) ℕ) = 0 := eval_zT _ α
  have e1 : (solI μ δ j).eval α (tauL E O) =
      (solI μ δ j).eval α (tauR E O) + Pi.single j δ := by
    rw [tauL, tauR, side, side, solI_eval_listB, solI_eval_listB]
    simp only [List.map_cons, List.sum_cons, hv, solI_eval_bT, solI_eval_listT, ho, hz,
      List.length_map, solI_eval_ent μ δ j _ α hE, solI_eval_ent μ δ j _ α hO]
    abel
  rw [e1]
  refine ⟨fun i => ?_, j, hj, ?_⟩
  · rw [Pi.add_apply]
    exact le_add_of_nonneg_right (zero_le _)
  · rw [Pi.add_apply, Pi.single_eq_same]

end Rule

/-! ## The quadratic interpretation -/

section Quadratic

variable {U : Type}

/-- The functions of the quadratic interpretation over the natural numbers: `[o] = c`, `[z] = 0`,
`[a](x, y) = x + y`, `[b](x, y) = x y + x + y`, and the identity for each unary symbol. -/
def tquadApp (c : ℕ) : (s : Op U) → (Fin ((sig U).arity s) → ℕ) → ℕ
  | .o, _ => c
  | .z, _ => 0
  | .a, v => v (0 : Fin 2) + v (1 : Fin 2)
  | .b, v => v (0 : Fin 2) * v (1 : Fin 2) + v (0 : Fin 2) + v (1 : Fin 2)
  | .u _, v => v (0 : Fin 1)

/-- The value of a term under the quadratic interpretation. -/
def tquad (c : ℕ) (α : ℕ → ℕ) : Term (sig U) ℕ → ℕ
  | .var x => α x
  | .app s ts => tquadApp c s fun p => tquad c α (ts p)

/-- Every function of the quadratic interpretation is strictly monotone in every argument. -/
theorem tquadApp_strictMono (c : ℕ) (s : Op U) (v w : Fin ((sig U).arity s) → ℕ)
    (p : Fin ((sig U).arity s)) (hp : v p < w p) (hq : ∀ q, q ≠ p → v q = w q) :
    tquadApp c s v < tquadApp c s w := by
  cases s with
  | o => exact (show Fin 0 from p).elim0
  | z => exact (show Fin 0 from p).elim0
  | a =>
    have h : ∀ (v w : Fin 2 → ℕ) (p : Fin 2), v p < w p → (∀ q, q ≠ p → v q = w q) →
        v 0 + v 1 < w 0 + w 1 := by
      intro v w p hp hq
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
      · rw [hq 1 (by decide)]
        omega
      · rw [hq 0 (by decide)]
        omega
    exact h v w p hp hq
  | b =>
    have h : ∀ (v w : Fin 2 → ℕ) (p : Fin 2), v p < w p → (∀ q, q ≠ p → v q = w q) →
        v 0 * v 1 + v 0 + v 1 < w 0 * w 1 + w 0 + w 1 := by
      intro v w p hp hq
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
      · rw [hq 1 (by decide)]
        have := Nat.mul_le_mul_right (w 1) hp.le
        omega
      · rw [hq 0 (by decide)]
        have := Nat.mul_le_mul_left (w 0) hp.le
        omega
    exact h v w p hp hq
  | u s =>
    have h : ∀ (v w : Fin 1 → ℕ) (p : Fin 1), v p < w p → v 0 < w 0 := by
      intro v w p hp
      rwa [Subsingleton.elim p 0] at hp
    exact h v w p hp

variable (c : ℕ) (α : ℕ → ℕ)

theorem tquad_aT (s t : Term (sig U) ℕ) : tquad c α (aT s t) = tquad c α s + tquad c α t := rfl

theorem tquad_bT (s t : Term (sig U) ℕ) :
    tquad c α (bT s t) = tquad c α s * tquad c α t + tquad c α s + tquad c α t := rfl

theorem tquad_zT : tquad c α (zT : Term (sig U) ℕ) = 0 := rfl

theorem tquad_oT : tquad c α (oT : Term (sig U) ℕ) = c := rfl

theorem tquad_fill (f : Frame U) (t : Term (sig U) ℕ) : tquad c α (f.fill t) = tquad c α t := by
  cases f with
  | al => exact (tquad_aT c α t zT).trans (by rw [tquad_zT, add_zero])
  | ar => exact (tquad_aT c α zT t).trans (by rw [tquad_zT, zero_add])
  | bl => exact (tquad_bT c α t zT).trans (by rw [tquad_zT]; ring)
  | br => exact (tquad_bT c α zT t).trans (by rw [tquad_zT]; ring)
  | u s => rfl

theorem tquad_wordF (w : List (Frame U)) (x : ℕ) : tquad c α (wordF w x) = α x := by
  induction w with
  | nil => rfl
  | cons f w ih => exact (tquad_fill c α f _).trans ih

theorem tquad_words (ws : List (List (Frame U))) (x : ℕ) :
    ((ws.map fun w => wordF w x).map (tquad c α)).sum = ws.length * α x := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, tquad_wordF, List.length_cons]
    ring

theorem tquad_listT (ts : List (Term (sig U) ℕ)) :
    tquad c α (listT ts) = (ts.map (tquad c α)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show tquad c α (aT t (listT ts)) = _
    rw [tquad_aT, ih, List.map_cons, List.sum_cons]

/-- One plus the value of an outer list is the product of one plus the values of its entries. -/
theorem tquad_listB (ts : List (Term (sig U) ℕ)) :
    tquad c α (listB ts) + 1 = (ts.map fun t => tquad c α t + 1).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show tquad c α (bT t (listB ts)) + 1 = _
    rw [tquad_bT, List.map_cons, List.prod_cons, ← ih]
    ring

/-- For equations with nonempty sides the entries of the right side have at most `C` times the value of
the entries of the left side, for every `C` that is at least the number of words. -/
theorem tquad_ent (k C : ℕ) {es : List (Equation (Frame U))} (hC : size es ≤ C)
    (h : ∀ e ∈ es, e.1 ≠ [] ∧ e.2 ≠ []) :
    ((ent k (es.map Prod.swap)).map (tquad c α)).sum ≤ C * ((ent k es).map (tquad c α)).sum := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have h1 : e.1.length + e.2.length + size es ≤ C := hC
    have hne := h e List.mem_cons_self
    have p1 : 1 ≤ e.1.length := List.length_pos_iff.2 hne.1
    have p2 : 1 ≤ e.2.length := List.length_pos_iff.2 hne.2
    have ih' := ih (by omega) fun e he => h e (List.mem_cons_of_mem _ he)
    rw [List.map_cons, ent, ent, List.map_append, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append, List.sum_append, tquad_words, tquad_words,
      tquad_words, tquad_words, Prod.fst_swap, Prod.snd_swap, List.length_map, Nat.mul_add,
      Nat.mul_add]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ih'
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)

/-- Outer equations with one word on each side give the same values on both sides of the rule. -/
theorem tquad_outer (k : ℕ) {es : List (Equation (Frame U))}
    (h : ∀ e ∈ es, e.1.length = e.2.length) :
    (ent k es).map (fun t => tquad c α t + 1) =
      (ent k (es.map Prod.swap)).map fun t => tquad c α t + 1 := by
  have hw : ∀ (ws : List (List (Frame U))) (x : ℕ),
      (ws.map fun w => wordF w x).map (fun t => tquad c α t + 1) =
        List.replicate ws.length (α x + 1) := by
    intro ws x
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.map_cons, List.map_cons, ih, tquad_wordF, List.length_cons, List.replicate_succ]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, ent, ent, List.map_append, List.map_append, List.map_append, List.map_append,
      hw, hw, hw, hw, Prod.fst_swap, Prod.snd_swap, List.length_map, h e List.mem_cons_self,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

theorem prod_succ_pos {β : Type} (f : β → ℕ) (ts : List β) :
    0 < (ts.map fun t => f t + 1).prod := by
  induction ts with
  | nil => exact Nat.one_pos
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The quadratic interpretation orients the rule if every side of an inner equation is nonempty
and the two sides of each outer equation have the same number of words. -/
theorem tquad_orients {E O : List (Equation (Frame U))} (hE : ∀ e ∈ E, e.1 ≠ [] ∧ e.2 ≠ [])
    (hO : ∀ e ∈ O, e.1.length = e.2.length) :
    ∃ c : ℕ, ∀ α : ℕ → ℕ, tquad c α (tauR E O) < tquad c α (tauL E O) := by
  refine ⟨size E + 1, fun α => ?_⟩
  have hi := tquad_ent (size E + 1) α (2 * O.length + 2) (size E) le_rfl hE
  have hp : 0 < ((ent 2 O).map fun t => tquad (size E + 1) α t + 1).prod :=
    prod_succ_pos (tquad (size E + 1) α) (ent 2 O)
  have eL : tquad (size E + 1) α (tauL E O) + 1 = (α 0 + 1) * ((α 1 + 1) *
      (((size E + 1) * ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum + (size E + 1) +
        ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum + 1) *
        ((ent 2 O).map fun t => tquad (size E + 1) α t + 1).prod)) := by
    rw [tauL, side, tquad_listB, List.map_cons, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, List.prod_cons, tquad_bT, tquad_oT, tquad_listT]
    rfl
  have eR : tquad (size E + 1) α (tauR E O) + 1 = (α 0 + 1) * ((α 1 + 1) *
      ((((ent (2 * O.length + 2) (E.map Prod.swap)).map (tquad (size E + 1) α)).sum + 1) *
        ((ent 2 O).map fun t => tquad (size E + 1) α t + 1).prod)) := by
    rw [tauR, side, tquad_listB, List.map_cons, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, List.prod_cons, tquad_bT, tquad_zT, tquad_listT, List.length_map,
      ← tquad_outer (size E + 1) α 2 hO, zero_mul, zero_add, zero_add]
    show (α 1 + 1) * ((α 0 + 1) * _) = _
    ring
  have key : ((ent (2 * O.length + 2) (E.map Prod.swap)).map (tquad (size E + 1) α)).sum + 1 <
      (size E + 1) * ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum + (size E + 1) +
        ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum + 1 := by
    have h2 : (size E + 1) * ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum =
        size E * ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum +
          ((ent (2 * O.length + 2) E).map (tquad (size E + 1) α)).sum := by ring
    omega
  have h3 : tquad (size E + 1) α (tauR E O) + 1 < tquad (size E + 1) α (tauL E O) + 1 := by
    rw [eL, eR]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right key hp) (Nat.succ_pos _)) (Nat.succ_pos _)
  omega

end Quadratic

/-! ## The rule with natural numbers as names -/

section Names

/-- The inner equations: the unary symbol `s` of an equation has the name `2 s`. -/
def innerE (E : List (Equation ℕ)) : List (Equation (Frame ℕ)) :=
  E.map (mapE fun s => Frame.u (2 * s))

/-- The outer equation of a unary symbol `s`: `b(s(t), z)` and `s'(b(t, z))`, with the name `2 s + 1` for
`s'`. -/
def shiftE (s : ℕ) : Equation (Frame ℕ) := ([[.bl, .u (2 * s)]], [[.u (2 * s + 1), .bl]])

/-- The four outer equations of the binary symbols: each of `b(t, z)`, `b(z, t)`, `a(t, z)`, `a(z, t)`
against `t`. -/
def frameE : List (Equation (Frame ℕ)) :=
  [([[.bl]], [[]]), ([[.br]], [[]]), ([[.al]], [[]]), ([[.ar]], [[]])]

/-- The outer equations for a list of unary symbols. -/
def outerE (ss : List ℕ) : List (Equation (Frame ℕ)) := ss.map shiftE ++ frameE

/-- The left side of the rule of the equations `E` with the closed symbols `ss`. -/
def ruleTL (ss : List ℕ) (E : List (Equation ℕ)) : Term (sig ℕ) ℕ := tauL (innerE E) (outerE ss)

/-- The right side of the rule of the equations `E` with the closed symbols `ss`. -/
def ruleTR (ss : List ℕ) (E : List (Equation ℕ)) : Term (sig ℕ) ℕ := tauR (innerE E) (outerE ss)

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] {D : ℕ} {J : Set (Fin D)} {δ : R}

/-- An orientation of the rule in any dimension gives a matrix `F` with a nonzero entry and
`F F = F`. Each closed symbol keeps the row space of `F`, and each equation holds behind `F`. -/
theorem front_of_orients [Archimedean R] (hδ : 0 < δ) {ss : List ℕ} {E : List (Equation ℕ)}
    {I : Interpretation R (sig ℕ) D} (h : I.Orients J δ (ruleTL ss E) (ruleTR ss E)) :
    ∃ F : Matrix (Fin D) (Fin D) R, (∃ i j, F i j ≠ 0) ∧ F * F = F ∧
      (∀ s ∈ ss, F * matU I (2 * s) * F = F * matU I (2 * s)) ∧
        ∀ e ∈ E, F * sumW (fun s => matU I (2 * s)) e.1 = F * sumW (fun s => matU I (2 * s)) e.2 := by
  have mem4 : ∀ e ∈ frameE, e ∈ outerE ss := fun e he => List.mem_append_right _ he
  have one : ∀ f : Frame ℕ, sumW (matF I) [[f]] = matF I f := fun f => by
    simp [sumW, matW]
  have nil : sumW (matF I) [[]] = 1 := by simp [sumW, matW]
  have hB0 : matB I 0 * matB I 0 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.bl]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hB1 : matB I 0 * matB I 1 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.br]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hA0 : matB I 0 * matA I 0 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.al]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  have hA1 : matB I 0 * matA I 1 = matB I 0 := by
    have h1 := outer_eq I h (mem4 ([[.ar]], [[]]) (by simp [frameE]))
    rwa [one, nil, mul_one] at h1
  refine ⟨matB I 0, frontB_entry I hδ h, hB0, fun s hs => ?_, fun e he => ?_⟩
  · have h1 := outer_eq I h (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩) :
      shiftE s ∈ outerE ss)
    have e1 : sumW (matF I) (shiftE s).1 = matB I 0 * matU I (2 * s) := by
      simp [sumW, matW, shiftE, matF]
    have e2 : sumW (matF I) (shiftE s).2 = matU I (2 * s + 1) * matB I 0 := by
      simp [sumW, matW, shiftE, matF]
    rw [e1, e2, ← mul_assoc, hB0] at h1
    rw [h1, mul_assoc, mul_assoc, hB0]
  · have h1 := inner_eq I h hB1 hA0 hA1 (List.mem_map.2 ⟨e, he, rfl⟩ :
      mapE (fun s => Frame.u (2 * s)) e ∈ innerE E)
    rwa [show (mapE (fun s => Frame.u (2 * s)) e).1 = e.1.map (List.map fun s => Frame.u (2 * s))
      from rfl, show (mapE (fun s => Frame.u (2 * s)) e).2 =
        e.2.map (List.map fun s => Frame.u (2 * s)) from rfl, sumW_map, sumW_map] at h1

/-- Matrices that solve the equations give an orientation of the rule, and the orientation is
monotone if the matrices are. -/
theorem tau_orients_of_solution {j : Fin D} (hj : j ∈ J) (δ : R) (ss : List ℕ)
    {E : List (Equation ℕ)} {μ : ℕ → Matrix (Fin D) (Fin D) R}
    (h : ∀ e ∈ E, sumW μ e.1 = sumW μ e.2) :
    (solI (fun n => μ (n / 2)) δ j).Orients J δ (ruleTL ss E) (ruleTR ss E) ∧
      ((∀ s, ∀ i ∈ J, ∃ q ∈ J, 1 ≤ μ s q i) → (solI (fun n => μ (n / 2)) δ j).IsMonotone J) := by
  refine ⟨tau_orients _ δ j hj ?_ ?_, fun hm => solI_monotone _ δ j fun s => hm (s / 2)⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    show sumW _ (e'.1.map (List.map fun s => Frame.u (2 * s))) =
      sumW _ (e'.2.map (List.map fun s => Frame.u (2 * s)))
    have hcomp : (solF (fun n => μ (n / 2)) ∘ fun s : ℕ => Frame.u (2 * s)) = μ := by
      funext s
      show μ (2 * s / 2) = μ s
      rw [Nat.mul_div_cancel_left s (by omega)]
    rw [sumW_map, sumW_map, hcomp]
    exact h e' he'
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 he
      have h1 : 2 * s / 2 = s := by omega
      have h2 : (2 * s + 1) / 2 = s := by omega
      simp [sumW, matW, shiftE, solF, h1, h2]
    · simp only [frameE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [sumW, matW, solF]

/-- The quadratic interpretation orients the rule of every list of equations with nonempty
sides. -/
theorem ruleT_quad (ss : List ℕ) {E : List (Equation ℕ)} (h : ∀ e ∈ E, e.1 ≠ [] ∧ e.2 ≠ []) :
    ∃ c : ℕ, ∀ α : ℕ → ℕ, tquad c α (ruleTR ss E) < tquad c α (ruleTL ss E) := by
  refine tquad_orients ?_ ?_
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨fun h1 => (h e' he').1 (List.map_eq_nil_iff.1 h1),
      fun h1 => (h e' he').2 (List.map_eq_nil_iff.1 h1)⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 he
      rfl
    · simp only [frameE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> rfl

/-! ## A fixed dimension -/

variable [Archimedean R] {K : Type*} [Field K] {κ : Type}

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
theorem value_succ (m : κ → R) (L : List (List κ)) : value m ([] :: L) = 1 + value m L := rfl

/-- An orientation gives a solution. -/
theorem tau_solution (φ : R →+* K) (hφ : Function.Injective φ) (hδ : 0 < δ) {P Q : List (List κ)}
    (nm : Nm D κ → ℕ) {I : Interpretation R (sig ℕ) D}
    (h : I.Orients J δ (ruleTL [] (quadEqs D nm P Q)) (ruleTR [] (quadEqs D nm P Q))) :
    (∃ m : κ → R, value m P = value m Q) ∧
      (J.Nonempty → I.IsMonotone J → ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q) := by
  obtain ⟨F, ⟨r, s, hrs⟩, _, _, hE⟩ := front_of_orients hδ h
  have heq : ∀ e ∈ eqs D ([] :: P) ([] :: Q),
      F * sumW (matU I ∘ fun k => 2 * nm k) e.1 = F * sumW (matU I ∘ fun k => 2 * nm k) e.2 := by
    intro e he
    have h1 := hE (mapE nm e) (List.mem_map.2 ⟨e, he, rfl⟩)
    rwa [show (mapE nm e).1 = e.1.map (List.map nm) from rfl,
      show (mapE nm e).2 = e.2.map (List.map nm) from rfl, sumW_map, sumW_map] at h1
  obtain ⟨hsc, hval⟩ := solution_of_matrices φ hφ hrs heq
  refine ⟨⟨fun k => (matU I ∘ fun k => 2 * nm k) (.inr k) r r, ?_⟩, fun hJ hm => ?_⟩
  · rw [value_succ, value_succ] at hval
    exact add_left_cancel hval
  · obtain ⟨m, h1, h2⟩ := positive_solution (nm := fun k => 2 * nm k) hJ hm hsc hval
    rw [value_succ, value_succ] at h2
    exact ⟨m, h1, add_left_cancel h2⟩

omit [Archimedean R] in
/-- A solution gives an orientation. -/
theorem tau_of_solution (hJ : J.Nonempty) (δ : R) {P Q : List (List κ)} {nm : Nm D κ → ℕ}
    (hnm : Function.Injective nm) {m : κ → R} (h : value m P = value m Q) :
    ∃ I : Interpretation R (sig ℕ) D,
      I.Orients J δ (ruleTL [] (quadEqs D nm P Q)) (ruleTR [] (quadEqs D nm P Q)) ∧
        ((∀ k, 1 ≤ m k) → I.IsMonotone J) := by
  obtain ⟨j, hj⟩ := hJ
  have h' : value m ([] :: P) = value m ([] :: Q) := by rw [value_succ, value_succ, h]
  obtain ⟨h1, h2⟩ := tau_orients_of_solution hj δ [] (extend_eqs hnm h')
  exact ⟨_, h1, fun hm => h2 (extend_monotone hnm hm)⟩

/-- Weakly monotone. For every dimension `D`, every nonempty `J` and every `δ > 0`, the quadratic
interpretation orients the rule of `P` and `Q`, and a matrix interpretation of dimension `D` over `R`
orients it if and only if `P = Q` has a solution in `R`. -/
theorem tau_fixed_iff (φ : R →+* K) (hφ : Function.Injective φ) (hJ : J.Nonempty) (hδ : 0 < δ)
    (P Q : List (List κ)) {nm : Nm D κ → ℕ} (hnm : Function.Injective nm) :
    (∃ c : ℕ, ∀ α : ℕ → ℕ, tquad c α (ruleTR [] (quadEqs D nm P Q)) <
      tquad c α (ruleTL [] (quadEqs D nm P Q))) ∧
    ((∃ I : Interpretation R (sig ℕ) D,
      I.Orients J δ (ruleTL [] (quadEqs D nm P Q)) (ruleTR [] (quadEqs D nm P Q))) ↔
        ∃ m : κ → R, value m P = value m Q) :=
  ⟨ruleT_quad [] (quadEqs_nonempty (Fin.pos hJ.choose) nm P Q),
    fun ⟨_, h⟩ => (tau_solution φ hφ hδ nm h).1, fun ⟨_, h⟩ =>
      let ⟨I, h1, _⟩ := tau_of_solution hJ δ hnm h
      ⟨I, h1⟩⟩

/-- Monotone. The same for monotone matrix interpretations and solutions with every unknown at
least one. -/
theorem tau_fixed_monotone_iff (φ : R →+* K) (hφ : Function.Injective φ) (hJ : J.Nonempty)
    (hδ : 0 < δ) (P Q : List (List κ)) {nm : Nm D κ → ℕ} (hnm : Function.Injective nm) :
    (∃ I : Interpretation R (sig ℕ) D, I.IsMonotone J ∧
      I.Orients J δ (ruleTL [] (quadEqs D nm P Q)) (ruleTR [] (quadEqs D nm P Q))) ↔
        ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q :=
  ⟨fun ⟨_, hm, h⟩ => (tau_solution φ hφ hδ nm h).2 hJ hm, fun ⟨_, hm, h⟩ =>
    let ⟨I, h1, h2⟩ := tau_of_solution hJ δ hnm h
    ⟨I, h2 hm, h1⟩⟩

end Names

end ObservationBoundary.Meta.MatrixTermination
