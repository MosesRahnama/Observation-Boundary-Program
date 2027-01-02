/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.FixedDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false

/-!
# Rules with a quadratic interpretation and matrix interpretations of a fixed dimension

The rule of this file has the root symbol `b` and the form `b(o, L) → b(z, L')`. The quadratic
interpretation `[b](x, y) = (x + 1)(y + 1)`, `[a](x, y) = x + y` over the natural numbers orients it for
all polynomials, so the rule always terminates. A monotone matrix interpretation of dimension `D`
orients it if and only if `P = Q` has a solution with every unknown at least one. The lists `L` and `L'`
start with `D + 1` variables in two cyclic orders. By the theorem of Cayley and Hamilton every entry of
the lists then has the same matrix in front.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The rule -/

section Rule

variable {U : Type}

/-- The variables `k, …, k + n - 1`. -/
def varsT (k n : ℕ) : List (Term (sig U) ℕ) := (List.range' k n).map .var

/-- The left side `b(o, L)`. -/
def quadL (D : ℕ) (es : List (Equation U)) : Term (sig U) ℕ :=
  bT oT (listT (varsT 0 (D + 1) ++ itemsL (D + 1) es))

/-- The right side `b(z, L')`. -/
def quadR (D : ℕ) (es : List (Equation U)) : Term (sig U) ℕ :=
  bT zT (listT (varsT 1 D ++ .var 0 :: itemsR (D + 1) es))

variable {R : Type*} [CommSemiring R] {D : ℕ} (I : Interpretation R (sig U) D)

/-- A variable below `k` behind the variables `k, …, k + n - 1`. -/
theorem coeff_vars_lt {x k : ℕ} (hx : x < k) (n : ℕ) (ts : List (Term (sig U) ℕ)) :
    I.coeff x (listT (varsT k n ++ ts)) = matA I 1 ^ n * I.coeff x (listT ts) := by
  induction n generalizing k with
  | zero => exact ((congrArg (· * I.coeff x (listT ts)) (pow_zero (matA I 1))).trans (one_mul _)).symm
  | succ n ih =>
    have h1 : I.coeff x (listT (varsT k (n + 1) ++ ts)) =
        matA I 0 * I.coeff x (.var k) + matA I 1 * I.coeff x (listT (varsT (k + 1) n ++ ts)) :=
      coeff_aT I x (.var k) _
    rw [h1, coeff_var, if_neg (by omega), mul_zero, zero_add, ih (by omega), pow_succ', mul_assoc]

/-- The variable `k + i` in a list that starts with the variables `k, …, k + n - 1`. -/
theorem coeff_vars_mem (k n i : ℕ) (hi : i < n) (ts : List (Term (sig U) ℕ)) :
    I.coeff (k + i) (listT (varsT k n ++ ts)) =
      matA I 1 ^ i * matA I 0 + matA I 1 ^ n * I.coeff (k + i) (listT ts) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    have h1 : I.coeff (k + i) (listT (varsT k (n + 1) ++ ts)) = matA I 0 * I.coeff (k + i) (.var k) +
        matA I 1 * I.coeff (k + i) (listT (varsT (k + 1) n ++ ts)) :=
      coeff_aT I (k + i) (.var k) _
    rw [h1, coeff_var]
    cases i with
    | zero =>
      rw [if_pos (by omega), coeff_vars_lt I (by omega), mul_one, pow_zero, one_mul, pow_succ',
        mul_assoc]
    | succ i =>
      have h2 := ih (k + 1) i (by omega)
      rw [show k + 1 + i = k + (i + 1) by omega] at h2
      rw [if_neg (by omega), mul_zero, zero_add, h2, mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc,
        ← pow_succ']

theorem coeff_varsT_new {x k n : ℕ} (hx : k + n ≤ x) :
    ((varsT k n : List (Term (sig U) ℕ)).map (I.coeff x)).sum = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    show I.coeff x (.var k) + ((varsT (k + 1) n).map (I.coeff x)).sum = 0
    rw [coeff_var, if_neg (by omega), ih (by omega), add_zero]

/-- The matrix in front of the entry `p` of the list. -/
def front (p : ℕ) : Matrix (Fin D) (Fin D) R := matB I 1 * (matA I 1 ^ p * matA I 0)

theorem coeff_quadL_low {x : ℕ} (hx : x < D + 1) (es : List (Equation U)) :
    I.coeff x (quadL D es) = front I x := by
  have h1 := coeff_vars_mem I 0 (D + 1) x hx (itemsL (D + 1) es)
  rw [Nat.zero_add, coeff_listT_old I (coeff_itemsL_old I hx es), mul_zero, add_zero] at h1
  rw [quadL, coeff_bT, coeff_oT, h1, mul_zero, zero_add]
  rfl

theorem coeff_quadR_zero (es : List (Equation U)) : I.coeff 0 (quadR D es) = front I D := by
  rw [quadR, coeff_bT, coeff_zT, coeff_vars_lt I (by omega), mul_zero, zero_add]
  show matB I 1 * (matA I 1 ^ D * I.coeff 0 (aT (.var 0) (listT (itemsR (D + 1) es)))) = _
  rw [coeff_aT, coeff_var, if_pos rfl, coeff_listT_old I (coeff_itemsR_old I (by omega) es), mul_one,
    mul_zero, add_zero]
  rfl

theorem coeff_quadR_low {x : ℕ} (hx : x + 1 < D + 1) (es : List (Equation U)) :
    I.coeff (x + 1) (quadR D es) = front I x := by
  have h : I.coeff (x + 1) (listT (.var 0 :: itemsR (D + 1) es)) = 0 := by
    refine coeff_listT_old I fun t ht => ?_
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [coeff_var, if_neg (by omega)]
    · exact coeff_itemsR_old I hx es t ht
  have h1 := coeff_vars_mem I 1 D x (by omega) (.var 0 :: itemsR (D + 1) es)
  rw [Nat.add_comm 1 x, h, mul_zero, add_zero] at h1
  rw [quadR, coeff_bT, coeff_zT, h1, mul_zero, zero_add]
  rfl

/-- A list behind `B₁ A₁ᵖ`, for a front matrix that is the same at every position. -/
theorem coeff_front (h : ∀ p, front I p = front I 0) (x : ℕ) (ts : List (Term (sig U) ℕ)) (p : ℕ) :
    matB I 1 * (matA I 1 ^ p * I.coeff x (listT ts)) =
      front I 0 * (ts.map (I.coeff x)).sum := by
  induction ts generalizing p with
  | nil =>
    show matB I 1 * (matA I 1 ^ p * I.coeff x zT) = front I 0 * 0
    rw [coeff_zT, mul_zero, mul_zero, mul_zero]
  | cons t ts ih =>
    show matB I 1 * (matA I 1 ^ p * I.coeff x (aT t (listT ts))) = _
    rw [coeff_aT, List.map_cons, List.sum_cons, mul_add, mul_add, mul_add, ← ih (p + 1), ← h p, front,
      pow_succ]
    simp only [mul_assoc]

theorem coeff_quadL_high (h : ∀ p, front I p = front I 0) {x : ℕ} (hx : D + 1 ≤ x)
    (es : List (Equation U)) :
    I.coeff x (quadL D es) = front I 0 * ((itemsL (D + 1) es).map (I.coeff x)).sum := by
  have h1 := coeff_front I h x (varsT 0 (D + 1) ++ itemsL (D + 1) es) 0
  rw [pow_zero, one_mul] at h1
  rw [quadL, coeff_bT, coeff_oT, mul_zero, zero_add, h1, List.map_append, List.sum_append,
    coeff_varsT_new I (by omega), zero_add]

theorem coeff_quadR_high (h : ∀ p, front I p = front I 0) {x : ℕ} (hx : D + 1 ≤ x)
    (es : List (Equation U)) :
    I.coeff x (quadR D es) = front I 0 * ((itemsR (D + 1) es).map (I.coeff x)).sum := by
  have h1 := coeff_front I h x (varsT 1 D ++ .var 0 :: itemsR (D + 1) es) 0
  rw [pow_zero, one_mul] at h1
  rw [quadR, coeff_bT, coeff_zT, mul_zero, zero_add, h1, List.map_append, List.sum_append,
    coeff_varsT_new I (by omega), zero_add, List.map_cons, List.sum_cons, coeff_var,
    if_neg (by omega), zero_add]

end Rule

/-! ## The theorem of Cayley and Hamilton -/

/-- Products with the first `D` powers that vanish make the products with all powers vanish. -/
theorem mul_pow_eq_zero {K : Type*} [Field K] {D : ℕ} (hD : 0 < D)
    {X M Y : Matrix (Fin D) (Fin D) K} (h : ∀ i < D, X * (M ^ i * Y) = 0) (k : ℕ) :
    X * (M ^ k * Y) = 0 := by
  have hdim : M.charpoly.natDegree = D := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : M.charpoly ≠ 1 := fun h1 => by
    rw [h1, Polynomial.natDegree_one] at hdim
    omega
  have hdeg : (Polynomial.X ^ k %ₘ M.charpoly).natDegree < D := by
    have h1 := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) M.charpoly_monic hne
    rwa [hdim] at h1
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, h i (Finset.mem_range.1 hi), smul_zero]

/-! ## An orientation gives a solution -/

section Main

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K] {D : ℕ} {κ U : Type}

/-- The cyclic order of `D + 1` variables gives one matrix in front of every entry. -/
theorem front_eq (φ : R →+* K) (hφ : Function.Injective φ) (hD : 0 < D) {J : Set (Fin D)} {δ : R}
    {I : Interpretation R (sig U) D} {es : List (Equation U)}
    (h : I.Orients J δ (quadL D es) (quadR D es)) (p : ℕ) : front I p = front I 0 := by
  have step : ∀ q, q + 1 < D + 1 → ∀ i j, front I q i j ≤ front I (q + 1) i j := by
    intro q hq i j
    have h1 := h.coeff_le (q + 1) i j
    rwa [coeff_quadL_low I hq, coeff_quadR_low I hq] at h1
  have back : ∀ i j, front I D i j ≤ front I 0 i j := by
    intro i j
    have h1 := h.coeff_le 0 i j
    rwa [coeff_quadL_low I (by omega), coeff_quadR_zero] at h1
  have up : ∀ q, q < D + 1 → ∀ i j, front I 0 i j ≤ front I q i j := by
    intro q
    induction q with
    | zero => exact fun _ i j => le_refl _
    | succ q ih => exact fun hq i j => (ih (by omega) i j).trans (step q hq i j)
  have down : ∀ n q, q + n = D → ∀ i j, front I q i j ≤ front I D i j := by
    intro n
    induction n with
    | zero =>
      intro q hq i j
      rw [show q = D by omega]
    | succ n ih =>
      exact fun q hq i j => (step q (by omega) i j).trans (ih (q + 1) (by omega) i j)
  have low : ∀ q, q < D + 1 → front I q = front I 0 := by
    intro q hq
    ext i j
    exact le_antisymm ((down (D - q) q (by omega) i j).trans (back i j)) (up q hq i j)
  let T : Matrix (Fin D) (Fin D) R →+* Matrix (Fin D) (Fin D) K := φ.mapMatrix
  have hT : Function.Injective T := by
    intro M N hMN
    ext i j
    exact hφ (congrFun (congrFun hMN i) j)
  have hf : ∀ q, T (front I (q + 1)) - T (front I q) =
      T (matB I 1) * (T (matA I 1) ^ q * ((T (matA I 1) - 1) * T (matA I 0))) := by
    intro q
    rw [front, front, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ]
    noncomm_ring
  have hz := mul_pow_eq_zero (K := K) hD (X := T (matB I 1)) (M := T (matA I 1))
    (Y := (T (matA I 1) - 1) * T (matA I 0)) fun q hq => by
      rw [← hf, low (q + 1) (by omega), low q (by omega), sub_self]
  induction p with
  | zero => rfl
  | succ p ih =>
    refine (hT ?_).trans ih
    exact sub_eq_zero.1 ((hf p).trans (hz p))

/-- Each equation holds behind the front matrix. -/
theorem equations_of_quad (φ : R →+* K) (hφ : Function.Injective φ) (hD : 0 < D) {J : Set (Fin D)}
    {δ : R} {I : Interpretation R (sig U) D} {es : List (Equation U)}
    (h : I.Orients J δ (quadL D es) (quadR D es)) {e : Equation U} (he : e ∈ es) :
    front I 0 * sumW (matU I) e.1 = front I 0 * sumW (matU I) e.2 := by
  have hf := front_eq φ hφ hD h
  obtain ⟨⟨x, hx, _, hL, hR⟩, y, hy, _, hL', hR'⟩ := coeff_items I (D + 1) he
  ext i j
  refine le_antisymm ?_ ?_
  · have h1 := h.coeff_le y i j
    rwa [coeff_quadL_high I hf hy, coeff_quadR_high I hf hy, hL', hR'] at h1
  · have h1 := h.coeff_le x i j
    rwa [coeff_quadL_high I hf hx, coeff_quadR_high I hf hx, hL, hR] at h1

omit [Archimedean R] in
/-- The front matrix of a monotone interpretation has a nonzero entry. -/
theorem front_entry {J : Set (Fin D)} (hJ : J.Nonempty) {I : Interpretation R (sig U) D}
    (hm : I.IsMonotone J) : ∃ i j, front I 0 i j ≠ 0 := by
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨j, hj, h1⟩ := hm Op.a (show Fin ((sig U).arity Op.a) from (0 : Fin 2)) i hi
  obtain ⟨k, _, h2⟩ := hm Op.b (show Fin ((sig U).arity Op.b) from (1 : Fin 2)) j hj
  refine ⟨k, i, fun h0 => ?_⟩
  have h3 : 1 ≤ front I 0 k i := by
    rw [front, pow_zero, one_mul, Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun q => matB I 1 k q * matA I 0 q i)
      (fun q _ => zero_le _) (Finset.mem_univ j))
    have h4 : 1 * 1 ≤ matB I 1 k j * matA I 0 j i :=
      mul_le_mul h2 h1 zero_le_one (zero_le _)
    rwa [one_mul] at h4
  rw [h0] at h3
  exact absurd h3 (not_le_of_gt zero_lt_one)

/-- A monotone orientation of the rule gives a solution with every unknown at least one. -/
theorem solution_of_quad (φ : R →+* K) (hφ : Function.Injective φ) {J : Set (Fin D)}
    (hJ : J.Nonempty) {δ : R} {P Q : List (List κ)} (nm : Nm D κ → U)
    {I : Interpretation R (sig U) D} (hm : I.IsMonotone J)
    (h : I.Orients J δ (quadL D ((eqs D P Q).map (mapE nm)))
      (quadR D ((eqs D P Q).map (mapE nm)))) :
    ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q := by
  have hD : 0 < D := Fin.pos hJ.choose
  obtain ⟨r, s, hrs⟩ := front_entry hJ hm
  have heq : ∀ e ∈ eqs D P Q,
      front I 0 * sumW (matU I ∘ nm) e.1 = front I 0 * sumW (matU I ∘ nm) e.2 := by
    intro e he
    have h1 := equations_of_quad φ hφ hD h (List.mem_map.2 ⟨e, he, rfl⟩ : mapE nm e ∈ _)
    rwa [show (mapE nm e).1 = e.1.map (List.map nm) from rfl,
      show (mapE nm e).2 = e.2.map (List.map nm) from rfl, sumW_map, sumW_map] at h1
  obtain ⟨hsc, hval⟩ := solution_of_matrices φ hφ hrs heq
  exact positive_solution hJ hm hsc hval

/-! ## A solution gives an orientation -/

omit [Archimedean R] in
/-- A solution with every unknown at least one gives a monotone orientation. -/
theorem quad_of_solution {J : Set (Fin D)} (hJ : J.Nonempty) (δ : R) {P Q : List (List κ)}
    {nm : Nm D κ → U} (hnm : Function.Injective nm) {m : κ → R} (hm : ∀ k, 1 ≤ m k)
    (h : value m P = value m Q) :
    ∃ I : Interpretation R (sig U) D, I.IsMonotone J ∧
      I.Orients J δ (quadL D ((eqs D P Q).map (mapE nm)))
        (quadR D ((eqs D P Q).map (mapE nm))) := by
  obtain ⟨j, hj⟩ := hJ
  let μ : U → Matrix (Fin D) (Fin D) R := Function.extend nm (solMu D m) 1
  have hes : ∀ e ∈ (eqs D P Q).map (mapE nm), sumW μ e.1 = sumW μ e.2 := extend_eqs hnm h
  refine ⟨solI μ δ j, solI_monotone μ δ j (extend_monotone hnm hm), fun α => ?_⟩
  have hv : ∀ x : ℕ, (solI μ δ j).eval α (.var x : Term (sig U) ℕ) = α x := fun _ => rfl
  have ho : (solI μ δ j).eval α (oT : Term (sig U) ℕ) = Pi.single j δ := eval_oT _ α
  have hz : (solI μ δ j).eval α (zT : Term (sig U) ℕ) = 0 := eval_zT _ α
  have hvars : (varsT 0 (D + 1) : List (Term (sig U) ℕ)) = .var 0 :: varsT 1 D := rfl
  have e1 : (solI μ δ j).eval α (quadL D ((eqs D P Q).map (mapE nm))) =
      (solI μ δ j).eval α (quadR D ((eqs D P Q).map (mapE nm))) + Pi.single j δ := by
    rw [quadL, quadR, solI_eval_bT, solI_eval_bT, solI_eval_listT, solI_eval_listT, hvars]
    simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append, hv,
      ho, hz, solI_eval_items μ δ j (D + 1) α hes]
    abel
  rw [e1]
  refine ⟨fun i => ?_, j, hj, ?_⟩
  · rw [Pi.add_apply]
    exact le_add_of_nonneg_right (zero_le _)
  · rw [Pi.add_apply, Pi.single_eq_same]

end Main

/-! ## The quadratic interpretation -/

section Quadratic

variable {U : Type}

/-- The functions of the quadratic interpretation over the natural numbers: `[o] = c`, `[z] = 0`,
`[a](x, y) = x + y`, `[b](x, y) = (x + 1)(y + 1)`, and the identity for each unary symbol. -/
def quadApp (c : ℕ) : (s : Op U) → (Fin ((sig U).arity s) → ℕ) → ℕ
  | .o, _ => c
  | .z, _ => 0
  | .a, v => v (0 : Fin 2) + v (1 : Fin 2)
  | .b, v => (v (0 : Fin 2) + 1) * (v (1 : Fin 2) + 1)
  | .u _, v => v (0 : Fin 1)

/-- The value of a term under the quadratic interpretation. -/
def quad (c : ℕ) (α : ℕ → ℕ) : Term (sig U) ℕ → ℕ
  | .var x => α x
  | .app s ts => quadApp c s fun p => quad c α (ts p)

/-- Every function of the quadratic interpretation is strictly monotone in every argument. -/
theorem quadApp_strictMono (c : ℕ) (s : Op U) (v w : Fin ((sig U).arity s) → ℕ)
    (p : Fin ((sig U).arity s)) (hp : v p < w p) (hq : ∀ q, q ≠ p → v q = w q) :
    quadApp c s v < quadApp c s w := by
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
        (v 0 + 1) * (v 1 + 1) < (w 0 + 1) * (w 1 + 1) := by
      intro v w p hp hq
      rcases Fin.exists_fin_two.1 ⟨p, rfl⟩ with rfl | rfl
      · rw [hq 1 (by decide)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      · rw [hq 0 (by decide)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact h v w p hp hq
  | u s =>
    have h : ∀ (v w : Fin 1 → ℕ) (p : Fin 1), v p < w p → v 0 < w 0 := by
      intro v w p hp
      rwa [Subsingleton.elim p 0] at hp
    exact h v w p hp

variable (c : ℕ) (α : ℕ → ℕ)

theorem quad_listT (ts : List (Term (sig U) ℕ)) :
    quad c α (listT ts) = (ts.map (quad c α)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show quad c α t + quad c α (listT ts) = _
    rw [ih, List.map_cons, List.sum_cons]

theorem quad_wordT (w : List U) (x : ℕ) : quad c α (wordT w x) = α x := by
  induction w with
  | nil => rfl
  | cons s w ih => exact ih

theorem quad_words (ws : List (List U)) (x : ℕ) :
    ((ws.map fun w => wordT w x).map (quad c α)).sum = ws.length * α x := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, quad_wordT, List.length_cons]
    ring

/-- The number of words in a list of equations. -/
def size : List (Equation U) → ℕ
  | [] => 0
  | e :: es => e.1.length + e.2.length + size es

/-- For equations with nonempty sides the entries of the right side have at most `C` times the value of the
entries of the left side, for every `C` that is at least the number of words. -/
theorem quad_items (k C : ℕ) {es : List (Equation U)} (hC : size es ≤ C)
    (h : ∀ e ∈ es, e.1 ≠ [] ∧ e.2 ≠ []) :
    ((itemsR k es).map (quad c α)).sum ≤ C * ((itemsL k es).map (quad c α)).sum := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have h1 : e.1.length + e.2.length + size es ≤ C := hC
    have hne := h e List.mem_cons_self
    have p1 : 1 ≤ e.1.length := List.length_pos_iff.2 hne.1
    have p2 : 1 ≤ e.2.length := List.length_pos_iff.2 hne.2
    have ih' := ih (by omega) fun e he => h e (List.mem_cons_of_mem _ he)
    rw [itemsL, itemsR, List.map_append, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append, List.sum_append, quad_words, quad_words,
      quad_words, quad_words, Nat.mul_add, Nat.mul_add]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ih'
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)

/-- First part. The quadratic interpretation orients the rule of every list of equations with
nonempty sides. -/
theorem quad_orients (D : ℕ) {es : List (Equation U)} (h : ∀ e ∈ es, e.1 ≠ [] ∧ e.2 ≠ []) :
    ∃ c : ℕ, ∀ α : ℕ → ℕ, quad c α (quadR D es) < quad c α (quadL D es) := by
  refine ⟨size es + 1, fun α => ?_⟩
  have hvars : (varsT 0 (D + 1) : List (Term (sig U) ℕ)) = .var 0 :: varsT 1 D := rfl
  have hi := quad_items (size es + 1) α (D + 1) (size es + 1) (Nat.le_succ _) h
  have eL : quad (size es + 1) α (quadL D es) = (size es + 1 + 1) *
      (α 0 + ((varsT 1 D : List (Term (sig U) ℕ)).map (quad (size es + 1) α)).sum +
        ((itemsL (D + 1) es).map (quad (size es + 1) α)).sum + 1) := by
    show (size es + 1 + 1) * (quad (size es + 1) α (listT (varsT 0 (D + 1) ++ itemsL (D + 1) es)) + 1) = _
    rw [quad_listT, hvars, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rfl
  have eR : quad (size es + 1) α (quadR D es) =
      α 0 + ((varsT 1 D : List (Term (sig U) ℕ)).map (quad (size es + 1) α)).sum +
        ((itemsR (D + 1) es).map (quad (size es + 1) α)).sum + 1 := by
    show (0 + 1) * (quad (size es + 1) α (listT (varsT 1 D ++ .var 0 :: itemsR (D + 1) es)) + 1) = _
    rw [quad_listT, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      show quad (size es + 1) α (.var 0 : Term (sig U) ℕ) = α 0 from rfl]
    ring
  rw [eL, eR]
  nlinarith [Nat.zero_le (size es), Nat.zero_le (α 0),
    Nat.zero_le (((varsT 1 D : List (Term (sig U) ℕ)).map (quad (size es + 1) α)).sum),
    Nat.zero_le (((itemsL (D + 1) es).map (quad (size es + 1) α)).sum),
    Nat.zero_le ((size es + 1) *
      (α 0 + ((varsT 1 D : List (Term (sig U) ℕ)).map (quad (size es + 1) α)).sum))]

end Quadratic

/-! ## The equivalence -/

section Equivalence

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K] {D : ℕ} {κ U : Type}

/-- The equations of `P + 1` and `Q + 1`. Both sides of each equation are nonempty. -/
def quadEqs (D : ℕ) (nm : Nm D κ → U) (P Q : List (List κ)) : List (Equation U) :=
  (eqs D ([] :: P) ([] :: Q)).map (mapE nm)

theorem quadEqs_nonempty (hD : 0 < D) (nm : Nm D κ → U) (P Q : List (List κ)) :
    ∀ e ∈ quadEqs D nm P Q, e.1 ≠ [] ∧ e.2 ≠ [] := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  suffices h : e.1 ≠ [] ∧ e.2 ≠ [] from
    ⟨fun h1 => h.1 (List.map_eq_nil_iff.1 h1), fun h1 => h.2 (List.map_eq_nil_iff.1 h1)⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨fun h1 => ?_, List.cons_ne_nil _ _⟩
    have h2 := congrArg List.length h1
    simp only [oneE, List.length_map, List.length_finRange, List.length_nil] at h2
    omega
  rcases List.mem_append.1 he with he | he
  · obtain ⟨p, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  · obtain ⟨k, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨W, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- For every dimension `D`, every nonempty set of strict coordinates and every positive step, the
quadratic interpretation over the natural numbers orients the rule of `P` and `Q`, and a monotone matrix
interpretation of dimension `D` orients it if and only if `P = Q` has a solution with every unknown at
least one. -/
theorem quad_rule_iff (φ : R →+* K) (hφ : Function.Injective φ) {J : Set (Fin D)} (hJ : J.Nonempty)
    (δ : R) (P Q : List (List κ)) {nm : Nm D κ → U} (hnm : Function.Injective nm) :
    (∃ c : ℕ, ∀ α : ℕ → ℕ,
      quad c α (quadR D (quadEqs D nm P Q)) < quad c α (quadL D (quadEqs D nm P Q))) ∧
    ((∃ I : Interpretation R (sig U) D, I.IsMonotone J ∧
      I.Orients J δ (quadL D (quadEqs D nm P Q)) (quadR D (quadEqs D nm P Q))) ↔
        ∃ m : κ → R, (∀ k, 1 ≤ m k) ∧ value m P = value m Q) := by
  have hv : ∀ (m : κ → R) (L : List (List κ)), value m ([] :: L) = 1 + value m L := fun _ _ => rfl
  refine ⟨quad_orients D (quadEqs_nonempty (Fin.pos hJ.choose) nm P Q), ?_, ?_⟩
  · rintro ⟨I, hm, h⟩
    obtain ⟨m, h1, h2⟩ := solution_of_quad φ hφ hJ nm hm h
    rw [hv, hv] at h2
    exact ⟨m, h1, add_left_cancel h2⟩
  · rintro ⟨m, h1, h2⟩
    exact quad_of_solution hJ δ hnm h1 (by rw [hv, hv, h2])

end Equivalence

end ObservationBoundary.Meta.MatrixTermination
