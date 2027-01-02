/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringTransfer
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Nonnegative idempotent matrices and nonnegative two by two matrices

The entries are the nonnegative numbers of a field. An idempotent matrix `E` with a positive entry at
`(z, z)` satisfies `E i z * E z j ≤ E z z * E i j`. So it is a product `B * C` with `C * B = 1`, and the
number of columns of `B` is the trace of `E`. For matrices with at most two rows the file proves two facts. Let
`A` and `U` be matrices with diagonal entries of at least one. If `A * U` and `A * U * U` have the same trace,
then `U` has ones on the diagonal, and mirrored entries have the product zero. If `U` is such a matrix with a
positive entry at `(i, j)` and `X * U = Y * X`, then `X` and `Y` have a zero at `(j, i)`, `Y` has ones on the
diagonal, and the entry of `Y` at `(i, j)` is the entry of `U` times the ratio of the diagonal entries of `X`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Idempotent matrices -/

section Idempotents

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] {D : ℕ}

/-- The ratio. The smallest quotient of column `j` by column `z` is attained at place `z`. -/
theorem idem_ratio {E : Matrix (Fin D) (Fin D) 𝕂} (hE : E * E = E) {z : Fin D} (hz : 0 < E z z)
    (i j : Fin D) : E i z * E z j ≤ E z z * E i j := by
  classical
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun k => 0 < E k z).exists_min_image (fun k => E k j / E k z)
    ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩⟩
  have hk0 : 0 < E k z := (Finset.mem_filter.1 hk).2
  obtain ⟨c, hc⟩ : ∃ c, c = E k j / E k z := ⟨_, rfl⟩
  have h1 : ∀ i, c * E i z ≤ E i j := fun i => by
    rcases eq_or_lt_of_le (zero_le (E i z)) with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le _
    · have h2 : E k j / E k z ≤ E i j / E i z := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩)
      rw [← hc] at h2
      exact (le_div_iff₀ h0).1 h2
  have h2 : c * E k z = E k j := by
    rw [hc]
    exact div_mul_cancel₀ _ hk0.ne'
  have e1 : ∑ l, E k l * (c * E l z) = c * E k z := by
    have h := congrFun (congrFun hE k) z
    rw [Matrix.mul_apply] at h
    calc ∑ l, E k l * (c * E l z) = c * ∑ l, E k l * E l z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = c * E k z := by rw [h]
  have e2 : ∑ l, E k l * E l j = E k j := by
    have h := congrFun (congrFun hE k) j
    rwa [Matrix.mul_apply] at h
  have h3 := (Finset.sum_eq_sum_iff_of_le fun l (_ : l ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h1 l) (zero_le (E k l))).1 (by rw [e1, e2, h2]) z (Finset.mem_univ z)
  have h4 : c * E z z = E z j := mul_left_cancel₀ hk0.ne' h3
  calc E i z * E z j = E z z * (c * E i z) := by
        rw [← h4]
        ring
    _ ≤ E z z * E i j := mul_le_mul_of_nonneg_left (h1 i) (zero_le _)

omit [IsStrictOrderedRing 𝕂] in
theorem hom_injective (φ : 𝕂 →+* ℝ) : Function.Injective φ := by
  have h0 : ∀ c : 𝕂, φ c = 0 → c = 0 := fun c hc => by
    by_contra h
    have h1 : φ c * φ c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
    rw [hc, zero_mul] at h1
    exact zero_ne_one h1
  have key : ∀ a b : 𝕂, a ≤ b → φ a = φ b → a = b := fun a b hab h => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [map_add] at h
    rw [h0 c (by linarith), add_zero]
  intro a b h
  rcases le_total a b with h1 | h1
  · exact key a b h1 h
  · exact (key b a h1 h.symm).symm

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem hom_trace (φ : 𝕂 →+* ℝ) (E : Matrix (Fin D) (Fin D) 𝕂) : (φ.mapMatrix E).trace = φ E.trace := by
  show ∑ i, φ (E i i) = φ (∑ i, E i i)
  rw [map_sum]

omit [IsStrictOrderedRing 𝕂] in
/-- The trace of an idempotent matrix is a natural number, and zero only for the zero matrix. -/
theorem idem_nat_trace (φ : 𝕂 →+* ℝ) {E : Matrix (Fin D) (Fin D) 𝕂} (hE : E * E = E) :
    ∃ n : ℕ, E.trace = n ∧ (n = 0 → E = 0) := by
  obtain ⟨n, h1, h2⟩ := idem_trace (show φ.mapMatrix E * φ.mapMatrix E = φ.mapMatrix E by rw [← map_mul, hE])
  refine ⟨n, hom_injective φ ?_, fun hn => ?_⟩
  · rw [← hom_trace, h1, map_natCast]
  · have h3 := h2 hn
    ext i j
    have h4 : φ (E i j) = 0 := congrFun (congrFun h3 i) j
    exact hom_injective φ (h4.trans (map_zero φ).symm)

omit [IsStrictOrderedRing 𝕂] in
/-- The trace drops from an idempotent matrix to a smaller one. -/
theorem idem_nat_drop (φ : 𝕂 →+* ℝ) {E F : Matrix (Fin D) (Fin D) 𝕂} {m n : ℕ} (hE : E * E = E)
    (hF : F * F = F) (h1 : E * F = F) (h2 : F * E = F) (hne : E ≠ F) (hm : E.trace = m) (hn : F.trace = n) :
    n + 1 ≤ m := by
  have e1 : φ.mapMatrix E * φ.mapMatrix E = φ.mapMatrix E := by rw [← map_mul, hE]
  have e2 : φ.mapMatrix F * φ.mapMatrix F = φ.mapMatrix F := by rw [← map_mul, hF]
  have e3 : φ.mapMatrix E * φ.mapMatrix F = φ.mapMatrix F := by rw [← map_mul, h1]
  have e4 : φ.mapMatrix F * φ.mapMatrix E = φ.mapMatrix F := by rw [← map_mul, h2]
  obtain ⟨r, h4, h5⟩ := idem_trace (X := φ.mapMatrix E - φ.mapMatrix F)
    (by rw [sub_mul, mul_sub, mul_sub, e1, e2, e3, e4, sub_self, sub_zero])
  have h6 : r ≠ 0 := fun h0 => hne (by
    have h7 := sub_eq_zero.1 (h5 h0)
    ext i j
    exact hom_injective φ (congrFun (congrFun h7 i) j))
  rw [Matrix.trace_sub, hom_trace, hom_trace, hm, hn, map_natCast, map_natCast] at h4
  have h8 : (m : ℝ) = ((n + r : ℕ) : ℝ) := by
    push_cast
    linarith
  have h9 : m = n + r := by exact_mod_cast h8
  omega

/-- The factors. An idempotent matrix with the trace `n` is a product `B * C` with `n` columns in `B`
and with `C * B = 1`. -/
theorem idem_split (φ : 𝕂 →+* ℝ) : ∀ (n : ℕ) (E : Matrix (Fin D) (Fin D) 𝕂), E * E = E → E.trace = n →
    ∃ (B : Matrix (Fin D) (Fin n) 𝕂) (C : Matrix (Fin n) (Fin D) 𝕂), B * C = E ∧ C * B = 1 := by
  intro n
  induction n with
  | zero =>
    intro E hE ht
    obtain ⟨m, h1, h2⟩ := idem_nat_trace φ hE
    have h3 : m = 0 := by
      rw [h1] at ht
      exact_mod_cast ht
    refine ⟨0, 0, ?_, ?_⟩
    · rw [h2 h3, Matrix.zero_mul]
    · ext i
      exact i.elim0
  | succ n ih =>
    intro E hE ht
    obtain ⟨z, hz⟩ : ∃ z, 0 < E z z := by
      by_contra h
      have h1 : E.trace = 0 := Finset.sum_eq_zero fun i _ => by
        by_contra h2
        exact h ⟨i, pos_iff_ne_zero.2 h2⟩
      rw [ht] at h1
      have h2 : n + 1 = 0 := by exact_mod_cast h1
      omega
    have hz0 : E z z ≠ 0 := hz.ne'
    let G : Matrix (Fin D) (Fin D) 𝕂 := Matrix.of fun i j => E i z * E z j / E z z
    have hG : ∀ i j, G i j = E i z * E z j / E z z := fun _ _ => rfl
    have hle : ∀ i j, G i j ≤ E i j := fun i j => by
      rw [hG, div_le_iff₀ hz, mul_comm (E i j)]
      exact idem_ratio hE hz i j
    choose f hf using fun i j => exists_add_of_le (hle i j)
    let E' : Matrix (Fin D) (Fin D) 𝕂 := Matrix.of f
    have hadd : E = G + E' := by
      ext i j
      exact hf i j
    have col : ∀ i, ∑ k, E i k * E k z = E i z := fun i => by
      have h := congrFun (congrFun hE i) z
      rwa [Matrix.mul_apply] at h
    have row : ∀ j, ∑ k, E z k * E k j = E z j := fun j => by
      have h := congrFun (congrFun hE z) j
      rwa [Matrix.mul_apply] at h
    have e1 : E * G = G := by
      ext i j
      rw [Matrix.mul_apply, hG, ← col i, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [hG, mul_div_assoc, mul_div_assoc, mul_assoc]
    have e2 : G * E = G := by
      ext i j
      rw [Matrix.mul_apply, hG, ← row j, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hG, div_mul_eq_mul_div, mul_assoc]
    have e3 : G * G = G := by
      ext i j
      rw [Matrix.mul_apply]
      calc ∑ k, G i k * G k j = E i z * E z j / (E z z * E z z) * ∑ k, E z k * E k z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hG, hG]
            field_simp
            ring
        _ = G i j := by
            rw [row z, hG]
            field_simp
            ring
    have cancel : ∀ {X Y : Matrix (Fin D) (Fin D) 𝕂}, X + Y = X → Y = 0 := fun {X Y} h => by
      ext i j
      have h1 : X i j + Y i j = X i j := congrFun (congrFun h i) j
      exact add_eq_left.1 h1
    have cancel' : ∀ {X Y Z : Matrix (Fin D) (Fin D) 𝕂}, X + Y = X + Z → Y = Z := fun {X Y Z} h => by
      ext i j
      have h1 : X i j + Y i j = X i j + Z i j := congrFun (congrFun h i) j
      exact add_left_cancel h1
    have e4 : E' * G = 0 := cancel (X := G) (by
      have h : (G + E') * G = G := by rw [← hadd, e1]
      rwa [add_mul, e3] at h)
    have e5 : G * E' = 0 := cancel (X := G) (by
      have h : G * (G + E') = G := by rw [← hadd, e2]
      rwa [mul_add, e3] at h)
    have e6 : E' * E' = E' := cancel' (X := G) (by
      have h : (G + E') * (G + E') = G + E' := by rw [← hadd, hE]
      rwa [add_mul, mul_add, mul_add, e3, e5, e4, add_zero, zero_add] at h)
    have t1 : G.trace = 1 := by
      show ∑ i, E i z * E z i / E z z = 1
      rw [← Finset.sum_div, div_eq_one_iff_eq hz0, ← row z]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have t2 : E'.trace = n := by
      have h : G.trace + E'.trace = ((n + 1 : ℕ) : 𝕂) := by rw [← Matrix.trace_add, ← hadd, ht]
      rw [t1, Nat.cast_add, Nat.cast_one, add_comm (n : 𝕂)] at h
      exact add_left_cancel h
    obtain ⟨B, C, hBC, hCB⟩ := ih E' e6 t2
    have hB : E' * B = B := by rw [← hBC, Matrix.mul_assoc, hCB, Matrix.mul_one]
    have hC : C * E' = C := by rw [← hBC, ← Matrix.mul_assoc, hCB, Matrix.one_mul]
    have z1 : ∀ k, ∑ j, E z j * B j k = 0 := fun k => by
      have h1 : G * B = 0 := by rw [← hB, ← Matrix.mul_assoc, e5, Matrix.zero_mul]
      have h2 := congrFun (congrFun h1 z) k
      rw [Matrix.mul_apply, Matrix.zero_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG, mul_div_cancel_left₀ _ hz0]
    have z2 : ∀ k, ∑ j, C k j * E j z = 0 := fun k => by
      have h1 : C * G = 0 := by rw [← hC, Matrix.mul_assoc, e4, Matrix.mul_zero]
      have h2 := congrFun (congrFun h1 k) z
      rw [Matrix.mul_apply, Matrix.zero_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG, mul_div_cancel_right₀ _ hz0]
    refine ⟨Matrix.of fun i k => Fin.cases (E i z) (fun k' => B i k') k,
      Matrix.of fun k j => Fin.cases (E z j / E z z) (fun k' => C k' j) k, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      show E i z * (E z j / E z z) + ∑ k, B i k * C k j = E i j
      rw [← Matrix.mul_apply, hBC, ← mul_div_assoc, ← hG, hadd]
      rfl
    · ext k l
      rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun k' => ?_) k
      · refine Fin.cases ?_ (fun l' => ?_) l
        · show ∑ j, E z j / E z z * E j z = _
          rw [Matrix.one_apply_eq, ← div_self hz0]
          calc ∑ j, E z j / E z z * E j z = (∑ j, E z j * E j z) / E z z := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
            _ = E z z / E z z := by rw [row z]
        · show ∑ j, E z j / E z z * B j l' = _
          rw [Matrix.one_apply_ne (Fin.succ_ne_zero l').symm]
          calc ∑ j, E z j / E z z * B j l' = (∑ j, E z j * B j l') / E z z := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
            _ = 0 := by rw [z1, zero_div]
      · refine Fin.cases ?_ (fun l' => ?_) l
        · show ∑ j, C k' j * E j z = _
          rw [z2, Matrix.one_apply_ne (Fin.succ_ne_zero k')]
        · show ∑ j, C k' j * B j l' = _
          rw [← Matrix.mul_apply, hCB, Matrix.one_apply, Matrix.one_apply]
          simp only [Fin.succ_inj]

end Idempotents

/-! ## Matrices with at most two rows -/

section Plane

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] {n : ℕ}

/-- Traces. Two matrices with diagonal entries of at least one. If one more factor `U` keeps the trace
of `A * U`, then `U` has ones on the diagonal, and the product of two mirrored entries of `U` is zero. -/
theorem unip_facts {A U : Matrix (Fin n) (Fin n) 𝕂} (hA : ∀ i, 1 ≤ A i i) (hU : ∀ i, 1 ≤ U i i)
    (ht : (A * U).trace = (A * U * U).trace) :
    (∀ i, U i i = 1) ∧ ∀ i j, i ≠ j → U i j * U j i = 0 := by
  obtain ⟨W, hW⟩ : ∃ W, W = A * U := ⟨_, rfl⟩
  rw [← hW] at ht
  have w1 : ∀ i j, U i j ≤ W i j := fun i j => by
    rw [hW]
    exact (le_mul_of_one_le_left (zero_le _) (hA i)).trans (mul_le_mul_entry A U i i j)
  have wi : ∀ i, 1 ≤ W i i := fun i => (hU i).trans (w1 i i)
  have h2 : ∀ i, W i i ≤ (W * U) i i := fun i =>
    (le_mul_of_one_le_right (zero_le _) (hU i)).trans (mul_le_mul_entry W U i i i)
  have h3 : ∀ i, W i i = (W * U) i i := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => h2 i).1 ht i (Finset.mem_univ i)
  have h4 : ∀ i, U i i = 1 := fun i => by
    refine le_antisymm ?_ (hU i)
    have h5 : W i i * U i i ≤ W i i * 1 := by
      rw [mul_one]
      exact (mul_le_mul_entry W U i i i).trans (h3 i).ge
    exact le_of_mul_le_mul_left h5 (lt_of_lt_of_le one_pos (wi i))
  refine ⟨h4, fun i j hij => ?_⟩
  have h5 : W i i * U i i + W i j * U j i ≤ (W * U) i i := by
    rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun k => W i k * U k i) hij]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [← h3, h4, mul_one] at h5
  have h6 : W i i + W i j * U j i ≤ W i i + 0 := by rwa [add_zero]
  exact le_antisymm ((mul_le_mul_of_nonneg_right (w1 i j) (zero_le _)).trans (le_of_add_le_add_left h6))
    (zero_le _)

/-- Unipotent matrices. Two unipotent matrices of at least one with at most two rows: if the product
doubles a vector that is not zero, the first one has one positive entry outside the diagonal. -/
theorem plane_unipotent (hn : n ≤ 2) {U L : Matrix (Fin n) (Fin n) 𝕂} {y : Fin n → 𝕂}
    (hU : (∀ i, U i i = 1) ∧ ∀ i j, i ≠ j → U i j * U j i = 0)
    (hL : (∀ i, L i i = 1) ∧ ∀ i j, i ≠ j → L i j * L j i = 0) (hy : y ≠ 0)
    (h : ∀ i, 2 * y i ≤ ((U * L) *ᵥ y) i) :
    ∃ i j : Fin n, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧ U j i = 0 ∧ 0 < U i j := by
  have half : ∀ t : 𝕂, 2 * t ≤ t → t = 0 := fun t ht => by
    rw [two_mul] at ht
    exact le_antisymm (le_of_add_le_add_left (a := t) (by rwa [add_zero])) (zero_le _)
  match n, hn with
  | 0, _ => exact absurd (funext fun i => i.elim0) hy
  | 1, _ =>
    refine absurd (funext fun i => ?_) hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := h 0
    have e : ((U * L) *ᵥ y) 0 = y 0 := by
      show ∑ j, (U * L) 0 j * y j = y 0
      rw [Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, hU.1, hL.1, one_mul, one_mul]
    rw [e] at h1
    exact half _ h1
  | 2, _ =>
    have all : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    have all' : ∀ k : Fin 2, k = 1 ∨ k = 0 := fun k => (all k).symm
    rcases mul_eq_zero.1 (hU.2 0 1 (by decide)) with h01 | h10
    · rcases eq_or_lt_of_le (zero_le (U 1 0)) with h10 | h10
      · -- the first matrix is one
        exfalso
        have e1 : U = 1 := by
          ext i j
          rcases all i with rfl | rfl <;> rcases all j with rfl | rfl
          · rw [hU.1, Matrix.one_apply_eq]
          · rw [h01, Matrix.one_apply_ne (by decide)]
          · rw [← h10, Matrix.one_apply_ne (by decide)]
          · rw [hU.1, Matrix.one_apply_eq]
        have h0 := h 0
        have h1 := h 1
        have ex : ∀ i, ((U * L) *ᵥ y) i = L i 0 * y 0 + L i 1 * y 1 := fun i => by
          rw [e1, one_mul]
          show ∑ j, L i j * y j = _
          rw [Fin.sum_univ_two]
        rw [ex, hL.1, one_mul] at h0
        rw [ex, hL.1, one_mul] at h1
        have hy0 : y 0 = 0 ∧ y 1 = 0 := by
          rcases mul_eq_zero.1 (hL.2 0 1 (by decide)) with l01 | l10
          · rw [l01, zero_mul, add_zero] at h0
            have a := half _ h0
            rw [a, mul_zero, zero_add] at h1
            exact ⟨a, half _ h1⟩
          · rw [l10, zero_mul, zero_add] at h1
            have a := half _ h1
            rw [a, mul_zero, add_zero] at h0
            exact ⟨half _ h0, a⟩
        refine hy (funext fun i => ?_)
        rcases all i with rfl | rfl
        · exact hy0.1
        · exact hy0.2
      · exact ⟨1, 0, by decide, all', h01, h10⟩
    · rcases eq_or_lt_of_le (zero_le (U 0 1)) with h01 | h01
      · exfalso
        have e1 : U = 1 := by
          ext i j
          rcases all i with rfl | rfl <;> rcases all j with rfl | rfl
          · rw [hU.1, Matrix.one_apply_eq]
          · rw [← h01, Matrix.one_apply_ne (by decide)]
          · rw [h10, Matrix.one_apply_ne (by decide)]
          · rw [hU.1, Matrix.one_apply_eq]
        have h0 := h 0
        have h1 := h 1
        have ex : ∀ i, ((U * L) *ᵥ y) i = L i 0 * y 0 + L i 1 * y 1 := fun i => by
          rw [e1, one_mul]
          show ∑ j, L i j * y j = _
          rw [Fin.sum_univ_two]
        rw [ex, hL.1, one_mul] at h0
        rw [ex, hL.1, one_mul] at h1
        have hy0 : y 0 = 0 ∧ y 1 = 0 := by
          rcases mul_eq_zero.1 (hL.2 0 1 (by decide)) with l01 | l10
          · rw [l01, zero_mul, add_zero] at h0
            have a := half _ h0
            rw [a, mul_zero, zero_add] at h1
            exact ⟨a, half _ h1⟩
          · rw [l10, zero_mul, zero_add] at h1
            have a := half _ h1
            rw [a, mul_zero, add_zero] at h0
            exact ⟨half _ h0, a⟩
        refine hy (funext fun i => ?_)
        rcases all i with rfl | rfl
        · exact hy0.1
        · exact hy0.2
      · exact ⟨0, 1, by decide, all, h10, h01⟩

variable {i j : Fin n}

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem sum_two (hij : i ≠ j) (all : ∀ k, k = i ∨ k = j) (f : Fin n → 𝕂) : ∑ k, f k = f i + f j := by
  rw [← Finset.sum_pair hij]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  refine absurd ?_ hk
  rcases all k with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Ratios. Let `U` have ones on the diagonal, a zero at `(j, i)` and a positive entry at `(i, j)`. The
equation `X * U = Y * X` for matrices with diagonal entries of at least one determines the matrix `Y` by the
ratio of the diagonal entries of `X`. -/
theorem plane_conj (hij : i ≠ j) (all : ∀ k, k = i ∨ k = j) {U X Y : Matrix (Fin n) (Fin n) 𝕂}
    (hU : ∀ k, U k k = 1) (hji : U j i = 0) (hpos : 0 < U i j) (hX : ∀ k, 1 ≤ X k k) (hY : ∀ k, 1 ≤ Y k k)
    (h : X * U = Y * X) :
    X j i = 0 ∧ (∀ k, Y k k = 1) ∧ U i j * X i i = Y i j * X j j := by
  have mul2 : ∀ (A B : Matrix (Fin n) (Fin n) 𝕂) (a b : Fin n), (A * B) a b = A a i * B i b + A a j * B j b :=
    fun A B a b => by rw [Matrix.mul_apply, sum_two hij all]
  have p : ∀ k, 0 < X k k := fun k => lt_of_lt_of_le one_pos (hX k)
  have eii := congrFun (congrFun h i) i
  have eij := congrFun (congrFun h i) j
  have eji := congrFun (congrFun h j) i
  have ejj := congrFun (congrFun h j) j
  rw [mul2, mul2] at eii eij eji ejj
  rw [hU, hji, mul_one, mul_zero, add_zero] at eii
  rw [hU, mul_one] at eij
  rw [hU, hji, mul_one, mul_zero, add_zero] at eji
  rw [hU, mul_one] at ejj
  have y1 : Y i i * X i i = X i i := le_antisymm ((le_add_of_nonneg_right (zero_le _)).trans eii.ge)
    (le_mul_of_one_le_left (zero_le _) (hY i))
  have y2 : Y i j * X j i = 0 := by
    rw [y1] at eii
    exact add_left_cancel (a := X i i) (by rw [add_zero]; exact eii.symm)
  have yii : Y i i = 1 := mul_right_cancel₀ (p i).ne' (by rw [one_mul]; exact y1)
  rw [yii, one_mul] at eij
  have e : X i i * U i j = Y i j * X j j := add_right_cancel (eij.trans (add_comm _ _))
  have yij : Y i j ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e
    exact (mul_pos (p i) hpos).ne' e
  have xji : X j i = 0 := (mul_eq_zero.1 y2).resolve_left yij
  rw [xji, mul_zero, add_zero] at eji
  have yji : Y j i = 0 := (mul_eq_zero.1 eji.symm).resolve_right (p i).ne'
  rw [xji, yji, zero_mul, zero_mul, zero_add, zero_add] at ejj
  have yjj : Y j j = 1 := mul_right_cancel₀ (p j).ne' (by rw [one_mul]; exact ejj.symm)
  refine ⟨xji, fun k => ?_, ?_⟩
  · rcases all k with h0 | h0
    · rw [h0, yii]
    · rw [h0, yjj]
  · rw [mul_comm]
    exact e

end Plane

end ObservationBoundary.Meta.MatrixTermination
