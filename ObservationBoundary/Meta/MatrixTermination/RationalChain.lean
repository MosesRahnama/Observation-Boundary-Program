/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RationalPlane

set_option autoImplicit false

/-!
# The chain of idempotent matrices over the nonnegative numbers of a field

The rule `q ^ D c → c q ^ D e` forces the matrix one for the letter `e` between places that reach each other.
A chain of different idempotent matrices that starts with the matrix one of dimension `d + 2` and has `d`
steps ends with a trace of at most two. A vector that a matrix doubles gives such a vector for the part of
the matrix between places that reach each other.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

section Letters

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {D : ℕ} {Q : Matrix (Fin D) (Fin D) R}

/-- The letter `e`. -/
theorem bl_unit {C N : Matrix (Fin D) (Fin D) R} (hQ : ∀ i, 1 ≤ Q i i) (h1 : EntryLe 1 N)
    (hC : EntryLe 1 C) (h : EntryLe (C * (Q ^ D * N)) (Q ^ D * C)) : bl Q N = 1 := by
  ext i j
  by_cases hij : Cmp Q i j
  · rw [bl_of hij]
    by_contra hne
    have h2 : (1 : Matrix (Fin D) (Fin D) R) i j < N i j := lt_of_le_of_ne (h1 i j) fun h => hne h.symm
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = C * Q ^ D := ⟨_, rfl⟩
    have h3 : 0 < Z j i := by
      have h4 : EntryLe (1 * Q ^ D) Z := by
        rw [hZ]
        exact hC.mul (EntryLe.refl _)
      rw [one_mul] at h4
      exact lt_of_lt_of_le hij.2 (h4 j i)
    have h5 : (Z * N).trace ≤ Z.trace := by
      have h6 : C * (Q ^ D * N) = Z * N := by rw [hZ, mul_assoc]
      have h7 : (Q ^ D * C).trace = Z.trace := by rw [Matrix.trace_mul_comm, hZ]
      rw [h6] at h
      rw [← h7]
      exact Finset.sum_le_sum fun k _ => h k k
    have h8 : (Z * 1).trace < (Z * N).trace := by
      refine Finset.sum_lt_sum (fun k _ => ((EntryLe.refl Z).mul h1) k k) ⟨j, Finset.mem_univ j, ?_⟩
      show (Z * (1 : Matrix (Fin D) (Fin D) R)) j j < (Z * N) j j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (h1 l j) (zero_le _))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left h2 h3⟩
    rw [mul_one] at h8
    exact absurd h5 (not_le.2 h8)
  · rw [bl_not hij, Matrix.one_apply_ne]
    rintro rfl
    exact hij ⟨Rch.refl hQ i, Rch.refl hQ i⟩

theorem tri_matW (hQ : ∀ i, 1 ≤ Q i i) {M : ℕ → Matrix (Fin D) (Fin D) R} (w : List ℕ)
    (h : ∀ a ∈ w, Tri Q (M a)) : Tri Q (matW M w) := by
  induction w with
  | nil => exact tri_one hQ
  | cons a w ih =>
    rw [matW_cons]
    exact (h a List.mem_cons_self).mul hQ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The part between places that reach each other, for a word. -/
theorem bl_matW (hQ : ∀ i, 1 ≤ Q i i) {M : ℕ → Matrix (Fin D) (Fin D) R} (w : List ℕ)
    (h : ∀ a ∈ w, Tri Q (M a)) : bl Q (matW M w) = matW (fun a => bl Q (M a)) w := by
  induction w with
  | nil => exact bl_one hQ
  | cons a w ih =>
    have h1 : ∀ b ∈ w, Tri Q (M b) := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [matW_cons, matW_cons, bl_mul hQ (h a List.mem_cons_self) (tri_matW hQ w h1), ih h1]

/-- A vector that a matrix doubles gives a vector that the part between places that reach each other
doubles. -/
theorem growth_class {H : Matrix (Fin D) (Fin D) R} (hQ : ∀ i, 1 ≤ Q i i) (hH : Tri Q H) {c : Fin D → R}
    (hc : c ≠ 0) (h : ∀ i, 2 * c i ≤ (H *ᵥ c) i) :
    ∃ v : Fin D → R, v ≠ 0 ∧ ∀ i, 2 * v i ≤ (bl Q H *ᵥ v) i := by
  classical
  obtain ⟨i₁, hi₁⟩ : ∃ i, c i ≠ 0 := by
    by_contra h0
    push_neg at h0
    exact hc (funext h0)
  obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i => c i ≠ 0).exists_min_image (rk Q)
    ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
  have hc0 : c i₀ ≠ 0 := (Finset.mem_filter.1 hi₀).2
  have self : Cmp Q i₀ i₀ := ⟨Rch.refl hQ i₀, Rch.refl hQ i₀⟩
  refine ⟨fun j => if Cmp Q i₀ j then c j else 0, fun h0 => ?_, fun i => ?_⟩
  · have h1 := congrFun h0 i₀
    simp only [if_pos self, Pi.zero_apply] at h1
    exact hc0 h1
  · show 2 * (if Cmp Q i₀ i then c i else 0) ≤ ∑ j, bl Q H i j * (if Cmp Q i₀ j then c j else 0)
    by_cases hi : Cmp Q i₀ i
    · rw [if_pos hi]
      refine (h i).trans (le_of_eq ?_)
      show ∑ j, H i j * c j = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_lt_of_le (zero_le (H i j)) with h0 | h0
      · have h2 : bl Q H i j = 0 := le_antisymm ((bl_le Q H i j).trans h0.ge) (zero_le _)
        rw [h2, ← h0, zero_mul, zero_mul]
      · by_cases hj : c j = 0
        · rw [hj, mul_zero, ite_self, mul_zero]
        · have h1 := hH i j h0
          have h2 := hi.1.trans hQ h1
          have h3 : Rch Q j i₀ := by
            by_contra h4
            exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)) (not_le.2 (rk_lt hQ h2 h4))
          rw [if_pos ⟨h2, h3⟩, bl_of ⟨h1, h3.trans hQ hi.1⟩]
    · rw [if_neg hi, mul_zero]
      exact zero_le _

end Letters

section Chain

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂]

omit [IsStrictOrderedRing 𝕂] in
/-- A chain of `d` different idempotent matrices below the matrix one of dimension `d + 2` ends with
a trace of at most two. -/
theorem chain_trace (φ : 𝕂 →+* ℝ) {d : ℕ} {E : ℕ → Matrix (Fin (d + 2)) (Fin (d + 2)) 𝕂}
    (hl : E (d + 2) = 1)
    (rel : ∀ i, 2 ≤ i → i ≤ d + 1 → E i * E i = E i ∧ E i * E (i + 1) = E i ∧ E (i + 1) * E i = E i)
    (hne : ∀ i, 2 ≤ i → i ≤ d + 1 → E (i + 1) ≠ E i) :
    E 2 * E 2 = E 2 ∧ ∃ n : ℕ, n ≤ 2 ∧ (E 2).trace = n := by
  have idem : ∀ i, 2 ≤ i → i ≤ d + 2 → E i * E i = E i := fun i h1 h2 => by
    rcases Nat.lt_or_ge i (d + 2) with h3 | h3
    · exact (rel i h1 (by omega)).1
    · rw [show i = d + 2 by omega, hl, mul_one]
  have key : ∀ k, k ≤ d → ∃ n : ℕ, (E (d + 2 - k)).trace = n ∧ n + k ≤ d + 2 := fun k => by
    induction k with
    | zero =>
      intro _
      refine ⟨d + 2, ?_, le_rfl⟩
      rw [Nat.sub_zero, hl, Matrix.trace_one, Fintype.card_fin]
    | succ k ih =>
      intro hk
      obtain ⟨m, h1, h2⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = d + 2 - (k + 1) := ⟨_, rfl⟩
      rw [show d + 2 - k = i + 1 by omega] at h1
      rw [← hi]
      obtain ⟨r1, r2, r3⟩ := rel i (by omega) (by omega)
      obtain ⟨n, h3, _⟩ := idem_nat_trace φ r1
      refine ⟨n, h3, ?_⟩
      have h4 := idem_nat_drop φ (idem (i + 1) (by omega) (by omega)) r1 r3 r2 (hne i (by omega) (by omega)) h1 h3
      omega
  obtain ⟨n, h1, h2⟩ := key d le_rfl
  rw [show d + 2 - d = 2 by omega] at h1
  exact ⟨idem 2 le_rfl (by omega), n, by omega, h1⟩

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
/-- The representation on the columns of the last idempotent matrix, for a word. -/
theorem corner_word {D n : ℕ} {Z : ℕ → Matrix (Fin D) (Fin D) 𝕂} {B : Matrix (Fin D) (Fin n) 𝕂}
    {C : Matrix (Fin n) (Fin D) 𝕂} (hCB : C * B = 1) (w : List ℕ) (h : ∀ a ∈ w, Z a * (B * C) = Z a) :
    C * matW Z w * B = matW (fun a => C * Z a * B) w := by
  induction w with
  | nil =>
    show C * (1 : Matrix (Fin D) (Fin D) 𝕂) * B = 1
    rw [Matrix.mul_one, hCB]
  | cons a w ih =>
    rw [matW_cons, matW_cons, ← ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    calc C * (Z a * matW Z w) * B = C * (Z a * (B * C) * matW Z w) * B := by rw [h a List.mem_cons_self]
      _ = C * Z a * B * (C * matW Z w * B) := by simp only [Matrix.mul_assoc]

theorem corner_mono {D n : ℕ} (B : Matrix (Fin D) (Fin n) 𝕂) (C : Matrix (Fin n) (Fin D) 𝕂)
    {X Y : Matrix (Fin D) (Fin D) 𝕂} (h : EntryLe X Y) (i j : Fin n) : (C * X * B) i j ≤ (C * Y * B) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (zero_le _)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l k) (zero_le _)

end Chain

end ObservationBoundary.Meta.MatrixTermination
