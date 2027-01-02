/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneStringRule
import Mathlib.LinearAlgebra.Trace

set_option autoImplicit false

/-!
# From dimension `D` to linear functions for string rewriting

For a finite string rewriting system `R` and a dimension `D` the file gives a system with more letters. Each
matrix interpretation of dimension `D` over the natural numbers that orients the larger system gives linear
functions over the natural numbers that orient `R`. Neither the set `J` of strict coordinates nor a condition
of monotonicity plays a part.

A letter `q` has a matrix of at least one. The places of the matrix are ordered by the entries of its powers.
One rule compares the traces of two products with the same factors in a different order. So the letter `e` has
the matrix one between places that reach each other. Letters `p 1, ..., p (D - 1)` satisfy the equations of a
chain of idempotents there, and one rule for each step excludes equal neighbours. The traces of the chain drop
in each step, so the trace of the first idempotent is at most one. A power of its letter has a matrix of rank
at most one. This power stands in front of each letter of `R`, and one scalar product with a row vector turns
the interpretation into linear functions.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Places that are reached by the powers of a matrix with a positive diagonal -/

section Reachable

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {D : ℕ}

theorem mul_pos_entry {A B : Matrix (Fin D) (Fin D) R} {i j : Fin D} :
    0 < (A * B) i j ↔ ∃ k, 0 < A i k ∧ 0 < B k j := by
  rw [Matrix.mul_apply]
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨k, pos_iff_ne_zero.2 fun h0 => hk (by rw [h0, zero_mul]),
      pos_iff_ne_zero.2 fun h0 => hk (by rw [h0, mul_zero])⟩
  · rintro ⟨k, h1, h2⟩
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (Finset.single_le_sum (f := fun l => A i l * B l j) (fun _ _ => zero_le _) (Finset.mem_univ k))

theorem EntryLe.pow {A B : Matrix (Fin D) (Fin D) R} (h : EntryLe A B) (n : ℕ) : EntryLe (A ^ n) (B ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact EntryLe.refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

omit [CanonicallyOrderedAdd R] in
theorem entryLe_sum {ι : Type*} {s : Finset ι} {f g : ι → Matrix (Fin D) (Fin D) R}
    (h : ∀ k ∈ s, EntryLe (f k) (g k)) : EntryLe (∑ k ∈ s, f k) (∑ k ∈ s, g k) := fun i j => by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_le_sum fun k hk => h k hk i j

variable {Q : Matrix (Fin D) (Fin D) R}

theorem pow_diag_pos (hQ : ∀ i, 1 ≤ Q i i) (n : ℕ) (i : Fin D) : 0 < (Q ^ n) i i := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.one_apply_eq]
    exact one_pos
  | succ n ih =>
    rw [pow_succ]
    exact mul_pos_entry.2 ⟨i, ih, lt_of_lt_of_le one_pos (hQ i)⟩

theorem pow_pos_succ (hQ : ∀ i, 1 ≤ Q i i) {n : ℕ} {i j : Fin D} (h : 0 < (Q ^ n) i j) :
    0 < (Q ^ (n + 1)) i j := by
  rw [pow_succ]
  exact mul_pos_entry.2 ⟨j, h, lt_of_lt_of_le one_pos (hQ j)⟩

theorem pow_pos_le (hQ : ∀ i, 1 ≤ Q i i) {n m : ℕ} (hnm : n ≤ m) {i j : Fin D} (h : 0 < (Q ^ n) i j) :
    0 < (Q ^ m) i j := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact pow_pos_succ hQ ih

/-- The bound. An entry that is positive in some power is positive in the power `D`. -/
theorem pow_pos_bound (hQ : ∀ i, 1 ≤ Q i i) {n : ℕ} {i j : Fin D} (h : 0 < (Q ^ n) i j) :
    0 < (Q ^ D) i j := by
  classical
  let S : ℕ → Finset (Fin D) := fun n => Finset.univ.filter fun j => 0 < (Q ^ n) i j
  have mem : ∀ n j, j ∈ S n ↔ 0 < (Q ^ n) i j := fun n j => by
    show j ∈ Finset.univ.filter (fun j => 0 < (Q ^ n) i j) ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have sub : ∀ n, S n ⊆ S (n + 1) := fun n j hj => (mem _ _).2 (pow_pos_succ hQ ((mem _ _).1 hj))
  have stay : ∀ n, S n = S (n + 1) → S (n + 1) = S (n + 1 + 1) := fun n hn => by
    refine Finset.Subset.antisymm (sub _) fun j hj => ?_
    have h1 := (mem _ _).1 hj
    rw [pow_succ] at h1
    obtain ⟨k, h2, h3⟩ := mul_pos_entry.1 h1
    have h4 : k ∈ S n := by
      rw [hn]
      exact (mem _ _).2 h2
    refine (mem _ _).2 ?_
    rw [pow_succ]
    exact mul_pos_entry.2 ⟨k, (mem _ _).1 h4, h3⟩
  have grow : ∀ n, n + 1 ≤ (S n).card ∨ S n = S (n + 1) := by
    intro n
    induction n with
    | zero => exact Or.inl (Finset.card_pos.2 ⟨i, (mem _ _).2 (pow_diag_pos hQ 0 i)⟩)
    | succ n ih =>
      by_cases h1 : S n = S (n + 1)
      · exact Or.inr (stay n h1)
      · have h2 := ih.resolve_right h1
        have h3 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub n, h1⟩)
        exact Or.inl (by omega)
  have h1 : S D = S (D + 1) := (grow D).resolve_left fun h2 => by
    have h3 := (S D).card_le_univ
    rw [Fintype.card_fin] at h3
    omega
  have h4 : ∀ k, S (D + k) = S (D + k + 1) := fun k => by
    induction k with
    | zero => exact h1
    | succ k ih => exact stay _ ih
  have fix : ∀ k, S D = S (D + k) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (h4 k)
  rcases Nat.le_total n D with h5 | h5
  · exact pow_pos_le hQ h5 h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h5
    refine (mem _ _).1 ?_
    rw [fix k]
    exact (mem _ _).2 h

/-- Place `j` is reached from place `i`. -/
def Rch (Q : Matrix (Fin D) (Fin D) R) (i j : Fin D) : Prop := 0 < (Q ^ D) i j

theorem Rch.refl (hQ : ∀ i, 1 ≤ Q i i) (i : Fin D) : Rch Q i i := pow_diag_pos hQ D i

theorem Rch.trans (hQ : ∀ i, 1 ≤ Q i i) {i j k : Fin D} (h1 : Rch Q i j) (h2 : Rch Q j k) : Rch Q i k :=
  pow_pos_bound hQ (n := D + D) (by
    rw [pow_add]
    exact mul_pos_entry.2 ⟨j, h1, h2⟩)

/-- Two places reach each other. -/
def Cmp (Q : Matrix (Fin D) (Fin D) R) (i j : Fin D) : Prop := Rch Q i j ∧ Rch Q j i

/-- All positive entries of `A` are between a place and a place that it reaches. -/
def Tri (Q A : Matrix (Fin D) (Fin D) R) : Prop := ∀ i j, 0 < A i j → Rch Q i j

theorem tri_one (hQ : ∀ i, 1 ≤ Q i i) : Tri Q 1 := fun i j h => by
  by_cases hij : i = j
  · subst hij
    exact Rch.refl hQ i
  · rw [Matrix.one_apply_ne hij] at h
    exact absurd h (lt_irrefl 0)

theorem Tri.mul (hQ : ∀ i, 1 ≤ Q i i) {A B : Matrix (Fin D) (Fin D) R} (hA : Tri Q A) (hB : Tri Q B) :
    Tri Q (A * B) := fun i j h => by
  obtain ⟨k, h1, h2⟩ := mul_pos_entry.1 h
  exact (hA i k h1).trans hQ (hB k j h2)

theorem Tri.pow (hQ : ∀ i, 1 ≤ Q i i) {A : Matrix (Fin D) (Fin D) R} (hA : Tri Q A) (n : ℕ) :
    Tri Q (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact tri_one hQ
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hQ hA

theorem tri_of_le (hQ : ∀ i, 1 ≤ Q i i) {A : Matrix (Fin D) (Fin D) R} (h : EntryLe A Q) : Tri Q A :=
  fun i j hij => pow_pos_bound hQ (n := 1) (by
    rw [pow_one]
    exact lt_of_lt_of_le hij (h i j))

open Classical in
/-- The entries between places that reach each other, zero elsewhere. -/
noncomputable def bl (Q A : Matrix (Fin D) (Fin D) R) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j => if Cmp Q i j then A i j else 0

open Classical in
/-- The other entries. -/
noncomputable def sr (Q A : Matrix (Fin D) (Fin D) R) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j => if Cmp Q i j then 0 else A i j

variable {A B : Matrix (Fin D) (Fin D) R} {i j : Fin D}

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem bl_of (h : Cmp Q i j) : bl Q A i j = A i j := if_pos h

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem bl_not (h : ¬ Cmp Q i j) : bl Q A i j = 0 := if_neg h

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem sr_of (h : Cmp Q i j) : sr Q A i j = 0 := if_pos h

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem sr_not (h : ¬ Cmp Q i j) : sr Q A i j = A i j := if_neg h

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem bl_add_sr (Q A : Matrix (Fin D) (Fin D) R) : A = bl Q A + sr Q A := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : Cmp Q i j
  · rw [bl_of h, sr_of h, add_zero]
  · rw [bl_not h, sr_not h, zero_add]

/-- Products. -/
theorem bl_mul (hQ : ∀ i, 1 ≤ Q i i) (hA : Tri Q A) (hB : Tri Q B) : bl Q (A * B) = bl Q A * bl Q B := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hik : Cmp Q i k
  · rw [bl_of hik, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : Cmp Q i l
    · rw [bl_of hil, bl_of ⟨hil.2.trans hQ hik.1, hik.2.trans hQ hil.1⟩]
    · rw [bl_not hil, zero_mul]
      by_contra h0
      have h1 : 0 < A i l := pos_iff_ne_zero.2 fun h => h0 (by rw [h, zero_mul])
      have h2 : 0 < B l k := pos_iff_ne_zero.2 fun h => h0 (by rw [h, mul_zero])
      exact hil ⟨hA i l h1, (hB l k h2).trans hQ hik.2⟩
  · rw [bl_not hik]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    by_cases hil : Cmp Q i l
    · rw [bl_not (A := B) fun hlk => hik ⟨hil.1.trans hQ hlk.1, hlk.2.trans hQ hil.2⟩, mul_zero]
    · rw [bl_not hil, zero_mul]

theorem bl_one (hQ : ∀ i, 1 ≤ Q i i) : bl Q 1 = 1 := by
  ext i j
  by_cases h : Cmp Q i j
  · rw [bl_of h]
  · rw [bl_not h, Matrix.one_apply_ne]
    rintro rfl
    exact h ⟨Rch.refl hQ i, Rch.refl hQ i⟩

omit [IsStrictOrderedRing R] in
theorem bl_le (Q A : Matrix (Fin D) (Fin D) R) : EntryLe (bl Q A) A := fun i j => by
  by_cases h : Cmp Q i j
  · rw [bl_of h]
  · rw [bl_not h]
    exact zero_le _

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem bl_mono (h : EntryLe A B) : EntryLe (bl Q A) (bl Q B) := fun i j => by
  by_cases h1 : Cmp Q i j
  · rw [bl_of h1, bl_of h1]
    exact h i j
  · rw [bl_not h1, bl_not h1]

open Classical in
/-- The number of places that a place reaches. -/
noncomputable def rk (Q : Matrix (Fin D) (Fin D) R) (i : Fin D) : ℕ :=
  (Finset.univ.filter fun j => Rch Q i j).card

theorem rk_pos (hQ : ∀ i, 1 ≤ Q i i) (i : Fin D) : 1 ≤ rk Q i := by
  classical
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Rch.refl hQ i⟩⟩

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem rk_le_card (Q : Matrix (Fin D) (Fin D) R) (i : Fin D) : rk Q i ≤ D := by
  classical
  refine le_trans (Finset.card_le_univ _) ?_
  rw [Fintype.card_fin]

theorem rk_lt (hQ : ∀ i, 1 ≤ Q i i) (h : Rch Q i j) (h' : ¬ Rch Q j i) : rk Q j < rk Q i := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨i, ?_, ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans hQ (Finset.mem_filter.1 hk).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Rch.refl hQ i⟩
  · exact fun hi => h' (Finset.mem_filter.1 hi).2

theorem sr_pow_pos (hQ : ∀ i, 1 ≤ Q i i) (hA : Tri Q A) (n : ℕ) :
    ∀ i j, 0 < ((sr Q A) ^ n) i j → rk Q j + n ≤ rk Q i := by
  induction n with
  | zero =>
    intro i j h
    have hij : i = j := by
      by_contra hij
      rw [pow_zero, Matrix.one_apply_ne hij] at h
      exact lt_irrefl 0 h
    rw [hij, add_zero]
  | succ n ih =>
    intro i j h
    rw [pow_succ] at h
    obtain ⟨k, h1, h2⟩ := mul_pos_entry.1 h
    have h5 : ¬ Cmp Q k j := fun h6 => by
      rw [sr_of h6] at h2
      exact lt_irrefl 0 h2
    rw [sr_not h5] at h2
    have h6 := hA k j h2
    have h7 := rk_lt hQ h6 fun h8 => h5 ⟨h6, h8⟩
    have h8 := ih i k h1
    omega

theorem sr_pow_zero (hQ : ∀ i, 1 ≤ Q i i) (hA : Tri Q A) : (sr Q A) ^ D = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_contra h
  have h1 := sr_pow_pos hQ hA D i j (pos_iff_ne_zero.2 h)
  have h2 := rk_pos hQ j
  have h3 := rk_le_card Q i
  omega

end Reachable

/-! ## Powers of a sum -/

section Expand

variable {R : Type*} [Semiring R]

theorem pow_expand_left (E N : R) (n : ℕ) :
    (E + N) ^ n = ∑ k ∈ Finset.range n, N ^ k * E * (E + N) ^ (n - 1 - k) + N ^ n := by
  induction n with
  | zero => rw [Finset.sum_range_zero, zero_add, pow_zero, pow_zero]
  | succ n ih =>
    have h : ∑ k ∈ Finset.range (n + 1), N ^ k * E * (E + N) ^ (n + 1 - 1 - k) =
        N * ∑ k ∈ Finset.range n, N ^ k * E * (E + N) ^ (n - 1 - k) + E * (E + N) ^ n := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
      rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega, pow_succ']
      simp only [mul_assoc]
    calc (E + N) ^ (n + 1) = E * (E + N) ^ n + N * (E + N) ^ n := by rw [pow_succ', add_mul]
      _ = E * (E + N) ^ n + N * (∑ k ∈ Finset.range n, N ^ k * E * (E + N) ^ (n - 1 - k) + N ^ n) := by
        rw [← ih]
      _ = _ := by
        rw [h, mul_add, pow_succ' N]
        abel

theorem pow_expand_right (E N : R) (n : ℕ) :
    (E + N) ^ n = ∑ k ∈ Finset.range n, (E + N) ^ (n - 1 - k) * E * N ^ k + N ^ n := by
  induction n with
  | zero => rw [Finset.sum_range_zero, zero_add, pow_zero, pow_zero]
  | succ n ih =>
    have h : ∑ k ∈ Finset.range (n + 1), (E + N) ^ (n + 1 - 1 - k) * E * N ^ k =
        (∑ k ∈ Finset.range n, (E + N) ^ (n - 1 - k) * E * N ^ k) * N + (E + N) ^ n * E := by
      rw [Finset.sum_range_succ', Finset.sum_mul, pow_zero, mul_one]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
      rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega, pow_succ]
      simp only [mul_assoc]
    calc (E + N) ^ (n + 1) = (E + N) ^ n * E + (E + N) ^ n * N := by rw [pow_succ, mul_add]
      _ = (E + N) ^ n * E + (∑ k ∈ Finset.range n, (E + N) ^ (n - 1 - k) * E * N ^ k + N ^ n) * N := by
        rw [← ih]
      _ = _ := by
        rw [h, add_mul, pow_succ N]
        abel

end Expand

/-! ## Idempotents and their traces -/

section Idempotent

variable {D : ℕ}

/-- The trace of an idempotent matrix over a field of characteristic zero is a natural number, and zero only
for the zero matrix. -/
theorem idem_trace {F : Type*} [Field F] [CharZero F] {X : Matrix (Fin D) (Fin D) F} (h : X * X = X) :
    ∃ r : ℕ, X.trace = r ∧ (r = 0 → X = 0) := by
  have hf : IsIdempotentElem (Matrix.toLin' X) := by
    show Matrix.toLin' X * Matrix.toLin' X = Matrix.toLin' X
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have h1 := (LinearMap.isProj_range_iff_isIdempotentElem (Matrix.toLin' X)).2 hf
  have h2 := h1.trace
  have h3 : LinearMap.trace F (Fin D → F) (Matrix.toLin' X) = X.trace := by
    rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin D)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  refine ⟨Module.finrank F (LinearMap.range (Matrix.toLin' X)), by rw [← h3, h2], fun h0 => ?_⟩
  have h4 : LinearMap.range (Matrix.toLin' X) = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h5 : Matrix.toLin' X = 0 := LinearMap.range_eq_bot.1 h4
  exact Matrix.toLin'.injective (h5.trans (map_zero _).symm)

/-- The matrix over the rational numbers. -/
def qm (A : Matrix (Fin D) (Fin D) ℕ) : Matrix (Fin D) (Fin D) ℚ := (Nat.castRingHom ℚ).mapMatrix A

theorem qm_mul (A B : Matrix (Fin D) (Fin D) ℕ) : qm (A * B) = qm A * qm B := map_mul _ _ _

theorem qm_trace (A : Matrix (Fin D) (Fin D) ℕ) : (qm A).trace = ((A.trace : ℕ) : ℚ) := by
  show ∑ i, (A i i : ℚ) = ((∑ i, A i i : ℕ) : ℚ)
  rw [Nat.cast_sum]

theorem qm_inj {A B : Matrix (Fin D) (Fin D) ℕ} (h : qm A = qm B) : A = B := by
  ext i j
  have h1 : (A i j : ℚ) = (B i j : ℚ) := congrFun (congrFun h i) j
  exact_mod_cast h1

theorem idem_sub {E F : Matrix (Fin D) (Fin D) ℕ} (hE : E * E = E) (hF : F * F = F) (h1 : E * F = F)
    (h2 : F * E = F) : (qm E - qm F) * (qm E - qm F) = qm E - qm F := by
  have e1 : qm E * qm E = qm E := by rw [← qm_mul, hE]
  have e2 : qm F * qm F = qm F := by rw [← qm_mul, hF]
  have e3 : qm E * qm F = qm F := by rw [← qm_mul, h1]
  have e4 : qm F * qm E = qm F := by rw [← qm_mul, h2]
  rw [sub_mul, mul_sub, mul_sub, e1, e2, e3, e4, sub_self, sub_zero]

/-- The drop of the trace. -/
theorem trace_drop {E F : Matrix (Fin D) (Fin D) ℕ} (hE : E * E = E) (hF : F * F = F) (h1 : E * F = F)
    (h2 : F * E = F) (hne : E ≠ F) : F.trace + 1 ≤ E.trace := by
  obtain ⟨r, h4, h5⟩ := idem_trace (idem_sub hE hF h1 h2)
  have h6 : r ≠ 0 := fun h0 => hne (qm_inj (sub_eq_zero.1 (h5 h0)))
  rw [Matrix.trace_sub, qm_trace, qm_trace] at h4
  have h7 : ((E.trace : ℕ) : ℚ) = ((F.trace + r : ℕ) : ℚ) := by
    push_cast
    linarith
  have h8 : E.trace = F.trace + r := by exact_mod_cast h7
  omega

/-- The first idempotent. An idempotent matrix over the natural numbers with a trace of at most one
is zero or the product of a column and a row. -/
theorem idem_rank_one {E : Matrix (Fin D) (Fin D) ℕ} (hE : E * E = E) (ht : E.trace ≤ 1) :
    E = 0 ∨ ∃ z, ∀ i j, E i j = E i z * E z j := by
  rcases Nat.eq_zero_or_pos E.trace with h0 | h0
  · left
    obtain ⟨r, h2, h3⟩ := idem_trace (show qm E * qm E = qm E by rw [← qm_mul, hE])
    rw [qm_trace, h0] at h2
    have h4 : r = 0 := by exact_mod_cast h2.symm
    refine qm_inj ((h3 h4).trans ?_)
    exact (map_zero (Nat.castRingHom ℚ).mapMatrix).symm
  · right
    have h1 : E.trace = 1 := le_antisymm ht h0
    have h2 : ∑ i, E i i = 1 := h1
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => E i i)
      (by rw [h2]; exact one_ne_zero)
    have hz1 : E z z = 1 := by
      have h3 : E z z ≤ ∑ i, E i i :=
        Finset.single_le_sum (f := fun i => E i i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      have h4 := Nat.pos_of_ne_zero hz
      simp only at h4
      omega
    have hzz : ∑ k, E z k * E k z = 1 := by
      have h := congrFun (congrFun hE z) z
      rwa [Matrix.mul_apply, hz1] at h
    let G : Matrix (Fin D) (Fin D) ℕ := Matrix.of fun i j => E i z * E z j
    have e1 : E * G = G := by
      ext i j
      rw [Matrix.mul_apply]
      show ∑ k, E i k * (E k z * E z j) = E i z * E z j
      have h := congrFun (congrFun hE i) z
      rw [Matrix.mul_apply] at h
      calc ∑ k, E i k * (E k z * E z j) = (∑ k, E i k * E k z) * E z j := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
        _ = E i z * E z j := by rw [h]
    have e2 : G * E = G := by
      ext i j
      rw [Matrix.mul_apply]
      show ∑ k, E i z * E z k * E k j = E i z * E z j
      have h := congrFun (congrFun hE z) j
      rw [Matrix.mul_apply] at h
      calc ∑ k, E i z * E z k * E k j = E i z * ∑ k, E z k * E k j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = E i z * E z j := by rw [h]
    have e3 : G * G = G := by
      ext i j
      rw [Matrix.mul_apply]
      show ∑ k, E i z * E z k * (E k z * E z j) = E i z * E z j
      calc ∑ k, E i z * E z k * (E k z * E z j) = E i z * (∑ k, E z k * E k z) * E z j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = E i z * E z j := by rw [hzz, mul_one]
    obtain ⟨r, h5, h6⟩ := idem_trace (idem_sub hE e3 e1 e2)
    have h7 : G.trace = 1 := by
      show ∑ i, E i z * E z i = 1
      rw [← hzz]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h8 : r = 0 := by
      rw [Matrix.trace_sub, qm_trace, qm_trace, h7, h1, sub_self] at h5
      exact_mod_cast h5.symm
    have h9 : E = G := qm_inj (sub_eq_zero.1 (h6 h8))
    exact ⟨z, fun i j => congrFun (congrFun h9 i) j⟩

end Idempotent

section Step

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {D : ℕ}
  {Q A B : Matrix (Fin D) (Fin D) R}

/-- Two matrices with the same idempotent part: the power `D` of the first one is not lowered by a
factor of the second one between two copies. -/
theorem drop_step (hQ : ∀ i, 1 ≤ Q i i) (hA : Tri Q A) (hAB : bl Q A = bl Q B)
    (hE : bl Q A * bl Q A = bl Q A) : EntryLe (A ^ D) (A ^ D * B * A ^ D) := by
  obtain ⟨E, hEd⟩ : ∃ E, E = bl Q A := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = sr Q A := ⟨_, rfl⟩
  have hA' : E + N = A := by rw [hEd, hNd, ← bl_add_sr]
  have hN : N ^ D = 0 := by rw [hNd, sr_pow_zero hQ hA]
  have hEA : EntryLe E A := by
    rw [hEd]
    exact bl_le Q A
  have hEB : EntryLe E B := by
    rw [hEd, hAB]
    exact bl_le Q B
  rw [← hEd] at hE
  have hEp : ∀ n, E ^ (n + 1) = E := fun n => IsIdempotentElem.pow_succ_eq n hE
  have ex : ∑ k ∈ Finset.range D, N ^ k * E * A ^ (D - 1 - k) = A ^ D := by
    have h := pow_expand_left E N D
    rw [hA', hN, add_zero] at h
    exact h.symm
  have hS : EntryLe (∑ k ∈ Finset.range D, N ^ k * E) (A ^ D) := by
    rw [← ex]
    refine entryLe_sum fun k _ => ?_
    have h2 : N ^ k * E * E ^ (D - 1 - k) = N ^ k * E := by rw [mul_assoc, ← pow_succ', hEp]
    have h3 := (EntryLe.refl (N ^ k * E)).mul (hEA.pow (D - 1 - k))
    rwa [h2] at h3
  have hEAD : ∀ k ∈ Finset.range D, EntryLe (E * A ^ (D - 1 - k)) (E * A ^ D) := fun k hk => by
    have hk := Finset.mem_range.1 hk
    have h1 : A ^ (k + 1) * A ^ (D - 1 - k) = A ^ D := by
      rw [← pow_add]
      congr 1
      omega
    have h3 := hEA.pow (k + 1)
    rw [hEp] at h3
    have h4 := (EntryLe.refl E).mul (h3.mul (EntryLe.refl (A ^ (D - 1 - k))))
    rwa [← mul_assoc E E, hE, h1] at h4
  have h5 : EntryLe (A ^ D) ((∑ k ∈ Finset.range D, N ^ k * E) * A ^ D) := by
    have h6 : EntryLe (∑ k ∈ Finset.range D, N ^ k * E * A ^ (D - 1 - k))
        (∑ k ∈ Finset.range D, N ^ k * E * A ^ D) := entryLe_sum fun k hk => by
      rw [mul_assoc, mul_assoc]
      exact (EntryLe.refl _).mul (hEAD k hk)
    rwa [ex, ← Finset.sum_mul] at h6
  have h8 : (∑ k ∈ Finset.range D, N ^ k * E) * E = ∑ k ∈ Finset.range D, N ^ k * E := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hE]
  have h9 := (hS.mul hEB).mul (EntryLe.refl (A ^ D))
  rw [h8] at h9
  exact h5.trans h9

end Step

section RankOne

variable {D : ℕ} {Q A B : Matrix (Fin D) (Fin D) ℕ}

/-- A matrix with an idempotent part of trace at most one: its power `2 * D` is the product of a
column and a row over the natural numbers. -/
theorem pow_rank_one (hQ : ∀ i, 1 ≤ Q i i) (hA : Tri Q A) (hE : bl Q A * bl Q A = bl Q A)
    (ht : (bl Q A).trace ≤ 1) : ∃ v w : Fin D → ℕ, ∀ i j, (A ^ (2 * D)) i j = v i * w j := by
  obtain ⟨E, hEd⟩ : ∃ E, E = bl Q A := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = sr Q A := ⟨_, rfl⟩
  have hA' : E + N = A := by rw [hEd, hNd, ← bl_add_sr]
  have hN : N ^ D = 0 := by rw [hNd, sr_pow_zero hQ hA]
  rw [← hEd] at hE ht
  have left : ∑ k ∈ Finset.range D, N ^ k * E * A ^ (D - 1 - k) = A ^ D := by
    have h := pow_expand_left E N D
    rw [hA', hN, add_zero] at h
    exact h.symm
  have right : ∑ k ∈ Finset.range D, A ^ (D - 1 - k) * E * N ^ k = A ^ D := by
    have h := pow_expand_right E N D
    rw [hA', hN, add_zero] at h
    exact h.symm
  rcases idem_rank_one hE ht with h0 | ⟨z, hz⟩
  · refine ⟨0, 0, fun i j => ?_⟩
    have h1 : A ^ D = 0 := by
      rw [← left]
      exact Finset.sum_eq_zero fun k _ => by rw [h0, mul_zero, zero_mul]
    rw [two_mul, pow_add, h1, zero_mul]
    rfl
  · have key : ∀ m, E * A ^ m * E = E := by
      intro m
      induction m with
      | zero => rw [pow_zero, mul_one, hE]
      | succ m ih =>
        have h1 : E * N * (A ^ m * E) = 0 := by
          ext i j
          rw [Matrix.zero_apply]
          by_contra h2
          obtain ⟨b, h3, h4⟩ := mul_pos_entry.1 (Nat.pos_of_ne_zero h2)
          obtain ⟨a, h5, h6⟩ := mul_pos_entry.1 h3
          obtain ⟨c, h7, h8⟩ := mul_pos_entry.1 h4
          have h9 : E z a ≠ 0 := fun h => by
            rw [hz i a, h, mul_zero] at h5
            exact lt_irrefl 0 h5
          have h10 : E c z ≠ 0 := fun h => by
            rw [hz c j, h, zero_mul] at h8
            exact lt_irrefl 0 h8
          have h11 : Cmp Q z a := by
            by_contra h
            exact h9 (by rw [hEd]; exact bl_not h)
          have h12 : Cmp Q c z := by
            by_contra h
            exact h10 (by rw [hEd]; exact bl_not h)
          have h13 : ¬ Cmp Q a b := fun h => by
            rw [hNd, sr_of h] at h6
            exact lt_irrefl 0 h6
          rw [hNd, sr_not h13] at h6
          exact h13 ⟨hA a b h6, ((hA.pow hQ m) b c h7).trans hQ (h12.1.trans hQ h11.1)⟩
        calc E * A ^ (m + 1) * E = E * (E + N) * (A ^ m * E) := by
              rw [hA', pow_succ']
              simp only [mul_assoc]
          _ = E * E * (A ^ m * E) + E * N * (A ^ m * E) := by rw [mul_add, add_mul]
          _ = E * A ^ m * E := by rw [h1, add_zero, hE, mul_assoc]
          _ = E := ih
    obtain ⟨U, hU⟩ : ∃ U, U = ∑ k ∈ Finset.range D, N ^ k := ⟨_, rfl⟩
    have h1 : A ^ (2 * D) = U * E * U := by
      calc A ^ (2 * D) = A ^ D * A ^ D := by rw [two_mul, pow_add]
        _ = (∑ k ∈ Finset.range D, N ^ k * E * A ^ (D - 1 - k)) *
            ∑ k ∈ Finset.range D, A ^ (D - 1 - k) * E * N ^ k := by rw [left, right]
        _ = ∑ k ∈ Finset.range D, ∑ l ∈ Finset.range D, N ^ k * E * N ^ l := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have h2 : N ^ k * E * A ^ (D - 1 - k) * (A ^ (D - 1 - l) * E * N ^ l) =
                N ^ k * (E * A ^ (D - 1 - k + (D - 1 - l)) * E) * N ^ l := by
              rw [pow_add]
              simp only [mul_assoc]
            rw [h2, key]
        _ = U * E * U := by rw [← Finset.sum_mul_sum, ← Finset.sum_mul, hU]
    refine ⟨fun i => (U * E) i z, fun j => (E * U) z j, fun i j => ?_⟩
    have h2 : ∀ b, (U * E) i b = (U * E) i z * E z b := fun b => by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [hz a b, mul_assoc]
    show (A ^ (2 * D)) i j = (U * E) i z * (E * U) z j
    rw [h1, Matrix.mul_apply (M := U * E), Matrix.mul_apply (M := E) (N := U), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [h2 b, mul_assoc]

end RankOne

/-! ## Linear functions from a word of rank one -/

section Functional

variable {D : ℕ}

/-- The word of a word over the letters of the small system: the word `π` in front of each letter and at
the end. -/
def thr (π : List ℕ) (cx : ℕ → ℕ) (w : List ℕ) : List ℕ := w.flatMap (fun x => π ++ [cx x]) ++ π

theorem thr_nil (π : List ℕ) (cx : ℕ → ℕ) : thr π cx [] = π := rfl

theorem thr_cons (π : List ℕ) (cx : ℕ → ℕ) (x : ℕ) (w : List ℕ) :
    thr π cx (x :: w) = π ++ (cx x :: thr π cx w) := by
  unfold thr
  rw [List.flatMap_cons, List.append_assoc, List.append_assoc]
  rfl

variable {I : Interpretation ℕ strSig D} {π : List ℕ} {v w : Fin D → ℕ}

/-- The values. -/
theorem eval_thr (hπ : ∀ i j, matW (lmat I) π i j = v i * w j) (cx : ℕ → ℕ) (W : List ℕ)
    (α : Unit → Fin D → ℕ) (i : Fin D) : I.eval α (strT (thr π cx W)) i =
      v i * linVal (fun x => ∑ j, w j * (lmat I (cx x) *ᵥ v) j)
        (fun x => ∑ j, w j * ((lmat I (cx x) *ᵥ wvec I π) j + lvec I (cx x) j)) W (∑ j, w j * α () j) +
      wvec I π i := by
  have hv : ∀ (y : Fin D → ℕ) i, (matW (lmat I) π *ᵥ y) i = v i * ∑ j, w j * y j := fun y i => by
    show ∑ j, matW (lmat I) π i j * y j = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hπ, mul_assoc]
  induction W generalizing i with
  | nil =>
    rw [thr_nil, eval_strT, Pi.add_apply, hv]
    rfl
  | cons x W ih =>
    rw [thr_cons, eval_strT_append, eval_strT, Pi.add_apply, hv]
    refine congrArg (fun n => v i * n + wvec I π i) ?_
    obtain ⟨L, hL⟩ : ∃ L, L = linVal (fun x => ∑ j, w j * (lmat I (cx x) *ᵥ v) j)
        (fun x => ∑ j, w j * ((lmat I (cx x) *ᵥ wvec I π) j + lvec I (cx x) j)) W (∑ j, w j * α () j) :=
      ⟨_, rfl⟩
    show ∑ j, w j * I.eval α (strT (cx x :: thr π cx W)) j =
      (∑ j, w j * (lmat I (cx x) *ᵥ v) j) * linVal _ _ W _ +
        ∑ j, w j * ((lmat I (cx x) *ᵥ wvec I π) j + lvec I (cx x) j)
    rw [← hL, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : I.eval α (strT (thr π cx W)) = L • v + wvec I π := by
      funext i
      rw [ih, ← hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm L]
    rw [eval_strT_cons, h1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- An interpretation of dimension `D` with a word `π` of rank one that orients all rules with `π`
in front of each letter and at the end gives linear functions that orient the rules. -/
theorem linear_of_rank_one (hπ : ∀ i j, matW (lmat I) π i j = v i * w j) (cx : ℕ → ℕ) {J : Set (Fin D)}
    {δ : ℕ} (hδ : 0 < δ) {rs : List (List ℕ × List ℕ)}
    (h : ∀ ρ ∈ rs, I.Orients J δ (strT (thr π cx ρ.1)) (strT (thr π cx ρ.2))) :
    ∃ m c : ℕ → ℕ, ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x := by
  refine ⟨fun x => ∑ j, w j * (lmat I (cx x) *ᵥ v) j,
    fun x => ∑ j, w j * ((lmat I (cx x) *ᵥ wvec I π) j + lvec I (cx x) j), fun ρ hρ x => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fun x => ∑ j, w j * (lmat I (cx x) *ᵥ v) j := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = fun x => ∑ j, w j * ((lmat I (cx x) *ᵥ wvec I π) j + lvec I (cx x) j) := ⟨_, rfl⟩
  have key : ∀ α : Unit → Fin D → ℕ,
      linVal m c ρ.2 (∑ j, w j * α () j) < linVal m c ρ.1 (∑ j, w j * α () j) := fun α => by
    obtain ⟨i, _, hi⟩ := (h ρ hρ α).2
    rw [eval_thr hπ, eval_thr hπ, ← hm, ← hc] at hi
    by_contra h1
    have h2 := Nat.mul_le_mul_left (v i) (not_lt.1 h1)
    omega
  rw [← hm, ← hc]
  by_cases hw : ∀ j, w j = 0
  · -- the row vector is zero, and all values are zero
    have hz : ∀ W : List ℕ, linVal m c W 0 = 0 := fun W => by
      induction W with
      | nil => rfl
      | cons a W ih =>
        show m a * linVal m c W 0 + c a = 0
        rw [ih, mul_zero, zero_add, hc]
        exact Finset.sum_eq_zero fun j _ => by rw [hw j, zero_mul]
    have h1 := key fun _ _ => 0
    rw [show ∑ j, w j * (fun _ _ => 0 : Unit → Fin D → ℕ) () j = 0 from
      Finset.sum_eq_zero fun j _ => mul_zero _, hz, hz] at h1
    exact absurd h1 (lt_irrefl 0)
  · push_neg at hw
    obtain ⟨z, hz⟩ := hw
    have h1 : ∀ n, linVal m c ρ.2 (w z * n) < linVal m c ρ.1 (w z * n) := fun n => by
      have h2 := key fun _ => Pi.single z n
      have h3 : ∑ j, w j * (Pi.single z n : Fin D → ℕ) j = w z * n := by
        rw [Finset.sum_eq_single z (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          fun h => absurd (Finset.mem_univ z) h, Pi.single_eq_same]
      rwa [h3] at h2
    have h0 := h1 0
    rw [mul_zero] at h0
    have h4 : (ρ.2.map m).prod ≤ (ρ.1.map m).prod := by
      by_contra h5
      have h6 := h1 (linVal m c ρ.1 0)
      rw [linVal_eq m c ρ.2, linVal_eq m c ρ.1 (w z * _)] at h6
      have h7 : 1 ≤ w z := Nat.pos_of_ne_zero hz
      have h8 : ((ρ.1.map m).prod + 1) * (w z * linVal m c ρ.1 0) ≤
          (ρ.2.map m).prod * (w z * linVal m c ρ.1 0) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (not_le.1 h5))
      have h9 : linVal m c ρ.1 0 ≤ w z * linVal m c ρ.1 0 := Nat.le_mul_of_pos_left _ h7
      rw [add_mul, one_mul] at h8
      omega
    rw [linVal_eq m c ρ.2, linVal_eq m c ρ.1 x]
    have h5 := Nat.mul_le_mul_right x h4
    omega

end Functional

/-! ## The system -/

section System

theorem matW_rep {R : Type*} [CommSemiring R] {D : ℕ} (M : ℕ → Matrix (Fin D) (Fin D) R) (w : List ℕ) (n : ℕ) :
    matW M (rep w n) = matW M w ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    show matW M (rep w n ++ w) = _
    rw [matW_append, ih, pow_succ]

/-- The word of the projection with the number `i`: one letter for `i ≤ d`, the empty word for `i = d + 1`. -/
def pw (d i : ℕ) : List ℕ := if i ≤ d then [5 + i] else []

/-- The number of a letter of the small system. -/
def cX (d x : ℕ) : ℕ := d + 6 + x

/-- The word of rank one. -/
def piW (d : ℕ) : List ℕ := rep (pw d 1) (2 * (d + 1))

/-- Two rules for an equation. The letter `e` has the number `0`. -/
def eqR (u v : List ℕ) : List (List ℕ × List ℕ) := [(u ++ [0], v), (v ++ [0], u)]

/-- The rules for the projection with the number `i`. The letters `s`, `t`, `q` have the numbers `3`, `4`,
`5`. -/
def chR (d i : ℕ) : List (List ℕ × List ℕ) :=
  ([5], pw d i) :: (3 :: (rep (pw d (i + 1)) (d + 1) ++ [4]),
      3 :: (rep (pw d (i + 1)) (d + 1) ++ (pw d i ++ (rep (pw d (i + 1)) (d + 1) ++ [4])))) ::
    (eqR (pw d i ++ pw d i) (pw d i) ++ (eqR (pw d i ++ pw d (i + 1)) (pw d i) ++
      eqR (pw d (i + 1) ++ pw d i) (pw d i)))

/-- The rules with a fixed number of letters and the rule that compares two traces. The letters `a`, `c`
have the numbers `1`, `2`. -/
def fixR (d : ℕ) : List (List ℕ × List ℕ) :=
  [([5], []), ([5], [0]), ([0], []), ([1], []), ([2], []),
   (1 :: (rep [5] (d + 1) ++ [2]), 2 :: 1 :: (rep [5] (d + 1) ++ [0]))]

/-- The system for the dimension `d + 1`. -/
def liftSys (d : ℕ) (rs : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  fixR d ++ ((List.range d).flatMap (fun i => chR d (i + 1)) ++
    rs.map fun r => (thr (piW d) (cX d) r.1, thr (piW d) (cX d) r.2))

variable {d : ℕ} {rs : List (List ℕ × List ℕ)}

theorem mem_fixR {ρ : List ℕ × List ℕ} (h : ρ ∈ fixR d) : ρ ∈ liftSys d rs := List.mem_append_left _ h

theorem mem_chR {ρ : List ℕ × List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d) (h : ρ ∈ chR d i) :
    ρ ∈ liftSys d rs :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2
    ⟨i - 1, List.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel h1]⟩))

theorem mem_thr {ρ : List ℕ × List ℕ} (h : ρ ∈ rs) :
    (thr (piW d) (cX d) ρ.1, thr (piW d) (cX d) ρ.2) ∈ liftSys d rs :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨ρ, h, rfl⟩))

theorem not_orients_of_le {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {D : ℕ} {I : Interpretation R strSig D} {J : Set (Fin D)} {δ : R} (hδ : 0 < δ)
    {l r : List ℕ} (h : ∀ i, wvec I l i ≤ wvec I r i) : ¬ I.Orients J δ (strT l) (strT r) := fun ho => by
  obtain ⟨i, _, hi⟩ := (ho 0).2
  rw [eval_strT, eval_strT] at hi
  simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at hi
  exact absurd (lt_of_lt_of_le (lt_add_of_pos_right _ hδ) hi) (not_lt.2 (h i))

theorem mulVec_le {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {D : ℕ} {A B : Matrix (Fin D) (Fin D) R} (h : EntryLe A B) {x y : Fin D → R}
    (hxy : ∀ j, x j ≤ y j) (i : Fin D) : (A *ᵥ x) i ≤ (B *ᵥ y) i := by
  show ∑ j, A i j * x j ≤ ∑ j, B i j * y j
  exact Finset.sum_le_sum fun j _ => mul_le_mul (h i j) (hxy j) (zero_le _) (zero_le _)

/-- The transfer. An interpretation of dimension `d + 1` over the natural numbers that orients the
system for this dimension gives linear functions that orient the small system. -/
theorem linear_of_lift {J : Set (Fin (d + 1))} {δ : ℕ} (hδ : 0 < δ) {I : Interpretation ℕ strSig (d + 1)}
    (h : ∀ ρ ∈ liftSys d rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ m c : ℕ → ℕ, ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x := by
  obtain ⟨M, hM⟩ : ∃ M, M = lmat I := ⟨_, rfl⟩
  have hle : ∀ l r, (l, r) ∈ liftSys d rs → EntryLe (matW M r) (matW M l) := fun l r hr => by
    rw [hM]
    exact matW_le_of_weak (h _ hr).weak
  have hQ1 : EntryLe 1 (M 5) := by
    have h1 := hle [5] [] (mem_fixR (by simp [fixR]))
    rwa [matW_single, matW_nil] at h1
  have hQ0 : EntryLe (M 0) (M 5) := by
    have h1 := hle [5] [0] (mem_fixR (by simp [fixR]))
    rwa [matW_single, matW_single] at h1
  have h01 : EntryLe 1 (M 0) := by
    have h1 := hle [0] [] (mem_fixR (by simp [fixR]))
    rwa [matW_single, matW_nil] at h1
  have h11 : EntryLe 1 (M 1) := by
    have h1 := hle [1] [] (mem_fixR (by simp [fixR]))
    rwa [matW_single, matW_nil] at h1
  have h21 : EntryLe 1 (M 2) := by
    have h1 := hle [2] [] (mem_fixR (by simp [fixR]))
    rwa [matW_single, matW_nil] at h1
  have htr : EntryLe (M 2 * (M 1 * (M 5 ^ (d + 1) * M 0))) (M 1 * (M 5 ^ (d + 1) * M 2)) := by
    have h1 := hle (1 :: (rep [5] (d + 1) ++ [2])) (2 :: 1 :: (rep [5] (d + 1) ++ [0]))
      (mem_fixR (by simp [fixR]))
    simp only [matW_cons, matW_append, matW_rep, matW_nil, mul_one] at h1
    exact h1
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = M 5 := ⟨_, rfl⟩
  rw [← hQd] at hQ1 hQ0 htr
  have hQ : ∀ i, 1 ≤ Q i i := fun i => by
    have h1 := hQ1 i i
    rwa [Matrix.one_apply_eq] at h1
  -- the letter `e` has the matrix one between places that reach each other
  have hM0 : bl Q (M 0) = 1 := by
    ext i j
    by_cases hij : Cmp Q i j
    · rw [bl_of hij]
      by_contra hne
      have h1 : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i j + 1 ≤ M 0 i j :=
        Nat.succ_le_of_lt (lt_of_le_of_ne (h01 i j) fun h => hne h.symm)
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = M 2 * M 1 * Q ^ (d + 1) := ⟨_, rfl⟩
      have h2 : 1 ≤ Z j i := by
        have h3 : EntryLe (1 * 1 * Q ^ (d + 1)) Z := by
          rw [hZ]
          exact (h21.mul h11).mul (EntryLe.refl _)
        rw [one_mul, one_mul] at h3
        exact le_trans (Nat.succ_le_of_lt hij.2) (h3 j i)
      have h4 : (Z * M 0).trace ≤ Z.trace := by
        have h5 : M 2 * (M 1 * (Q ^ (d + 1) * M 0)) = Z * M 0 := by
          rw [hZ]
          simp only [mul_assoc]
        have h6 : (M 1 * (Q ^ (d + 1) * M 2)).trace = Z.trace := by
          rw [← mul_assoc, Matrix.trace_mul_comm, hZ, mul_assoc]
        rw [h5] at htr
        rw [← h6]
        exact Finset.sum_le_sum fun k _ => htr k k
      have h7 : (Z * 1).trace < (Z * M 0).trace := by
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · show (Z * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) k k ≤ (Z * M 0) k k
          exact ((EntryLe.refl Z).mul h01) k k
        · show (Z * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) j j < (Z * M 0) j j
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_lt_sum (fun l _ => Nat.mul_le_mul_left _ (h01 l j)) ⟨i, Finset.mem_univ i, ?_⟩
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_succ_le h1) h2
      rw [mul_one] at h7
      exact absurd h4 (not_le.2 h7)
    · rw [bl_not hij, Matrix.one_apply_ne]
      rintro rfl
      exact hij ⟨Rch.refl hQ i, Rch.refl hQ i⟩
  have hT0 : Tri Q (M 0) := tri_of_le hQ hQ0
  have hTp : ∀ i, 1 ≤ i → Tri Q (matW M (pw d i)) := fun i hi => by
    by_cases h1 : i ≤ d
    · refine tri_of_le hQ ?_
      have h2 := hle [5] (pw d i) (mem_chR hi h1 List.mem_cons_self)
      rwa [matW_single, ← hQd] at h2
    · rw [pw, if_neg h1, matW_nil]
      exact tri_one hQ
  have heq : ∀ u v : List ℕ, Tri Q (matW M u) → Tri Q (matW M v) → (∀ ρ ∈ eqR u v, ρ ∈ liftSys d rs) →
      bl Q (matW M u) = bl Q (matW M v) := fun u v hu hv hr => by
    have h1 := bl_mono (Q := Q) (hle _ _ (hr (u ++ [0], v) List.mem_cons_self))
    have h2 := bl_mono (Q := Q) (hle _ _ (hr (v ++ [0], u) (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [matW_append, matW_single, bl_mul hQ hu hT0, hM0, mul_one] at h1
    rw [matW_append, matW_single, bl_mul hQ hv hT0, hM0, mul_one] at h2
    exact EntryLe.antisymm h2 h1
  obtain ⟨E, hEd⟩ : ∃ E : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ, E = fun i => bl Q (matW M (pw d i)) :=
    ⟨_, rfl⟩
  have hEl : E (d + 1) = 1 := by
    rw [hEd]
    show bl Q (matW M (pw d (d + 1))) = 1
    rw [pw, if_neg (Nat.not_succ_le_self d), matW_nil, bl_one hQ]
  have rel : ∀ i, 1 ≤ i → i ≤ d → E i * E i = E i ∧ E i * E (i + 1) = E i ∧ E (i + 1) * E i = E i := by
    intro i h1 h2
    have m1 := hTp i h1
    have m2 := hTp (i + 1) (Nat.le_add_left 1 i)
    rw [hEd]
    refine ⟨?_, ?_, ?_⟩
    · show bl Q _ * bl Q _ = bl Q _
      rw [← bl_mul hQ m1 m1, ← matW_append]
      refine heq _ _ (by rw [matW_append]; exact m1.mul hQ m1) m1 fun ρ hρ => mem_chR h1 h2 ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hρ))
    · show bl Q _ * bl Q _ = bl Q _
      rw [← bl_mul hQ m1 m2, ← matW_append]
      refine heq _ _ (by rw [matW_append]; exact m1.mul hQ m2) m1 fun ρ hρ => mem_chR h1 h2 ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ hρ)))
    · show bl Q _ * bl Q _ = bl Q _
      rw [← bl_mul hQ m2 m1, ← matW_append]
      refine heq _ _ (by rw [matW_append]; exact m2.mul hQ m1) m1 fun ρ hρ => mem_chR h1 h2 ?_
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_right _ hρ)))
  have idem : ∀ i, 1 ≤ i → i ≤ d + 1 → E i * E i = E i := fun i h1 h2 => by
    rcases Nat.lt_or_ge i (d + 1) with h3 | h3
    · exact (rel i h1 (by omega)).1
    · rw [show i = d + 1 by omega, hEl, mul_one]
  -- neighbours in the chain are different
  have hne : ∀ i, 1 ≤ i → i ≤ d → E (i + 1) ≠ E i := fun i h1 h2 h3 => by
    have h4 : bl Q (matW M (pw d (i + 1))) * bl Q (matW M (pw d (i + 1))) = bl Q (matW M (pw d (i + 1))) := by
      have h5 := idem (i + 1) (by omega) (by omega)
      rwa [hEd] at h5
    have h5 : bl Q (matW M (pw d (i + 1))) = bl Q (matW M (pw d i)) := by rwa [hEd] at h3
    have h6 := drop_step hQ (hTp (i + 1) (by omega)) h5 h4
    refine not_orients_of_le hδ ?_ (h _ (mem_chR (rs := rs) h1 h2 (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨a, ha⟩ : ∃ a, a = rep (pw d (i + 1)) (d + 1) := ⟨_, rfl⟩
    have h7 : matW M a = matW M (pw d (i + 1)) ^ (d + 1) := by rw [ha, matW_rep]
    rw [← h7, hM] at h6
    show ∀ k, wvec I (3 :: (rep (pw d (i + 1)) (d + 1) ++ [4])) k ≤
      wvec I (3 :: (rep (pw d (i + 1)) (d + 1) ++ (pw d i ++ (rep (pw d (i + 1)) (d + 1) ++ [4])))) k
    rw [← ha]
    intro k
    show (lmat I 3 *ᵥ wvec I (a ++ [4])) k + lvec I 3 k ≤
      (lmat I 3 *ᵥ wvec I (a ++ (pw d i ++ (a ++ [4])))) k + lvec I 3 k
    refine Nat.add_le_add_right (mulVec_le (EntryLe.refl _) (fun j => ?_) k) _
    rw [wvec_append I a, wvec_append I a (pw d i ++ (a ++ [4])), wvec_append I (pw d i), wvec_append I a,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h8 := mulVec_le h6 (fun j => le_refl (wvec I [4] j)) j
    simp only [Pi.add_apply]
    omega
  -- the traces drop
  have tr : ∀ k, k ≤ d → (E (d + 1 - k)).trace + k ≤ d + 1 := fun k => by
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hEl, Matrix.trace_one, Fintype.card_fin]
      exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = d + 1 - (k + 1) := ⟨_, rfl⟩
      rw [show d + 1 - k = i + 1 by omega] at h1
      rw [← hi]
      obtain ⟨r1, r2, r3⟩ := rel i (by omega) (by omega)
      have h2 := trace_drop (idem (i + 1) (by omega) (by omega)) r1 r3 r2 (hne i (by omega) (by omega))
      omega
  have ht : (E 1).trace ≤ 1 := by
    have h1 := tr d le_rfl
    rw [show d + 1 - d = 1 by omega] at h1
    omega
  have h4 := idem 1 le_rfl (by omega)
  rw [hEd] at ht h4
  obtain ⟨v, w, hvw⟩ := pow_rank_one hQ (hTp 1 le_rfl) h4 ht
  have hπ : ∀ i j, matW (lmat I) (piW d) i j = v i * w j := fun i j => by
    rw [← hvw i j, ← hM, piW, matW_rep]
  exact linear_of_rank_one hπ (cX d) hδ fun ρ hρ => h _ (mem_thr hρ)

end System

end ObservationBoundary.Meta.MatrixTermination
