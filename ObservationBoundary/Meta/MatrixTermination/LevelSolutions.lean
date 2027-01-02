/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelStates

set_option autoImplicit false

/-!
# The solution in the weights

Let an automaton be compatible with the system `sys D p` and strict for one of its rules. It has at least `D + 2` states
(`sys_states`). With `D + 2` states the weights contain a solution of the equation of `p` (`solvable_of_states`).

The proof considers the rows of one state `r`. The two rules of a pair of words state equal rows. These rows determine the
upper letters `u_w` up to one factor `α`: the entry of `u_w` is `α` times the value of the word `w`, and the letter `m_x` has the
entry `1 + ν x` for the value `ν x` of the unknown `x`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
  {d D : ℕ} {p : List (List ℕ) × List (List ℕ)}

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A row of `M` equal to a row of the unit matrix takes the same row out of `N` in the product `M * N`. -/
theorem mul_apply_unit_row {M N : Matrix (Fin d) (Fin d) R} {a : Fin d}
    (h : ∀ q, M a q = (1 : Matrix (Fin d) (Fin d) R) a q) (b : Fin d) : (M * N) a b = N a b := by
  have h1 : (M * N) a b = ((1 : Matrix (Fin d) (Fin d) R) * N) a b := by
    simp only [Matrix.mul_apply, h]
  rw [h1, Matrix.one_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A row of `M` that vanishes outside the columns `i` and `r` gives two summands in the product `M * N`. -/
theorem mul_apply_two {M N : Matrix (Fin d) (Fin d) R} {a i r : Fin d} (hir : i ≠ r)
    (h : ∀ q, q ≠ i → q ≠ r → M a q = 0) (b : Fin d) : (M * N) a b = M a i * N i b + M a r * N r b := by
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun q => M a q * N q b) hir]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rw [h q hq.1 hq.2, zero_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- Vanishing columns outside `i` and `r` pass from the factor `N` to the product `M * N`. -/
theorem col_zero_mul (M : Matrix (Fin d) (Fin d) R) {N : Matrix (Fin d) (Fin d) R} {i r : Fin d}
    (h : ∀ a q, q ≠ i → q ≠ r → N a q = 0) : ∀ a q, q ≠ i → q ≠ r → (M * N) a q = 0 := by
  intro a q h1 h2
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [h k q h1 h2, mul_zero]

/-- If the row `i` of the matrix of `o` is the unit row, no rule is strict at `(i, f)`. -/
theorem sys_weak_at {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1))
    (hrow : ∀ q, A 0 i q = (1 : Matrix (Fin d) (Fin d) R) i q) :
    ∀ ρ ∈ sys D p, matW A ρ.1 i f ≤ matW A ρ.2 i f := by
  have hst := stS_weak_at (D := D) hi hf (fun ρ h => hw ρ (stS_subset h)) hrow
  have hO : ∀ (M : Matrix (Fin d) (Fin d) R) (b : Fin d), (A 0 * M) i b = M i b :=
    fun M b => mul_apply_unit_row hrow b
  intro ρ hρ
  rcases sys_cases hρ with h | rfl | ⟨x, w, _, rfl⟩ | ⟨r, hr, hρr⟩
  · exact hst.1 ρ h
  · show matW A [0, 2, 2] i f ≤ matW A [2] i f
    rw [matW_cons, matW_cons, matW_single, hO]
    exact hst.2
  · show matW A ([0, 0] ++ [mL D x, 2]) i f ≤ matW A ([mL D x, 2] ++ [0]) i f
    rw [matW_append A [mL D x, 2] [0], matW_single]
    have h1 : matW A ([0, 0] ++ [mL D x, 2]) = A 0 * (A 0 * matW A [mL D x, 2]) := rfl
    rw [h1, hO, hO]
    calc matW A [mL D x, 2] i f ≤ matW A [mL D x, 2] i f * A 0 f f := le_mul_of_one_le_right' (hf 0)
      _ ≤ (matW A [mL D x, 2] * A 0) i f := mul_le_mul_entry _ _ i f f
  · have hb := mem_sys_pair (D := D) (p := p) hr
    have h1 : ∀ b, matW A r.2 i b ≤ matW A r.1 i b := fun b => by
      have h := hw _ hb.1 i b
      rwa [matW_cons, hO] at h
    have h2 : ∀ b, matW A r.1 i b ≤ matW A r.2 i b := fun b => by
      have h := hw _ hb.2 i b
      rwa [matW_cons, hO] at h
    rcases hρr with rfl | rfl
    · show matW A (0 :: r.1) i f ≤ matW A r.2 i f
      rw [matW_cons, hO]
      exact h2 f
    · show matW A (0 :: r.2) i f ≤ matW A r.1 i f
      rw [matW_cons, hO]
      exact h1 f

/-- **The number of states.** An automaton that is compatible with `sys D p` and strict for one of its rules has at least
`D + 2` states. -/
theorem sys_states {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1)) (hs : ∃ ρ ∈ sys D p, matW A ρ.2 i f < matW A ρ.1 i f) :
    D + 2 ≤ d := by
  have hw' : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1) := fun ρ h => hw ρ (stS_subset h)
  rcases edge_or_unit hi hw' with ⟨r, hri, hr⟩ | hrow
  · by_contra h
    have h1 := (stS_block (D := D) (show d ≤ D + 2 by omega) hi hw' hri hr).1
    omega
  · obtain ⟨ρ, hρ, hlt⟩ := hs
    exact absurd (sys_weak_at hi hf hw hrow ρ hρ) (not_le.2 hlt)

/-! ## The rows of the second state -/

section Rows

variable {A : ℕ → Matrix (Fin d) (Fin d) R}

omit [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A positive factor cancels. -/
theorem cancel_pos {c a b : R} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  le_antisymm (le_of_mul_le_mul_left h.le hc) (le_of_mul_le_mul_left h.ge hc)

/-- The two entries, at the columns `i` and `r`, of a row vector `u` on the states `i` and `r` times the matrix `Y`. -/
def stepRow (Y : Matrix (Fin d) (Fin d) R) (i r : Fin d) (u : R × R) : R × R :=
  (u.1 * Y i i + u.2 * Y r i, u.1 * Y i r + u.2 * Y r r)

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The row `a` of a product `M * Y`, for a row `a` of `M` that vanishes outside the columns `i` and `r`. -/
theorem stepRow_mul {M Y : Matrix (Fin d) (Fin d) R} {a i r : Fin d} (hir : i ≠ r)
    (h : ∀ q, q ≠ i → q ≠ r → M a q = 0) : ((M * Y) a i, (M * Y) a r) = stepRow Y i r (M a i, M a r) := by
  simp only [stepRow, mul_apply_two hir h]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The row `r` of `M` times the word `y₁ k ... yₜ k` is the fold of `stepRow` over the letters `yₛ`, with the matrix of
`yₛ k` in the step `s`. -/
theorem row_flatMap {i r : Fin d} (hir : i ≠ r) (hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0) (ys : List ℕ) :
    ∀ M : Matrix (Fin d) (Fin d) R, (∀ q, q ≠ i → q ≠ r → M r q = 0) →
      ((M * matW A (ys.flatMap fun y => [y, 2])) r i, (M * matW A (ys.flatMap fun y => [y, 2])) r r) =
        ys.foldl (fun u y => stepRow (A y * A 2) i r u) (M r i, M r r) := by
  induction ys with
  | nil => intro M _; simp [matW_nil]
  | cons y ys ih =>
    intro M hM
    have h1 : matW A ((y :: ys).flatMap fun y => [y, 2]) = (A y * A 2) * matW A (ys.flatMap fun y => [y, 2]) := by
      rw [List.flatMap_cons, matW_append, matW_cons, matW_single]
    have h2 : ∀ q, q ≠ i → q ≠ r → (M * (A y * A 2)) r q = 0 :=
      col_zero_mul M (col_zero_mul (A y) hK) r
    rw [h1, ← Matrix.mul_assoc, ih _ h2, List.foldl_cons, stepRow_mul hir hM]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The row `r` of the matrix of the word `br ys`. The fold starts with the row `r` of the matrix of `b k`, one step for
the letter `e` behind it. -/
theorem br_row {i r : Fin d} (hir : i ≠ r) (hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0) (ys : List ℕ) :
    (matW A (br ys) r i, matW A (br ys) r r) =
      ys.foldl (fun u y => stepRow (A y * A 2) i r u)
        (stepRow (A 4 * A 2) i r ((A 3 * A 2) r i, (A 3 * A 2) r r)) := by
  have h1 : matW A (br ys) = (A 3 * A 2) * (A 4 * A 2) * matW A (ys.flatMap fun y => [y, 2]) := by
    simp only [br, matW_cons, Matrix.mul_assoc]
  have h2 : ∀ q, q ≠ i → q ≠ r → ((A 3 * A 2) * (A 4 * A 2)) r q = 0 :=
    col_zero_mul (A 3 * A 2) (col_zero_mul (A 4) hK) r
  rw [h1, row_flatMap hir hK ys _ h2, stepRow_mul hir (col_zero_mul (A 3) hK r)]

/-! ## The letters in the form of `Block` -/

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The row `r` of the matrix of `o` is the unit row. -/
theorem block_row_unit {i r : Fin d} (H : Block A i r) (hri : r ≠ i) :
    ∀ q, A 0 r q = (1 : Matrix (Fin d) (Fin d) R) r q := by
  intro q
  rcases eq_or_ne q r with rfl | hqr
  · rw [H.o_rr, Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne hqr.symm]
  rcases eq_or_ne q i with rfl | hqi
  · exact H.o_ri
  · exact (H.out q hqi hqr).2.1

omit [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The rule `o k k -> k` at `(r, r)` gives the loop of `k` at `r` the weight one. -/
theorem block_k_rr {i r : Fin d} (H : Block A i r) (hri : r ≠ i)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1)) : A 2 r r = 1 := by
  have hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0 := fun a q h1 h2 => (H.out q h1 h2).2.2 a
  have h : matW A [2] r r ≤ matW A [0, 2, 2] r r := hw _ (mem_sys_idem (D := D) (p := p)) r r
  simp only [matW_cons, matW_nil, mul_one] at h
  rw [mul_apply_unit_row (block_row_unit H hri), mul_apply_two hri.symm (hK r), H.k_ri, zero_mul, zero_add] at h
  have h1 : A 2 r r * 1 ≤ A 2 r r * A 2 r r := by rwa [mul_one]
  exact le_antisymm H.k_le (le_of_mul_le_mul_left h1 H.k_pos)

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The two words of a pair have the same row `r`. -/
theorem block_pair_row {i r : Fin d} (H : Block A i r) (hri : r ≠ i)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1)) {s : List ℕ × List ℕ} (hs : s ∈ pairsS D p) (c : Fin d) :
    matW A s.1 r c = matW A s.2 r c := by
  have hb := mem_sys_pair hs
  have h1 : matW A s.2 r c ≤ matW A (0 :: s.1) r c := hw _ hb.1 r c
  have h2 : matW A s.1 r c ≤ matW A (0 :: s.2) r c := hw _ hb.2 r c
  rw [matW_cons A 0, mul_apply_unit_row (block_row_unit H hri)] at h1 h2
  exact le_antisymm h2 h1

omit [Archimedean R] in
/-- The rule `o o m k -> m k o` at `(r, r)`: the word `m k` has no edge from `r` to `i`. -/
theorem block_m_ri {i r : Fin d} (H : Block A i r) (hri : r ≠ i) (hr : 0 < A 0 i r)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1)) {x : ℕ} {w : List ℕ} (hxw : x :: w ∈ words p) :
    (A (mL D x) * A 2) r i = 0 := by
  have hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0 := fun a q h1 h2 => (H.out q h1 h2).2.2 a
  have h : matW A [mL D x, 2, 0] r r ≤ matW A [0, 0, mL D x, 2] r r := hw _ (mem_sys_shift hxw) r r
  have h1 : matW A [mL D x, 2, 0] = (A (mL D x) * A 2) * A 0 := by
    simp only [matW_cons, matW_nil, mul_one, Matrix.mul_assoc]
  have h2 : matW A [0, 0, mL D x, 2] = A 0 * (A 0 * (A (mL D x) * A 2)) := by
    simp only [matW_cons, matW_nil, mul_one]
  rw [h1, h2, mul_apply_unit_row (block_row_unit H hri), mul_apply_unit_row (block_row_unit H hri),
    mul_apply_two hri.symm (col_zero_mul (A (mL D x)) hK r), H.o_rr, mul_one] at h
  have h3 : (A (mL D x) * A 2) r i * A 0 i r = 0 :=
    nonpos_iff_eq_zero.1 (le_of_add_le_add_right (h.trans_eq (zero_add _).symm))
  by_contra h4
  exact (mul_pos (pos_iff_ne_zero.2 h4) hr).ne' h3

/-- If the row `r` of the matrix of `b k` vanishes, no rule of the system is strict at `(i, i)`. -/
theorem block_weak_diag {i r : Fin d} (H : Block A i r) (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i) (hri : r ≠ i)
    (hr : 0 < A 0 i r) (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1))
    (hP : ∀ c, (A 3 * A 2) r c = 0) : ∀ ρ ∈ sys D p, matW A ρ.1 i i ≤ matW A ρ.2 i i := by
  have hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0 := fun a q h1 h2 => (H.out q h1 h2).2.2 a
  have hO : ∀ q, q ≠ i → q ≠ r → A 0 i q = 0 := fun q h1 h2 => (H.out q h1 h2).1
  have hOi : ∀ N : Matrix (Fin d) (Fin d) R, N r i = 0 → (A 0 * N) i i = N i i := fun N hN => by
    rw [mul_apply_two hri.symm hO, H.o_ii, one_mul, hN, mul_zero, add_zero]
  intro ρ hρ
  rcases sys_cases hρ with h | rfl | ⟨x, w, hxw, rfl⟩ | ⟨s, hs, hρs⟩
  · exact stS_weak_diag (D := D) hd hi (fun ρ h => hw ρ (stS_subset h)) hri hr ρ h
  · show matW A [0, 2, 2] i i ≤ matW A [2] i i
    have h1 : (A 2 * A 2) r i = 0 := by
      rw [mul_apply_two hri.symm (hK r), H.k_ri, zero_mul, mul_zero, add_zero]
    have h2 : (A 2 * A 2) i i = 1 := by
      rw [mul_apply_two hri.symm (hK i), H.k_ri, H.k_ii, mul_zero, add_zero, one_mul]
    have h3 : matW A [0, 2, 2] = A 0 * (A 2 * A 2) := by simp only [matW_cons, matW_nil, mul_one]
    rw [h3, matW_single, hOi _ h1, h2, H.k_ii]
  · show matW A [0, 0, mL D x, 2] i i ≤ matW A [mL D x, 2, 0] i i
    have h1 : matW A [mL D x, 2, 0] = (A (mL D x) * A 2) * A 0 := by
      simp only [matW_cons, matW_nil, mul_one, Matrix.mul_assoc]
    have h2 : matW A [0, 0, mL D x, 2] = A 0 * (A 0 * (A (mL D x) * A 2)) := by
      simp only [matW_cons, matW_nil, mul_one]
    have hM := block_m_ri H hri hr hw hxw
    have h3 : (A 0 * (A (mL D x) * A 2)) r i = 0 := by
      rw [mul_apply_unit_row (block_row_unit H hri), hM]
    rw [h1, h2, hOi _ h3, hOi _ hM]
    calc (A (mL D x) * A 2) i i = (A (mL D x) * A 2) i i * A 0 i i := by rw [H.o_ii, mul_one]
      _ ≤ _ := mul_le_mul_entry _ _ i i i
  · have hb := mem_sys_pair hs
    have h0 : ∀ u c, matW A (3 :: 2 :: u) r c = 0 := fun u c => by
      rw [matW_cons, matW_cons, ← Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hP k, zero_mul]
    obtain ⟨u, v, rfl⟩ := pairs_front hs
    have h1 : matW A (3 :: 2 :: v) i i ≤ matW A (0 :: 3 :: 2 :: u) i i := hw _ hb.1 i i
    have h2 : matW A (3 :: 2 :: u) i i ≤ matW A (0 :: 3 :: 2 :: v) i i := hw _ hb.2 i i
    rw [matW_cons A 0, hOi _ (h0 _ _)] at h1 h2
    rcases hρs with rfl | rfl
    · show matW A (0 :: 3 :: 2 :: u) i i ≤ matW A (3 :: 2 :: v) i i
      rw [matW_cons A 0, hOi _ (h0 _ _)]
      exact h2
    · show matW A (0 :: 3 :: 2 :: v) i i ≤ matW A (3 :: 2 :: u) i i
      rw [matW_cons A 0, hOi _ (h0 _ _)]
      exact h1

/-- The row `r` of the matrix of `b k` has a positive entry at `i`. -/
theorem block_p_pos {i r f : Fin d} (H : Block A i r) (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hf : ∀ a, 1 ≤ A a f f) (hri : r ≠ i) (hr : 0 < A 0 i r)
    (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1))
    (hs : ∃ ρ ∈ sys D p, matW A ρ.2 i f < matW A ρ.1 i f) : 0 < (A 3 * A 2) r i := by
  have hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0 := fun a q h1 h2 => (H.out q h1 h2).2.2 a
  have hP : ∀ q, q ≠ i → q ≠ r → (A 3 * A 2) r q = 0 := col_zero_mul (A 3) hK r
  have hkr : A 2 r r = 1 := block_k_rr H hri hw
  rw [pos_iff_ne_zero]
  intro hpi
  rcases eq_or_ne ((A 3 * A 2) r r) 0 with hpr | hpr
  · have h0 : ∀ c, (A 3 * A 2) r c = 0 := fun c => by
      rcases eq_or_ne c i with hci | hci
      · rw [hci]; exact hpi
      rcases eq_or_ne c r with hcr | hcr
      · rw [hcr]; exact hpr
      · exact hP c hci hcr
    have hfi : f = i := by
      by_contra hfi
      have hfr : f = r := by
        by_contra hfr
        have h1 := hf 2
        rw [hK f f hfi hfr] at h1
        exact absurd h1 (not_le.2 zero_lt_one)
      have h1 : (1 : R) ≤ (A 3 * A 2) r r := by
        rw [hfr] at hf
        exact (one_le_mul (hf 3) (hf 2)).trans (mul_le_mul_entry _ _ r r r)
      rw [hpr] at h1
      exact absurd h1 (not_le.2 zero_lt_one)
    obtain ⟨ρ, hρ, hlt⟩ := hs
    rw [hfi] at hlt
    exact absurd (block_weak_diag H hd hi hri hr hw h0 ρ hρ) (not_le.2 hlt)
  · have h := block_pair_row H hri hw (mem_pairs_first (D := D) (p := p)) r
    have h1 : matW A [3, 2, 1, 2] = (A 3 * A 2) * (A 1 * A 2) := by
      simp only [matW_cons, matW_nil, mul_one, Matrix.mul_assoc]
    have h2 : matW A [3, 2, 0, 2, 0, 2] = (A 3 * A 2) * (A 0 * A 2) * (A 0 * A 2) := by
      simp only [matW_cons, matW_nil, mul_one, Matrix.mul_assoc]
    have hOK : ∀ c, (A 0 * A 2) r c = A 2 r c := fun c => mul_apply_unit_row (block_row_unit H hri) c
    have hM : ∀ c, ((A 3 * A 2) * (A 0 * A 2)) r c = (A 3 * A 2) r r * A 2 r c := fun c => by
      rw [mul_apply_two hri.symm hP, hpi, zero_mul, zero_add, hOK]
    have h3 : ((A 3 * A 2) * (A 0 * A 2) * (A 0 * A 2)) r r = (A 3 * A 2) r r := by
      rw [mul_apply_two hri.symm (col_zero_mul (A 3 * A 2) (col_zero_mul (A 0) hK) r), hM, hM, H.k_ri, hOK,
        mul_zero, zero_mul, zero_add, hkr, mul_one, mul_one]
    change matW A [3, 2, 1, 2] r r = matW A [3, 2, 0, 2, 0, 2] r r at h
    rw [h1, h2, h3, mul_apply_two hri.symm hP, hpi, zero_mul, zero_add] at h
    have h4 : (A 1 * A 2) r r = 1 := cancel_pos (pos_iff_ne_zero.2 hpr) (h.trans (mul_one _).symm)
    have h5 : (2 : R) ≤ 1 := by
      calc (2 : R) ≤ A 1 r r := H.g_rr
        _ = A 1 r r * A 2 r r := by rw [hkr, mul_one]
        _ ≤ (A 1 * A 2) r r := mul_le_mul_entry _ _ r r r
        _ = 1 := h4
    exact absurd h5 (not_le.2 one_lt_two)

end Rows

/-! ## The values of the unknowns -/

omit [Archimedean R] in
/-- **The solution from the rows.** The matrix `Y y` stands for the word `y k` at the states `i` and `r`, and `q` for
the row of the word `b k e k`. The letter `o` adds `α` times the first entry to the second entry, and the two words of a
pair give the same fold from `q`. Then the equation of `p` has a solution. -/
theorem solvable_of_rows (Y : ℕ → Matrix (Fin d) (Fin d) R) {i r : Fin d} {q : R × R} {α : R} (hq : 0 < q.1)
    (hα : 0 < α) (ho : ∀ u, stepRow (Y 0) i r u = (u.1, u.1 * α + u.2)) (hdiag : ∀ y, 1 ≤ Y y i i)
    (hm : ∀ x w, x :: w ∈ words p → Y (mL D x) r i = 0)
    (heq : ∀ ys zs : List ℕ, (br ys, br zs) ∈ pairsS D p →
      ys.foldl (fun u y => stepRow (Y y) i r u) q = zs.foldl (fun u y => stepRow (Y y) i r u) q) :
    Solvable R p := by
  have hpos : ∀ y, 0 < Y y i i := fun y => zero_lt_one.trans_le (hdiag y)
  have hstep : ∀ w ∈ words p, ∀ u : R × R, stepRow (Y (uL D w)) i r u =
      (u.1 * Y (uL D w) i i, u.1 * Y (uL D w) i r + u.2 * Y (uL D w) i i) := by
    intro w hw u
    have h := heq [uL D w, 0] [0, uL D w] (mem_pairs_comm hw)
    simp only [List.foldl_cons, List.foldl_nil, ho] at h
    simp only [stepRow, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hc : Y (uL D w) r i = 0 := by
      rw [add_mul] at h1
      have h3 := add_left_cancel h1
      have h4 : q.1 * α * Y (uL D w) r i = 0 :=
        add_right_cancel (h3.symm.trans (zero_add _).symm)
      exact cancel_pos (mul_pos hq hα) (h4.trans (mul_zero _).symm)
    have he : Y (uL D w) r r = Y (uL D w) i i := by
      rw [hc, mul_zero, add_zero] at h2
      have h3 : q.1 * α * Y (uL D w) i i + (q.1 * Y (uL D w) i r + q.2 * Y (uL D w) r r) =
          q.1 * α * Y (uL D w) r r + (q.1 * Y (uL D w) i r + q.2 * Y (uL D w) r r) := by
        calc _ = q.1 * Y (uL D w) i i * α + (q.1 * Y (uL D w) i r + q.2 * Y (uL D w) r r) := by ring
          _ = q.1 * Y (uL D w) i r + (q.1 * α + q.2) * Y (uL D w) r r := h2
          _ = _ := by ring
      exact (cancel_pos (mul_pos hq hα) (add_right_cancel h3)).symm
    simp only [stepRow, hc, he, mul_zero, add_zero]
  have hunit : Y (uL D []) i i = 1 ∧ Y (uL D []) i r = α := by
    have h := heq [uL D []] [0] mem_pairs_unit
    simp only [List.foldl_cons, List.foldl_nil, ho, hstep [] nil_mem_words, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ha : Y (uL D []) i i = 1 := cancel_pos hq (h1.trans (mul_one _).symm)
    rw [ha, mul_one] at h2
    exact ⟨ha, cancel_pos hq (add_right_cancel h2)⟩
  have hmstep : ∀ x w, x :: w ∈ words p → ∀ u : R × R, stepRow (Y (mL D x)) i r u =
      (u.1 * Y (mL D x) i i, u.1 * Y (mL D x) i r + u.2 * Y (mL D x) r r) := by
    intro x w hxw u
    simp only [stepRow, hm x w hxw, mul_zero, add_zero]
  have hx : ∀ x, [x] ∈ words p → Y (uL D [x]) i i = 1 ∧ Y (mL D x) i i = 1 ∧
      ∃ ν, Y (mL D x) r r = 1 + ν ∧ Y (uL D [x]) i r = α * ν := by
    intro x hxw
    have h1 := heq [mL D x] [uL D [x]] (mem_pairs_word hxw List.mem_cons_self)
    have h2 := heq [uL D [], mL D x] [uL D [x], uL D [], uL D [x]]
      (mem_pairs_word hxw (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.foldl_cons, List.foldl_nil, hmstep x [] hxw, hstep [x] hxw, hstep [] nil_mem_words,
      hunit.1, hunit.2, mul_one, Prod.mk.injEq] at h1 h2
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    have hea : Y (mL D x) i i = Y (uL D [x]) i i := cancel_pos hq h11
    have ha : Y (uL D [x]) i i = 1 := by
      rw [hea] at h21
      exact (cancel_pos (mul_pos hq (hpos _)) ((mul_one _).trans h21)).symm
    rw [ha] at h12 h22
    simp only [mul_one] at h12 h22
    have h3 : α * Y (mL D x) r r = α + Y (uL D [x]) i r := by
      refine cancel_pos hq (add_right_cancel (b := q.1 * Y (uL D [x]) i r + q.2) ?_)
      calc q.1 * (α * Y (mL D x) r r) + (q.1 * Y (uL D [x]) i r + q.2)
          = q.1 * (α * Y (mL D x) r r) + (q.1 * Y (mL D x) i r + q.2 * Y (mL D x) r r) := by rw [h12]
        _ = q.1 * Y (mL D x) i r + (q.1 * α + q.2) * Y (mL D x) r r := by ring
        _ = q.1 * Y (uL D [x]) i r + (q.1 * α + (q.1 * Y (uL D [x]) i r + q.2)) := h22
        _ = q.1 * (α + Y (uL D [x]) i r) + (q.1 * Y (uL D [x]) i r + q.2) := by ring
    have h4 : (1 : R) ≤ Y (mL D x) r r := by
      refine le_of_mul_le_mul_left ?_ hα
      rw [mul_one, h3]
      exact le_self_add
    obtain ⟨ν, hν⟩ := exists_add_of_le h4
    refine ⟨ha, hea.trans ha, ν, hν, ?_⟩
    rw [hν, mul_add, mul_one] at h3
    exact (add_left_cancel h3).symm
  have hν : ∀ x, ∃ ν, [x] ∈ words p → Y (mL D x) r r = 1 + ν ∧ Y (uL D [x]) i r = α * ν := by
    intro x
    by_cases h : [x] ∈ words p
    · obtain ⟨ν, h1, h2⟩ := (hx x h).2.2
      exact ⟨ν, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ν hν using hν
  have hpair : ∀ x w, x :: w ∈ words p →
      (q.1 * Y (uL D w) i i = q.1 * Y (uL D w) i i * Y (uL D (x :: w)) i i) ∧
      (q.1 * Y (uL D w) i i * Y (mL D x) i r + (q.1 * Y (uL D w) i r + q.2 * Y (uL D w) i i) * Y (mL D x) r r =
        q.1 * Y (uL D w) i i * Y (uL D (x :: w)) i r +
          (q.1 * Y (uL D w) i r + (q.1 * Y (uL D [x]) i r + q.2) * Y (uL D w) i i) * Y (uL D (x :: w)) i i) := by
    intro x w hxw
    obtain ⟨hx1, hw⟩ := cons_mem_words hxw
    have h := heq [uL D w, mL D x] [uL D [x], uL D w, uL D (x :: w)]
      (mem_pairs_word hxw (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.foldl_cons, List.foldl_nil, hmstep x w hxw, hstep [x] hx1, hstep w hw, hstep (x :: w) hxw,
      (hx x hx1).1, (hx x hx1).2.1, mul_one, Prod.mk.injEq] at h
    exact h
  have ha1 : ∀ w ∈ words p, Y (uL D w) i i = 1 := by
    intro w hw
    cases w with
    | nil => exact hunit.1
    | cons x w =>
      have h := (hpair x w hw).1
      exact (cancel_pos (mul_pos hq (hpos _)) ((mul_one _).trans h)).symm
  have ht : ∀ x w, x :: w ∈ words p → Y (uL D (x :: w)) i r = Y (uL D w) i r * ν x := by
    intro x w hxw
    obtain ⟨hx1, hw⟩ := cons_mem_words hxw
    have h2 := (hpair x w hxw).2
    rw [ha1 w hw, ha1 (x :: w) hxw] at h2
    simp only [mul_one] at h2
    have h1 := heq [mL D x] [uL D [x]] (mem_pairs_word hxw List.mem_cons_self)
    simp only [List.foldl_cons, List.foldl_nil, hmstep x w hxw, hstep [x] hx1, (hx x hx1).1, mul_one,
      Prod.mk.injEq] at h1
    have h3 : Y (uL D w) i r * Y (mL D x) r r = Y (uL D (x :: w)) i r + Y (uL D w) i r := by
      refine cancel_pos hq (add_right_cancel (b := q.1 * Y (uL D [x]) i r + q.2) ?_)
      calc q.1 * (Y (uL D w) i r * Y (mL D x) r r) + (q.1 * Y (uL D [x]) i r + q.2)
          = q.1 * (Y (uL D w) i r * Y (mL D x) r r) + (q.1 * Y (mL D x) i r + q.2 * Y (mL D x) r r) := by
            rw [h1.2]
        _ = q.1 * Y (mL D x) i r + (q.1 * Y (uL D w) i r + q.2) * Y (mL D x) r r := by ring
        _ = q.1 * Y (uL D (x :: w)) i r + (q.1 * Y (uL D w) i r + (q.1 * Y (uL D [x]) i r + q.2)) := h2
        _ = q.1 * (Y (uL D (x :: w)) i r + Y (uL D w) i r) + (q.1 * Y (uL D [x]) i r + q.2) := by ring
    rw [(hν x hx1).1, mul_add, mul_one, add_comm (Y (uL D (x :: w)) i r)] at h3
    exact (add_left_cancel h3).symm
  have hval : ∀ w, w ∈ words p → Y (uL D w) i r = α * (w.map ν).prod := by
    intro w
    induction w with
    | nil =>
      intro _
      rw [hunit.2, List.map_nil, List.prod_nil, mul_one]
    | cons x w ih =>
      intro hxw
      rw [ht x w hxw, ih (cons_mem_words hxw).2, List.map_cons, List.prod_cons]
      ring
  have hfold : ∀ l : List (List ℕ), (∀ w ∈ l, w ∈ words p) → ∀ u : R × R,
      (l.map (uL D)).foldl (fun u y => stepRow (Y y) i r u) u =
        (u.1, u.2 + u.1 * (l.map fun w => Y (uL D w) i r).sum) := by
    intro l
    induction l with
    | nil => intro _ u; simp
    | cons w l ih =>
      intro hl u
      have hw := hl w List.mem_cons_self
      rw [List.map_cons, List.foldl_cons, hstep w hw, ha1 w hw, mul_one, mul_one,
        ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)), List.map_cons, List.sum_cons]
      refine Prod.ext rfl ?_
      show u.1 * Y (uL D w) i r + u.2 + u.1 * _ = u.2 + u.1 * (Y (uL D w) i r + _)
      ring
  have hsum : ∀ l : List (List ℕ), (∀ w ∈ l, w ∈ words p) →
      (l.map fun w => Y (uL D w) i r).sum = α * value ν l := by
    intro l hl
    unfold value
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun w hw => hval w (hl w hw))
  have h1 : ∀ w ∈ p.1, w ∈ words p := fun w hw => mono_mem_words (List.mem_append_left _ hw)
  have h2 : ∀ w ∈ p.2, w ∈ words p := fun w hw => mono_mem_words (List.mem_append_right _ hw)
  have h := heq _ _ (mem_pairs_side (D := D) (p := p))
  rw [hfold p.1 h1, hfold p.2 h2, hsum p.1 h1, hsum p.2 h2] at h
  have h3 := add_left_cancel (Prod.mk.inj h).2
  exact ⟨ν, cancel_pos hα (cancel_pos hq h3)⟩

/-- **The solution.** An automaton with `D + 2` states that is compatible with `sys D p` and strict for one of its rules
gives a solution of the equation of `p` in the weights. -/
theorem solvable_of_states {A : ℕ → Matrix (Fin (D + 2)) (Fin (D + 2)) R} {i f : Fin (D + 2)} (hi : ∀ a, 1 ≤ A a i i)
    (hf : ∀ a, 1 ≤ A a f f) (hw : ∀ ρ ∈ sys D p, EntryLe (matW A ρ.2) (matW A ρ.1))
    (hs : ∃ ρ ∈ sys D p, matW A ρ.2 i f < matW A ρ.1 i f) : Solvable R p := by
  have hw' : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1) := fun ρ h => hw ρ (stS_subset h)
  rcases edge_or_unit hi hw' with ⟨r, hri, hr⟩ | hrow
  swap
  · obtain ⟨ρ, hρ, hlt⟩ := hs
    exact absurd (sys_weak_at hi hf hw hrow ρ hρ) (not_le.2 hlt)
  have H : Block A i r := (stS_block (D := D) le_rfl hi hw' hri hr).2
  have hK : ∀ a q, q ≠ i → q ≠ r → A 2 a q = 0 := fun a q h1 h2 => (H.out q h1 h2).2.2 a
  have hkr : A 2 r r = 1 := block_k_rr H hri hw
  have hp := block_p_pos H le_rfl hi hf hri hr hw hs
  have hOK : ∀ c, (A 0 * A 2) r c = A 2 r c := fun c => mul_apply_unit_row (block_row_unit H hri) c
  have hOKii : (A 0 * A 2) i i = 1 := by
    rw [mul_apply_two hri.symm (fun q h1 h2 => (H.out q h1 h2).1), H.o_ii, H.k_ii, H.k_ri, one_mul, mul_zero,
      add_zero]
  have hdiag : ∀ y, 1 ≤ (A y * A 2) i i := fun y =>
    (one_le_mul (hi y) (hi 2)).trans (mul_le_mul_entry _ _ i i i)
  refine solvable_of_rows (D := D) (fun y => A y * A 2) (i := i) (r := r) (α := (A 0 * A 2) i r)
    (q := stepRow (A 4 * A 2) i r ((A 3 * A 2) r i, (A 3 * A 2) r r)) ?_ ?_ ?_ hdiag ?_ ?_
  · exact (mul_pos hp (zero_lt_one.trans_le (hdiag 4))).trans_le le_self_add
  · exact (mul_pos hr H.k_pos).trans_le (mul_le_mul_entry _ _ i r r)
  · intro u
    simp only [stepRow, hOKii, hOK, H.k_ri, hkr, mul_one, mul_zero, add_zero]
  · exact fun x w hxw => block_m_ri H hri hr hw hxw
  · intro ys zs h
    rw [← br_row hri.symm hK ys, ← br_row hri.symm hK zs]
    exact Prod.ext (block_pair_row H hri hw h i) (block_pair_row H hri hw h r)

end ObservationBoundary.Meta.MatrixTermination.Levels
