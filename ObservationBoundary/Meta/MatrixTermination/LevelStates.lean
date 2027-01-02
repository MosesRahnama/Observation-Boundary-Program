/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelRules

set_option autoImplicit false

/-!
# The number of states

An automaton that is compatible with the system `stS D` and strict for one of its rules has at least `D + 2` states, for
all weights (`stS_states`).

Let `i` be the initial state. If the row `i` of the matrix of the letter `o` is the unit row, no rule is strict
(`stS_weak_at`). Otherwise `o` has an edge from `i` to another state `r`, and each of the `D` gadgets needs a state of
its own. With at most `D + 2` states the automaton then has exactly `D + 2` states, and the letters `o` and `k` have a
simple form at the states `i` and `r` (`stS_block`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
  {d D : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R}

/-! ## Entries of products -/

omit [Archimedean R] in
/-- A product of two matrices that are at least the matrix `1` is at least the matrix `1`. -/
theorem one_le_mul_entries {M N : Matrix (Fin d) (Fin d) R} (h : EntryLe 1 M) (h' : EntryLe 1 N) :
    EntryLe 1 (M * N) := by
  have := EntryLe.mul h h'
  rwa [one_mul] at this

omit [Archimedean R] in
/-- A factor on the right that is at least the matrix `1` makes no entry smaller. -/
theorem entryLe_mul_one_le {M N : Matrix (Fin d) (Fin d) R} (h : EntryLe 1 N) : EntryLe M (M * N) := by
  have := EntryLe.mul (EntryLe.refl M) h
  rwa [mul_one] at this

omit [Archimedean R] in
/-- A factor on the left that is at least the matrix `1` makes no entry smaller. -/
theorem entryLe_one_le_mul {M N : Matrix (Fin d) (Fin d) R} (h : EntryLe 1 N) : EntryLe M (N * M) := by
  have := EntryLe.mul h (EntryLe.refl M)
  rwa [one_mul] at this

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A matrix that is at least the matrix `1` has a loop at each state. -/
theorem diag_of_one_le {M : Matrix (Fin d) (Fin d) R} (h : EntryLe 1 M) (p : Fin d) : 1 ≤ M p p := by
  have := h p p
  rwa [Matrix.one_apply_eq] at this

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- Equal rows give equal rows of the products. -/
theorem row_mul_eq {X Y : Matrix (Fin d) (Fin d) R} {i : Fin d} (h : ∀ k, X i k = Y i k)
    (M : Matrix (Fin d) (Fin d) R) (q : Fin d) : (X * M) i q = (Y * M) i q := by
  simp only [Matrix.mul_apply, h]

omit [Archimedean R] in
/-- A smaller row gives a smaller row of the product. -/
theorem row_mul_mono {X Y : Matrix (Fin d) (Fin d) R} {i : Fin d} (h : ∀ k, X i k ≤ Y i k)
    (M : Matrix (Fin d) (Fin d) R) (q : Fin d) : (X * M) i q ≤ (Y * M) i q := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_right' (h k) _

omit [IsStrictOrderedRing R] [Archimedean R] in
/-- Two summands of an entry of a product are together at most the entry. -/
theorem two_le_mul_entry (X M : Matrix (Fin d) (Fin d) R) (p q : Fin d) {a b : Fin d} (hab : a ≠ b) :
    X p a * M a q + X p b * M b q ≤ (X * M) p q := by
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun m => X p m * M m q) hab]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- If the row `i` of `X` is zero outside the two states `i` and `r`, the row `i` of `X * M` combines the rows `i` and
`r` of `M`. -/
theorem mul_row_pair {X : Matrix (Fin d) (Fin d) R} {i r : Fin d} (hri : r ≠ i)
    (h : ∀ q, q ≠ i → q ≠ r → X i q = 0) (M : Matrix (Fin d) (Fin d) R) (q : Fin d) :
    (X * M) i q = X i i * M i q + X i r * M r q := by
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun m => X i m * M m q) hri.symm]
  refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  rw [h m hm.1 hm.2, zero_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- If the row `r` of `X` is zero outside the state `r`, the row `r` of `X * M` is a multiple of the row `r` of `M`. -/
theorem mul_row_single {X : Matrix (Fin d) (Fin d) R} {r : Fin d} (h : ∀ q, q ≠ r → X r q = 0)
    (M : Matrix (Fin d) (Fin d) R) (q : Fin d) : (X * M) r q = X r r * M r q := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single r (fun l _ hl => by rw [h l hl, zero_mul]) fun hm => absurd (Finset.mem_univ _) hm

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- If the rows `i` and `r` of `M` are zero outside the two states `i` and `r`, the same holds for all powers of `M`. -/
theorem pow_rows_pair {M : Matrix (Fin d) (Fin d) R} {i r : Fin d}
    (h : ∀ q, q ≠ i → q ≠ r → M i q = 0 ∧ M r q = 0) (n : ℕ) {q : Fin d} (hqi : q ≠ i) (hqr : q ≠ r) :
    (M ^ n) i q = 0 ∧ (M ^ n) r q = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨Matrix.one_apply_ne hqi.symm, Matrix.one_apply_ne hqr.symm⟩
  | succ n ih =>
    have key : ∀ p, (∀ m, m ≠ i → m ≠ r → M p m = 0) → (M ^ (n + 1)) p q = 0 := by
      intro p hp
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m = i
      · rw [hmi, ih.1, mul_zero]
      by_cases hmr : m = r
      · rw [hmr, ih.2, mul_zero]
      rw [hp m hmi hmr, zero_mul]
    exact ⟨key i fun m h1 h2 => (h m h1 h2).1, key r fun m h1 h2 => (h m h1 h2).2⟩

omit [Archimedean R] in
/-- A positive factor of a product that is at most zero makes the other factor zero. -/
theorem eq_zero_of_mul_le_zero {α x : R} (hα : 0 < α) (h : α * x ≤ 0) : x = 0 := by
  by_contra hx
  exact absurd h (not_le.2 (mul_pos hα (pos_iff_ne_zero.2 hx)))

omit [Archimedean R] in
/-- A matrix at least `1` is at least the sum of `1` and of its entry at one place off the diagonal. -/
theorem one_add_cornerE_le {M : Matrix (Fin d) (Fin d) R} (h : EntryLe 1 M) {i r : Fin d} (hri : r ≠ i) :
    EntryLe (1 + cornerE (M i r) i r) M := by
  intro p q
  rw [Matrix.add_apply]
  by_cases hpq : p = i ∧ q = r
  · rw [hpq.1, hpq.2, Matrix.one_apply_ne hri.symm, cornerE_same, zero_add]
  · have e : cornerE (M i r) i r p q = 0 := by simp [cornerE, hpq]
    rw [e, add_zero]
    exact h p q

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A matrix with slow rows has a square with slow rows. -/
theorem slow_sq {M : Matrix (Fin d) (Fin d) R} {z : Fin d} (h : Slow fun n => rowS (M ^ n) z) :
    Slow fun n => rowS ((M * M) ^ n) z := by
  obtain ⟨hm, C, e, hF⟩ := h
  have e2 : ∀ n, (M * M) ^ n = M ^ (2 * n) := fun n => by rw [pow_mul, pow_two]
  refine ⟨fun a b hab => ?_, C, e + 1, fun m => ?_⟩
  · simp only [e2]
    exact hm (show 2 * a ≤ 2 * b by omega)
  · simp only [e2]
    rw [← pow_succ']
    refine (hF (m + 1)).trans_eq ?_
    congr 1
    omega

omit [Archimedean R] in
/-- Two loops and one edge between them give a linear growth of the entry at `(i, f)`. -/
theorem nsmul_le_pow_entry {M : Matrix (Fin d) (Fin d) R} {i f : Fin d} {β : R} (hne : i ≠ f)
    (hi : 1 ≤ M i i) (hf : 1 ≤ M f f) (hβ : β ≤ M i f) (m : ℕ) : m • β ≤ (M ^ m) i f := by
  induction m with
  | zero =>
    rw [zero_nsmul]
    exact zero_le _
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, succ_nsmul']
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ ({i, f} : Finset (Fin d))))
    rw [Finset.sum_pair hne]
    exact add_le_add (hβ.trans (le_mul_of_one_le_left' (one_le_loop hi m)))
      (ih.trans (le_mul_of_one_le_right' hf))

/-- If the row `i` of `C * (W * C)` is at most the row `i` of `C`, the entry of `W` at `(i, f)` is at most the entry of
the matrix `1`. -/
theorem entry_le_one_of_sandwich {W C : Matrix (Fin d) (Fin d) R} {i f : Fin d} (hW : EntryLe 1 W)
    (hi : 1 ≤ C i i) (hf : 1 ≤ C f f) (h : ∀ q, (C * (W * C)) i q ≤ C i q) :
    W i f ≤ (1 : Matrix (Fin d) (Fin d) R) i f := by
  have hpow : ∀ (m : ℕ) (q : Fin d), (C * (W * C) ^ m) i q ≤ C i q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro q
      rw [pow_succ', ← mul_assoc]
      exact (row_mul_mono h _ q).trans (ih q)
  have hlow : ∀ (m : ℕ) (q : Fin d), ((W * C) ^ m) i q ≤ C i q := fun m q =>
    (le_mul_of_one_le_left' hi).trans ((mul_le_mul_entry C _ i i q).trans (hpow m q))
  have hWC : ∀ p q : Fin d, 1 ≤ C q q → W p q ≤ (W * C) p q := fun p q hq =>
    (le_mul_of_one_le_right' hq).trans (mul_le_mul_entry W C p q q)
  by_contra hlt
  rw [not_le] at hlt
  rcases eq_or_ne i f with rfl | hne
  · rw [Matrix.one_apply_eq] at hlt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C i i) hlt
    refine absurd hm (not_lt.2 ?_)
    exact (pow_le_pow_left' (hWC i i hi) m).trans ((loop_pow_le (W * C) i m).trans (hlow m i))
  · rw [Matrix.one_apply_ne hne] at hlt
    obtain ⟨m, hm⟩ := Archimedean.arch (C i f + 1) hlt
    have hii : 1 ≤ (W * C) i i := (diag_of_one_le hW i).trans (hWC i i hi)
    have hff : 1 ≤ (W * C) f f := (diag_of_one_le hW f).trans (hWC f f hf)
    have h1 := (nsmul_le_pow_entry hne hii hff (hWC i f hf) m).trans (hlow m f)
    exact absurd (hm.trans h1) (not_le.2 (lt_add_one _))

/-! ## The inequalities of the rules -/

/-- The fourth rule has exponent N. The other rules depend only on D. -/
def stSAt (D N : ℕ) : List (List ℕ × List ℕ) :=
  ([0], []) :: ([0, 1], [1, 0, 0]) :: ([0, 0, 2], [2, 0]) ::
    (2 :: List.replicate N 0, 2 :: (pumps D ++ [2])) :: (List.range D).flatMap (gadS D)

theorem stSAt_budget : stSAt D (budget D) = stS D := rfl

variable {N : ℕ}

theorem mem_stSAt_gad {j : ℕ} (hj : j < D) {ρ : List ℕ × List ℕ} (h : ρ ∈ gadS D j) : ρ ∈ stSAt D N :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩))))

/-- The rules of `stSAt D N`, one by one. -/
theorem stS_cases {ρ : List ℕ × List ℕ} (h : ρ ∈ stSAt D N) :
    ρ = ([0], []) ∨ ρ = ([0, 1], [1, 0, 0]) ∨ ρ = ([0, 0, 2], [2, 0]) ∨
      ρ = (2 :: List.replicate N 0, 2 :: (pumps D ++ [2])) ∨
      ∃ j < D, ρ = ([aS j], []) ∨ ρ = ([vS j], []) ∨ ρ = ([aS j, vS j], [0, vS j, aS j, aS j]) ∨
        ρ = (0 :: fence D j, fence D j ++ [vS j, vS j]) := by
  unfold stSAt at h
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, gadS, List.not_mem_nil, or_false] at h
  exact h

/-- The inequalities that the rules of `stSAt D N` state for the matrices of the letters. -/
structure StRules (D : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) R) (N : ℕ := budget D) : Prop where
  slack : EntryLe 1 (A 0)
  grow : EntryLe (A 1 * (A 0 * A 0)) (A 0 * A 1)
  pass : EntryLe (A 2 * A 0) (A 0 * (A 0 * A 2))
  bound : EntryLe (A 2 * (matW A (pumps D) * A 2)) (A 2 * A 0 ^ N)
  aa : ∀ j < D, EntryLe 1 (A (aS j))
  vv : ∀ j < D, EntryLe 1 (A (vS j))
  gad : ∀ j < D, EntryLe (A 0 * (A (vS j) * (A (aS j) * A (aS j)))) (A (aS j) * A (vS j))
  away : ∀ j < D, EntryLe (matW A (fence D j) * (A (vS j) * A (vS j))) (A 0 * matW A (fence D j))

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- A weakly compatible automaton satisfies the inequalities of the rules. -/
theorem stRules_of_weak (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) : StRules D A N := by
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hw ([0], []) List.mem_cons_self
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw ([0, 1], [1, 0, 0]) (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw ([0, 0, 2], [2, 0]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw (2 :: List.replicate N 0, 2 :: (pumps D ++ [2]))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simpa only [matW_cons, matW_append, matW_nil, mul_one, matW_replicate] using this
  · have := hw ([aS j], []) (mem_stSAt_gad (N := N) hj List.mem_cons_self)
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw ([vS j], []) (mem_stSAt_gad (N := N) hj (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw ([aS j, vS j], [0, vS j, aS j, aS j])
      (mem_stSAt_gad (N := N) hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simpa only [matW_cons, matW_nil, mul_one] using this
  · have := hw (0 :: fence D j, fence D j ++ [vS j, vS j])
      (mem_stSAt_gad (N := N) hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    simpa only [matW_cons, matW_append, matW_nil, mul_one] using this

/-! ## The words `pump D j` -/

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The matrix of the word `pump D j`. -/
theorem matW_pump (j : ℕ) : matW A (pump D j) = A (aS j) * A (vS j) ^ (D + 1) := by
  unfold pump matW
  rw [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate]

omit [Archimedean R] in
/-- The matrix of the word `a_j v_j ^ n` with `n ≤ D + 1` is at most the matrix of `pump D j`. -/
theorem le_matW_pump {j n : ℕ} (hv : EntryLe 1 (A (vS j))) (hn : n ≤ D + 1) :
    EntryLe (A (aS j) * A (vS j) ^ n) (matW A (pump D j)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have h1 : EntryLe 1 (A (vS j) ^ m) := by simpa only [one_pow] using EntryLe.pow hv m
  rw [matW_pump, hm, pow_add, ← mul_assoc]
  exact entryLe_mul_one_le h1

omit [Archimedean R] in
/-- The words `pump D h` for a sublist of the indices have a matrix that is at most the matrix for the whole list. -/
theorem matW_flatMap_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) (h1 : ∀ x ∈ l₂, EntryLe 1 (matW A (pump D x))) :
    EntryLe (matW A (l₁.flatMap (pump D))) (matW A (l₂.flatMap (pump D))) := by
  induction h with
  | slnil => exact EntryLe.refl _
  | cons x _ ih =>
    rw [List.flatMap_cons, matW_append]
    exact (ih fun y hy => h1 y (List.mem_cons_of_mem _ hy)).trans (entryLe_one_le_mul (h1 x List.mem_cons_self))
  | cons₂ x _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, matW_append, matW_append]
    exact (EntryLe.refl _).mul (ih fun y hy => h1 y (List.mem_cons_of_mem _ hy))

omit [Archimedean R] in
/-- The matrix of `pump D j` is at least the matrix `1`. -/
theorem StRules.one_le_pump (H : StRules D A N) {j : ℕ} (hj : j < D) : EntryLe 1 (matW A (pump D j)) := by
  have h := le_matW_pump (A := A) (D := D) (H.vv j hj) (Nat.zero_le _)
  rw [pow_zero, mul_one] at h
  exact (H.aa j hj).trans h

omit [Archimedean R] in
/-- The words `pump D h` for some indices `h < D` have a matrix that is at least the matrix `1`. -/
theorem StRules.one_le_flatMap (H : StRules D A N) {l : List ℕ} (hl : ∀ x ∈ l, x < D) :
    EntryLe 1 (matW A (l.flatMap (pump D))) :=
  matW_flatMap_sublist (l₁ := []) (List.nil_sublist l) fun x hx => H.one_le_pump (hl x hx)

omit [Archimedean R] in
/-- The matrix of the product of all words `pump D j` is at least the matrix `1`. -/
theorem StRules.one_le_pumps (H : StRules D A N) : EntryLe 1 (matW A (pumps D)) :=
  H.one_le_flatMap fun _ hx => List.mem_range.1 hx

omit [Archimedean R] in
/-- The matrix of one word `pump D j` is at most the matrix of the product of all these words. -/
theorem StRules.pump_le_pumps (H : StRules D A N) {j : ℕ} (hj : j < D) :
    EntryLe (matW A (pump D j)) (matW A (pumps D)) := by
  have h := matW_flatMap_sublist (A := A) (D := D) (l₁ := [j]) (l₂ := List.range D)
    (List.singleton_sublist.2 (List.mem_range.2 hj)) fun x hx => H.one_le_pump (List.mem_range.1 hx)
  rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h

omit [Archimedean R] in
/-- The matrix of `a_j v_j ^ n` with `n ≤ D + 1` is at most the matrix of the product of all words `pump D h`. -/
theorem StRules.le_pumps (H : StRules D A N) {j n : ℕ} (hj : j < D) (hn : n ≤ D + 1) :
    EntryLe (A (aS j) * A (vS j) ^ n) (matW A (pumps D)) :=
  (le_matW_pump (H.vv j hj) hn).trans (H.pump_le_pumps hj)

/-- If the row `i` of the matrix of `o` is the unit row, no rule is strict at `(i, f)`. -/
theorem stSAt_weak_at {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) (hrow : ∀ q, A 0 i q = (1 : Matrix (Fin d) (Fin d) R) i q) :
    (∀ ρ ∈ stSAt D N, matW A ρ.1 i f ≤ matW A ρ.2 i f) ∧ (A 2 * A 2) i f ≤ A 2 i f := by
  have H := stRules_of_weak hw
  -- The row `i` of `o * M` is the row `i` of `M`.
  have unit : ∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 0 * M) i q = M i q := fun M q => by
    rw [row_mul_eq hrow, one_mul]
  -- The rows `i` of `k` and of `k o ^ n` are equal.
  have hco : ∀ q, (A 2 * A 0) i q = A 2 i q := fun q =>
    le_antisymm ((H.pass i q).trans_eq (by rw [unit, unit])) (entryLe_mul_one_le H.slack i q)
  have hcon : ∀ (n : ℕ) (q : Fin d), (A 2 * A 0 ^ n) i q = A 2 i q := by
    intro n
    induction n with
    | zero => intro q; rw [pow_zero, mul_one]
    | succ n ih =>
      intro q
      rw [pow_succ', ← mul_assoc, row_mul_eq hco, ih]
  have hwf : matW A (pumps D) i f ≤ (1 : Matrix (Fin d) (Fin d) R) i f :=
    entry_le_one_of_sandwich H.one_le_pumps (hi 2) (hf 2) fun q => (H.bound i q).trans_eq (hcon _ _)
  have hkk : (A 2 * A 2) i f ≤ (A 2 * (matW A (pumps D) * A 2)) i f :=
    EntryLe.mul (EntryLe.refl _) (entryLe_one_le_mul H.one_le_pumps) i f
  have hk : A 2 i f ≤ (A 2 * A 2) i f :=
    (le_mul_of_one_le_left' (hi 2)).trans (mul_le_mul_entry _ _ i i f)
  refine ⟨fun ρ hρ => ?_, hkk.trans ((H.bound i f).trans_eq (hcon _ _))⟩
  rcases stS_cases hρ with rfl | rfl | rfl | rfl | ⟨j, hj, rfl | rfl | rfl | rfl⟩
  · simp only [matW_cons, matW_nil, mul_one]
    exact (hrow f).le
  · simp only [matW_cons, matW_nil, mul_one]
    rw [unit]
    exact entryLe_mul_one_le (one_le_mul_entries H.slack H.slack) i f
  · simp only [matW_cons, matW_nil, mul_one]
    rw [unit, unit]
    exact entryLe_mul_one_le H.slack i f
  · simp only [matW_cons, matW_append, matW_nil, mul_one, matW_replicate]
    rw [hcon]
    exact hk.trans hkk
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (Nat.zero_le (D + 1))
    rw [pow_zero, mul_one] at h
    exact (h i f).trans hwf
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (show 1 ≤ D + 1 by omega)
    rw [pow_one] at h
    exact (((entryLe_one_le_mul (H.aa j hj)).trans h) i f).trans hwf
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (show 1 ≤ D + 1 by omega)
    rw [pow_one] at h
    exact (h i f).trans (hwf.trans (one_le_mul_entries H.slack
      (one_le_mul_entries (H.vv j hj) (one_le_mul_entries (H.aa j hj) (H.aa j hj))) i f))
  · simp only [matW_cons, matW_append, matW_nil, mul_one]
    rw [unit]
    exact entryLe_mul_one_le (one_le_mul_entries (H.vv j hj) (H.vv j hj)) i f

/-! ## The words `fence D j` and the states of the gadgets -/

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The matrix of the word `fence D j`. -/
theorem matW_fence (j : ℕ) : matW A (fence D j) =
    A 0 * (A 2 * (A 0 * (A 0 * matW A (((List.range D).filter (· ≠ j)).flatMap (pump D))))) := by
  unfold fence
  simp only [matW_cons]

omit [Archimedean R] in
/-- The matrix of the word `fence D j` is at least the matrices of the words `k`, `k o`, `k o o`, `o k` and `k z_h` for
the words `z_h = pump D h` with `h ≠ j`. -/
theorem StRules.le_fence (H : StRules D A N) (j : ℕ) :
    EntryLe (A 2) (matW A (fence D j)) ∧ EntryLe (A 2 * A 0) (matW A (fence D j)) ∧
      EntryLe (A 2 * (A 0 * A 0)) (matW A (fence D j)) ∧ EntryLe (A 0 * A 2) (matW A (fence D j)) ∧
      ∀ h < D, h ≠ j → EntryLe (A 2 * matW A (pump D h)) (matW A (fence D j)) := by
  have hQ : EntryLe 1 (matW A (((List.range D).filter (· ≠ j)).flatMap (pump D))) :=
    H.one_le_flatMap fun x hx => List.mem_range.1 (List.mem_filter.1 hx).1
  have h3 : EntryLe (A 2 * (A 0 * A 0)) (matW A (fence D j)) := by
    rw [matW_fence]
    exact (EntryLe.mul (EntryLe.refl _) (EntryLe.mul (EntryLe.refl _) (entryLe_mul_one_le hQ))).trans
      (entryLe_one_le_mul H.slack)
  have h2 : EntryLe (A 2 * A 0) (matW A (fence D j)) :=
    (EntryLe.mul (EntryLe.refl _) (entryLe_mul_one_le H.slack)).trans h3
  have h1 : EntryLe (A 2) (matW A (fence D j)) := (entryLe_mul_one_le H.slack).trans h2
  have h4 : EntryLe (A 0 * A 2) (matW A (fence D j)) := by
    rw [matW_fence]
    exact EntryLe.mul (EntryLe.refl _)
      (entryLe_mul_one_le (one_le_mul_entries H.slack (one_le_mul_entries H.slack hQ)))
  refine ⟨h1, h2, h3, h4, fun h hh hne => ?_⟩
  have hz : EntryLe (matW A (pump D h)) (matW A (((List.range D).filter (· ≠ j)).flatMap (pump D))) := by
    have hsub : [h].Sublist ((List.range D).filter (· ≠ j)) :=
      List.singleton_sublist.2 (List.mem_filter.2 ⟨List.mem_range.2 hh, by simpa using hne⟩)
    have := matW_flatMap_sublist (A := A) (D := D) hsub fun x hx =>
      H.one_le_pump (List.mem_range.1 (List.mem_filter.1 hx).1)
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  rw [matW_fence]
  exact (EntryLe.mul (EntryLe.refl _) (hz.trans ((entryLe_one_le_mul H.slack).trans
    (entryLe_one_le_mul H.slack)))).trans (entryLe_one_le_mul H.slack)

omit [Archimedean R] in
/-- If the word `fence D j` does not lead from `i` to the state `s`, the matrices of `k` and `o` have zeros at `s` in
the rows `i` and `r`, and the words `pump D h` with `h ≠ j` do not lead from `i` to `s`. -/
theorem StRules.zero_of_fence (H : StRules D A N) {i r s : Fin d} (hii : 1 ≤ A 2 i i) (hr : 0 < A 0 i r) {j : ℕ}
    (hs : matW A (fence D j) i s = 0) :
    A 2 i s = 0 ∧ A 0 i s = 0 ∧ A 0 r s = 0 ∧ A 2 r s = 0 ∧ ∀ h < D, h ≠ j → matW A (pump D h) i s = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.le_fence j
  have zero : ∀ x : R, x ≤ matW A (fence D j) i s → x = 0 := fun x hx =>
    le_antisymm (hx.trans_eq hs) (zero_le _)
  have left : ∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), M i q ≤ (A 2 * M) i q := fun M q =>
    (le_mul_of_one_le_left' hii).trans (mul_le_mul_entry _ _ i i q)
  refine ⟨zero _ (h1 i s), zero _ ((left _ _).trans (h2 i s)), ?_, ?_,
    fun h hh hne => zero _ ((left _ _).trans (h5 h hh hne i s))⟩
  · exact eq_zero_of_mul_le_zero hr
      (((mul_le_mul_entry _ _ i r s).trans (left _ _)).trans_eq (zero _ (h3 i s)))
  · exact eq_zero_of_mul_le_zero hr ((mul_le_mul_entry _ _ i r s).trans_eq (zero _ (h4 i s)))

/-- With at most `D + 2` states and an edge of `o` from `i` to another state `r`, the word `pump D j` leads from `i` to
a state `s` at which a power of `v_j` has a loop with a weight above one. -/
theorem StRules.gadget_state (H : StRules D A N) (hd : d ≤ D + 2) {i r : Fin d} (hri : r ≠ i) (hr : 0 < A 0 i r)
    {j : ℕ} (hj : j < D) : ∃ s, 0 < matW A (pump D j) i s ∧ ∃ p, 1 < (A (vS j) ^ p) s s := by
  have h1a := H.aa j hj
  have h1v := H.vv j hj
  have h1M : EntryLe 1 (A (vS j) * (A (aS j) * A (aS j))) := one_le_mul_entries h1v (one_le_mul_entries h1a h1a)
  have h : EntryLe (A (vS j) * (A (aS j) * A (aS j)) + cornerE (A 0 i r) i r) (A (aS j) * A (vS j)) := by
    refine EntryLe.trans ?_ ((EntryLe.mul (one_add_cornerE_le H.slack hri) (EntryLe.refl _)).trans (H.gad j hj))
    rw [add_mul, one_mul]
    exact entryLe_add (EntryLe.refl _) (cornerE_le_right (diag_of_one_le h1M r))
  obtain ⟨s, ⟨n, hn, hpos⟩, hloop⟩ := exists_large_loop hr (diag_of_one_le h1a i) (diag_of_one_le h1a r)
    (diag_of_one_le h1v i) (diag_of_one_le h1v r) h
  exact ⟨s, hpos.trans_le (le_matW_pump h1v (show n ≤ D + 1 by omega) i s), hloop⟩

omit [Archimedean R] in
/-- The entry of `k (w k)` at a state `p` is at least the square of the loop of `k` there, for the product `w` of all
words `pump D h`. -/
theorem StRules.sq_le_sandwich (H : StRules D A N) (p : Fin d) :
    A 2 p p * A 2 p p ≤ (A 2 * (matW A (pumps D) * A 2)) p p :=
  (mul_le_mul_entry (A 2) (A 2) p p p).trans
    (EntryLe.mul (EntryLe.refl _) (entryLe_one_le_mul H.one_le_pumps) p p)

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R] in
/-- The rows `i` and `r` of the products with `o` and its powers, for the form of `o` at the states `i` and `r`. -/
theorem o_rows {i r : Fin d} (hri : r ≠ i) (oii : A 0 i i = 1) (orr : A 0 r r = 1) (ori : A 0 r i = 0)
    (ozero : ∀ q, q ≠ i → q ≠ r → A 0 i q = 0 ∧ A 0 r q = 0) :
    (∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 0 * M) i q = M i q + A 0 i r * M r q) ∧
      (∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 0 * M) r q = M r q) ∧
      ∀ (n : ℕ) (q : Fin d), (A 0 ^ n) r q = (1 : Matrix (Fin d) (Fin d) R) r q := by
  have orow : ∀ q, q ≠ r → A 0 r q = 0 := fun q hq => by
    rcases eq_or_ne q i with h | h
    · rw [h, ori]
    · exact (ozero q h hq).2
  have rowr : ∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 0 * M) r q = M r q := fun M q => by
    rw [mul_row_single orow, orr, one_mul]
  refine ⟨fun M q => ?_, rowr, fun n => ?_⟩
  · rw [mul_row_pair hri (fun p h1 h2 => (ozero p h1 h2).1), oii, one_mul]
  · induction n with
    | zero => intro q; rw [pow_zero]
    | succ n ih => intro q; rw [pow_succ', rowr, ih]

/-- The form of the letters `o`, `k` and `g` at two states `i` and `r` of an automaton with the least number of states.
-/
structure Block (A : ℕ → Matrix (Fin d) (Fin d) R) (i r : Fin d) : Prop where
  o_ii : A 0 i i = 1
  o_rr : A 0 r r = 1
  o_ri : A 0 r i = 0
  out : ∀ q, q ≠ i → q ≠ r → A 0 i q = 0 ∧ A 0 r q = 0 ∧ ∀ p, A 2 p q = 0
  k_ii : A 2 i i = 1
  k_ri : A 2 r i = 0
  k_pos : 0 < A 2 r r
  k_le : A 2 r r ≤ 1
  g_rr : 2 ≤ A 1 r r

/-- Let the letter `o` have an edge from `i` to another state `r`. In an automaton with at most `D + 2` states each word
`pump D j` leads from `i` to a state `s j` of its own. The letters `k` and `o` have zeros there in the rows `i` and `r`.
The states `i`, `r` and `s j` are different, and they are all states of the automaton. -/
theorem gadget_states_at {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    d = D + 2 ∧ ∃ s : Fin D → Fin d, Function.Injective s ∧ (∀ j, s j ≠ i) ∧ (∀ j, s j ≠ r) ∧
      (∀ q, q ≠ i → q ≠ r → ∃ j, q = s j) ∧ ∀ j : Fin D, 0 < matW A (pump D j) i (s j) ∧
        A 2 i (s j) = 0 ∧ A 2 r (s j) = 0 ∧ A 0 i (s j) = 0 ∧ A 0 r (s j) = 0 := by
  have H := stRules_of_weak hw
  have slow : Slow fun n => rowS (A 0 ^ n) i := row_slow (hi 0) (hi 1) H.grow
  -- Each gadget has a state of its own.
  have state : ∀ j : Fin D, ∃ s, 0 < matW A (pump D j) i s ∧ ∃ p, 1 < (A (vS j) ^ p) s s := fun j =>
    H.gadget_state hd hri hr j.isLt
  choose s hpos hloop using state
  have away : ∀ j : Fin D, matW A (fence D j) i (s j) = 0 := by
    intro j
    obtain ⟨p, hp⟩ := hloop j
    by_contra hne
    exact absurd (prefix_loops slow (H.away j j.isLt) (pos_iff_ne_zero.2 hne) p) (not_le.2 hp)
  have zero := fun j : Fin D => H.zero_of_fence (hi 2) hr (away j)
  have hsi : ∀ j, s j ≠ i := fun j h => by
    have h0 := (zero j).1
    rw [h] at h0
    exact absurd (hi 2) (by rw [h0]; exact not_le.2 zero_lt_one)
  have hsr : ∀ j, s j ≠ r := fun j h => by
    have h0 := (zero j).2.1
    rw [h] at h0
    exact hr.ne' h0
  have hss : ∀ j k, s j = s k → j = k := fun j k h => by
    by_contra hjk
    have h0 := (zero j).2.2.2.2 k k.isLt (fun e => hjk (Fin.ext e.symm))
    rw [h] at h0
    exact (hpos k).ne' h0
  -- The states `i`, `r` and the states of the gadgets are all states.
  let e : Option (Option (Fin D)) → Fin d := fun x => x.elim i fun y => y.elim r s
  have inj : Function.Injective e := by
    rintro (_ | _ | j) (_ | _ | k) h
    · rfl
    · exact absurd h hri.symm
    · exact absurd h.symm (hsi k)
    · exact absurd h hri
    · rfl
    · exact absurd h.symm (hsr k)
    · exact absurd h (hsi j)
    · exact absurd h (hsr j)
    · rw [hss j k h]
  have hcard : Fintype.card (Option (Option (Fin D))) = D + 2 := by simp
  have hdD : d = D + 2 := by
    have h := Fintype.card_le_of_injective e inj
    rw [hcard, Fintype.card_fin] at h
    omega
  have surj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).2 ⟨inj, by rw [hcard, Fintype.card_fin, hdD]⟩).2
  have out : ∀ q, q ≠ i → q ≠ r → ∃ j, q = s j := fun q hqi hqr => by
    obtain ⟨x, hx⟩ := surj q
    rcases x with _ | _ | j
    · exact absurd hx.symm hqi
    · exact absurd hx.symm hqr
    · exact ⟨j, hx.symm⟩
  exact ⟨hdD, s, fun j k h => hss j k h, hsi, hsr, out, fun j =>
    ⟨hpos j, (zero j).1, (zero j).2.2.2.1, (zero j).2.1, (zero j).2.2.1⟩⟩

/-- Let the letter `o` have an edge from `i` to another state `r`. An automaton with at most `D + 2` states has exactly
`D + 2` states, and the matrices of `o`, `k` and `g` have the form of `Block`. -/
theorem stSAt_block {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    d = D + 2 ∧ Block A i r := by
  have H := stRules_of_weak hw
  have slow : Slow fun n => rowS (A 0 ^ n) i := row_slow (hi 0) (hi 1) H.grow
  have oii : A 0 i i = 1 := le_antisymm (by simpa using slow.loop_le 1) (hi 0)
  have ori : A 0 r i = 0 := by
    have h1 : A 0 i i * A 0 i i + A 0 i r * A 0 r i ≤ (A 0 ^ 2) i i := by
      rw [pow_two]
      exact two_le_mul_entry _ _ i i hri.symm
    have h2 := h1.trans (slow.loop_le 2)
    rw [oii, mul_one] at h2
    exact eq_zero_of_mul_le_zero hr (le_of_add_le_add_left (a := (1 : R)) (by rwa [add_zero]))
  have orr : A 0 r r = 1 := by
    have h := prefix_loops (T := A 0 * A 0) (U := A 0) (Y := A 0) (slow_sq slow)
      (show EntryLe (A 0 * (A 0 * A 0)) (A 0 * A 0 * A 0) by rw [mul_assoc]; exact EntryLe.refl _) hr 1
    rw [pow_one] at h
    exact le_antisymm h (diag_of_one_le H.slack r)
  obtain ⟨hdD, s, -, -, -, out, zero⟩ := gadget_states_at hd hi hw hri hr
  have hpos : ∀ j : Fin D, 0 < matW A (pump D j) i (s j) := fun j => (zero j).1
  have ozero : ∀ q, q ≠ i → q ≠ r → A 0 i q = 0 ∧ A 0 r q = 0 := fun q hqi hqr => by
    obtain ⟨j, hj⟩ := out q hqi hqr
    rw [hj]
    exact ⟨(zero j).2.2.2.1, (zero j).2.2.2.2⟩
  have kzero : ∀ q, q ≠ i → q ≠ r → A 2 i q = 0 ∧ A 2 r q = 0 := fun q hqi hqr => by
    obtain ⟨j, hj⟩ := out q hqi hqr
    rw [hj]
    exact ⟨(zero j).2.1, (zero j).2.2.1⟩
  obtain ⟨rowi, rowr, powr⟩ := o_rows hri oii orr ori ozero
  -- The entries of `k` and `g` at the states `i` and `r`.
  have kri : A 2 r i = 0 := by
    have h1 := (two_le_mul_entry (A 2) (A 0) r r hri.symm).trans (H.pass r r)
    rw [rowr, rowr, orr, mul_one] at h1
    refine eq_zero_of_mul_le_zero hr (le_of_add_le_add_right (a := A 2 r r) ?_)
    rwa [zero_add, mul_comm]
  have kpos : 0 < A 2 r r := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 := (two_le_mul_entry (A 2) (A 0) i r hri.symm).trans (H.pass i r)
    rw [rowi, rowi, rowr, orr, mul_one, h0, mul_zero, add_zero, add_zero] at h1
    have h2 : A 2 i i * A 0 i r ≤ 0 := le_of_add_le_add_right (a := A 2 i r) (by rwa [zero_add])
    exact absurd h2 (not_le.2 (mul_pos (zero_lt_one.trans_le (hi 2)) hr))
  have krow : ∀ q, q ≠ r → A 2 r q = 0 := fun q hq => by
    rcases eq_or_ne q i with h | h
    · rw [h, kri]
    · exact (kzero q h hq).2
  have krowr : ∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 2 * M) r q = A 2 r r * M r q :=
    mul_row_single krow
  have kii : A 2 i i = 1 := by
    have powii : (A 0 ^ N) i i = 1 := le_antisymm (slow.loop_le _) (one_le_loop (hi 0) _)
    have left : (A 2 * A 0 ^ N) i i = A 2 i i := by
      rw [mul_row_pair hri (fun p h1 h2 => (kzero p h1 h2).1), powii, powr, Matrix.one_apply_ne hri, mul_one,
        mul_zero, add_zero]
    refine le_antisymm (le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le (hi 2))) (hi 2)
    rw [mul_one]
    exact (H.sq_le_sandwich i).trans ((H.bound i i).trans_eq left)
  have kle : A 2 r r ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ kpos
    rw [mul_one]
    refine (H.sq_le_sandwich r).trans ((H.bound r r).trans_eq ?_)
    rw [krowr, powr, Matrix.one_apply_eq, mul_one]
  have grr : 2 ≤ A 1 r r := by
    have h1 := (two_le_mul_entry (A 1) (A 0 * A 0) i r hri.symm).trans (H.grow i r)
    rw [rowi, rowi, rowr, orr, mul_one, mul_one, add_comm (A 1 i r)] at h1
    have h2 : A 1 i i * (A 0 i r + A 0 i r) ≤ A 0 i r * A 1 r r := le_of_add_le_add_right h1
    refine le_of_mul_le_mul_left ?_ hr
    rw [mul_two]
    exact (le_mul_of_one_le_left' (hi 1)).trans h2
  -- The columns of `k` at the other states are zero.
  have kcol : ∀ q, q ≠ i → q ≠ r → ∀ p, A 2 p q = 0 := by
    intro q hqi hqr p
    rcases eq_or_ne p i with hpi | hpi
    · rw [hpi]
      exact (kzero q hqi hqr).1
    rcases eq_or_ne p r with hpr | hpr
    · rw [hpr]
      exact (kzero q hqi hqr).2
    obtain ⟨h, hh⟩ := out p hpi hpr
    rw [hh]
    have left : (A 2 * A 0 ^ N) i q = 0 := by
      have hpow := pow_rows_pair ozero N hqi hqr
      rw [mul_row_pair hri (fun p h1 h2 => (kzero p h1 h2).1), hpow.1, hpow.2, mul_zero, mul_zero, add_zero]
    have right : matW A (pump D h) i (s h) * A 2 (s h) q ≤ (A 2 * (matW A (pumps D) * A 2)) i q := by
      refine le_trans ?_ ((le_mul_of_one_le_left' (hi 2)).trans (mul_le_mul_entry _ _ i i q))
      exact (mul_le_mul_right' (H.pump_le_pumps h.isLt i (s h)) _).trans (mul_le_mul_entry _ _ i (s h) q)
    exact eq_zero_of_mul_le_zero (hpos h) (right.trans ((H.bound i q).trans_eq left))
  exact ⟨hdD, ⟨oii, orr, ori, fun q h1 h2 => ⟨(ozero q h1 h2).1, (ozero q h1 h2).2, kcol q h1 h2⟩, kii, kri,
    kpos, kle, grr⟩⟩

/-- In the case of `stSAt_block` no rule is strict at `(i, i)`. -/
theorem stSAt_weak_diag {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    ∀ ρ ∈ stSAt D N, matW A ρ.1 i i ≤ matW A ρ.2 i i := by
  have B : Block A i r := (stSAt_block hd hi hw hri hr).2
  have H := stRules_of_weak hw
  have ozero : ∀ q, q ≠ i → q ≠ r → A 0 i q = 0 ∧ A 0 r q = 0 := fun q h1 h2 =>
    ⟨(B.out q h1 h2).1, (B.out q h1 h2).2.1⟩
  obtain ⟨rowi, rowr, powr⟩ := o_rows hri B.o_ii B.o_rr B.o_ri ozero
  have kzero : ∀ q, q ≠ i → q ≠ r → A 2 i q = 0 ∧ A 2 r q = 0 := fun q h1 h2 =>
    ⟨(B.out q h1 h2).2.2 i, (B.out q h1 h2).2.2 r⟩
  have krow : ∀ q, q ≠ r → A 2 r q = 0 := fun q hq => by
    rcases eq_or_ne q i with h | h
    · rw [h, B.k_ri]
    · exact (kzero q h hq).2
  have krowr : ∀ (M : Matrix (Fin d) (Fin d) R) (q : Fin d), (A 2 * M) r q = A 2 r r * M r q :=
    mul_row_single krow
  -- The entry of `g` at `(r, i)` is zero.
  have gri : A 1 r i = 0 := by
    have h1 := (two_le_mul_entry (A 1) (A 0 * A 0) r r hri.symm).trans (H.grow r r)
    rw [rowi, rowr, rowr, B.o_rr, mul_one, mul_one] at h1
    refine eq_zero_of_mul_le_zero (add_pos hr hr) (le_of_add_le_add_right (a := A 1 r r) ?_)
    rwa [zero_add, mul_comm]
  -- The loop of `k o ^ N` at `i` has the weight one.
  have left : (A 2 * A 0 ^ N) i i = 1 := by
    have slow : Slow fun n => rowS (A 0 ^ n) i := row_slow (hi 0) (hi 1) H.grow
    have powii : (A 0 ^ N) i i = 1 := le_antisymm (slow.loop_le _) (one_le_loop (hi 0) _)
    rw [mul_row_pair hri (fun p h1 h2 => (kzero p h1 h2).1), powii, powr, Matrix.one_apply_ne hri, B.k_ii, mul_one,
      mul_zero, add_zero]
  -- The product of all words `pump D h` has a loop of at most one at `i` and the entry zero at `(r, i)`.
  have wii : matW A (pumps D) i i ≤ 1 := by
    have h1 : matW A (pumps D) i i * A 2 i i ≤ (matW A (pumps D) * A 2) i i := mul_le_mul_entry _ _ i i i
    have h2 : A 2 i i * (matW A (pumps D) * A 2) i i ≤ (A 2 * (matW A (pumps D) * A 2)) i i :=
      mul_le_mul_entry _ _ i i i
    rw [B.k_ii, mul_one] at h1
    rw [B.k_ii, one_mul] at h2
    exact h1.trans (h2.trans ((H.bound i i).trans_eq left))
  have wri : matW A (pumps D) r i = 0 := by
    have h1 : matW A (pumps D) r i * A 2 i i ≤ (matW A (pumps D) * A 2) r i := mul_le_mul_entry _ _ r i i
    rw [B.k_ii, mul_one] at h1
    have h2 := H.bound r i
    rw [krowr, krowr, powr, Matrix.one_apply_ne hri, mul_zero] at h2
    exact eq_zero_of_mul_le_zero B.k_pos ((mul_le_mul_left' h1 _).trans h2)
  have fri : ∀ j < D, matW A (fence D j) r i = 0 := by
    intro j _
    have hQ : matW A (((List.range D).filter (· ≠ j)).flatMap (pump D)) r i = 0 := by
      refine le_antisymm (le_trans ?_ wri.le) (zero_le _)
      exact matW_flatMap_sublist List.filter_sublist (fun x hx => H.one_le_pump (List.mem_range.1 hx)) r i
    rw [matW_fence, rowr, krowr, rowr, rowr, hQ, mul_zero]
  intro ρ hρ
  rcases stS_cases hρ with rfl | rfl | rfl | rfl | ⟨j, hj, rfl | rfl | rfl | rfl⟩
  · simp only [matW_cons, matW_nil, mul_one]
    rw [B.o_ii, Matrix.one_apply_eq]
  · simp only [matW_cons, matW_nil, mul_one]
    rw [rowi, gri, mul_zero, add_zero]
    exact entryLe_mul_one_le (one_le_mul_entries H.slack H.slack) i i
  · simp only [matW_cons, matW_nil, mul_one]
    rw [rowi, rowi, rowr, B.k_ri, mul_zero, add_zero, add_zero]
    exact entryLe_mul_one_le H.slack i i
  · simp only [matW_cons, matW_append, matW_nil, mul_one, matW_replicate]
    rw [left]
    have h := H.sq_le_sandwich i
    rwa [B.k_ii, one_mul] at h
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (Nat.zero_le (D + 1))
    rw [pow_zero, mul_one] at h
    rw [Matrix.one_apply_eq]
    exact (h i i).trans wii
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (show 1 ≤ D + 1 by omega)
    rw [pow_one] at h
    rw [Matrix.one_apply_eq]
    exact (((entryLe_one_le_mul (H.aa j hj)).trans h) i i).trans wii
  · simp only [matW_cons, matW_nil, mul_one]
    have h := H.le_pumps hj (show 1 ≤ D + 1 by omega)
    rw [pow_one] at h
    exact (h i i).trans (wii.trans (diag_of_one_le (one_le_mul_entries H.slack
      (one_le_mul_entries (H.vv j hj) (one_le_mul_entries (H.aa j hj) (H.aa j hj)))) i))
  · simp only [matW_cons, matW_append, matW_nil, mul_one]
    rw [rowi, fri j hj, mul_zero, add_zero]
    exact entryLe_mul_one_le (one_le_mul_entries (H.vv j hj) (H.vv j hj)) i i

/-- The letter `o` has an edge from `i` to another state, or its row `i` is the unit row. -/
theorem edge_or_unit_at {i : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) :
    (∃ r, r ≠ i ∧ 0 < A 0 i r) ∨ ∀ q, A 0 i q = (1 : Matrix (Fin d) (Fin d) R) i q := by
  have H := stRules_of_weak hw
  have slow : Slow fun n => rowS (A 0 ^ n) i := row_slow (hi 0) (hi 1) H.grow
  by_cases hr : ∃ r, r ≠ i ∧ 0 < A 0 i r
  · exact Or.inl hr
  refine Or.inr fun q => ?_
  rcases eq_or_ne q i with h | h
  · rw [h, Matrix.one_apply_eq]
    exact le_antisymm (by simpa using slow.loop_le 1) (hi 0)
  · rw [Matrix.one_apply_ne h.symm]
    by_contra h0
    exact hr ⟨q, h, pos_iff_ne_zero.2 h0⟩

/-- **The number of states.** An automaton that is compatible with `stSAt D N` and strict for one of its rules has at least
`D + 2` states. -/
theorem stSAt_states {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ stSAt D N, EntryLe (matW A ρ.2) (matW A ρ.1)) (hs : ∃ ρ ∈ stSAt D N, matW A ρ.2 i f < matW A ρ.1 i f) :
    D + 2 ≤ d := by
  rcases edge_or_unit_at hi hw with ⟨r, hri, hr⟩ | hrow
  · by_contra hd
    have h := (stSAt_block (show d ≤ D + 2 by omega) hi hw hri hr).1
    omega
  · obtain ⟨ρ, hρ, hlt⟩ := hs
    exact absurd hlt (not_lt.2 ((stSAt_weak_at hi hf hw hrow).1 ρ hρ))

/-! ## The specified exponent of the polynomial construction -/

theorem stS_weak_at {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) (hrow : ∀ q, A 0 i q = (1 : Matrix (Fin d) (Fin d) R) i q) :
    (∀ ρ ∈ stS D, matW A ρ.1 i f ≤ matW A ρ.2 i f) ∧ (A 2 * A 2) i f ≤ A 2 i f :=
  stSAt_weak_at (D := D) (N := budget D) hi hf hw hrow

theorem gadget_states {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    d = D + 2 ∧ ∃ s : Fin D → Fin d, Function.Injective s ∧ (∀ j, s j ≠ i) ∧ (∀ j, s j ≠ r) ∧
      (∀ q, q ≠ i → q ≠ r → ∃ j, q = s j) ∧ ∀ j : Fin D, 0 < matW A (pump D j) i (s j) ∧
        A 2 i (s j) = 0 ∧ A 2 r (s j) = 0 ∧ A 0 i (s j) = 0 ∧ A 0 r (s j) = 0 :=
  gadget_states_at (D := D) (N := budget D) hd hi hw hri hr

theorem stS_block {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    d = D + 2 ∧ Block A i r :=
  stSAt_block (D := D) (N := budget D) hd hi hw hri hr

theorem stS_weak_diag {i r : Fin d} (hd : d ≤ D + 2) (hi : ∀ a, 1 ≤ A a i i)
    (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) (hri : r ≠ i) (hr : 0 < A 0 i r) :
    ∀ ρ ∈ stS D, matW A ρ.1 i i ≤ matW A ρ.2 i i :=
  stSAt_weak_diag (D := D) (N := budget D) hd hi hw hri hr

theorem edge_or_unit {i : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) :
    (∃ r, r ≠ i ∧ 0 < A 0 i r) ∨ ∀ q, A 0 i q = (1 : Matrix (Fin d) (Fin d) R) i q :=
  edge_or_unit_at (D := D) (N := budget D) hi hw

theorem stS_states {i f : Fin d} (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1)) (hs : ∃ ρ ∈ stS D, matW A ρ.2 i f < matW A ρ.1 i f) :
    D + 2 ≤ d :=
  stSAt_states (D := D) (N := budget D) hi hf hw hs

end ObservationBoundary.Meta.MatrixTermination.Levels
