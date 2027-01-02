/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelDomains
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Cardinality
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

/-!
# The levels with exact numbers, and all inclusions between the levels

The union of the system `sys D p` of an equation and of the tower with `s` rules `upR` needs `D + 2` states and `s` steps
for all weights. It has a proof with `D + 3` states, `s` steps and natural weights. With `D + 2` states and at least `s`
steps it has a proof over `R` if and only if the equation has a solution in `R` (`exact_level`). So for each `d ≥ 2` and
`s ≥ 1` the levels over the nonnegative rational numbers and over the nonnegative real algebraic numbers contain systems
that need `d` states, `s` steps and weights outside the smaller domain (`half_level_steps`, `alg_level_steps`).

The pair `(rootX k, rootY k)` has a proof with two states and one step if the weights contain a number `β` with
`2 * β ^ k = 1`. Otherwise it has no proof at all, for any number of states and steps (`root_pair`, `root_pair_subring`). For
`k = 1` this separates the natural from the rational numbers, and for `k = 2` the rational from the algebraic numbers.

The nonnegative real numbers and the nonnegative real algebraic numbers prove the same pairs, for each number of states and
steps (`steps_real_iff_algebraic`). The entries of the real matrices are values of a homomorphism `e` from a commutative ring
to the real numbers. Homomorphisms to the real algebraic numbers approximate `e` and have the same zeros on a finite set
(`exists_algApprox`). So they keep the signs of finitely many polynomials in the entries. The construction adds one real
number after the other. A transcendental number gets rational values. An algebraic number gets the zeros near it of a
polynomial of least degree, which exist by a change of sign.

Together with the lower bounds for the states and steps this gives all inclusions between the levels (`domain_inclusions`).

-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix
open scoped NNReal

/-! ## One step for two systems with different letters -/

section Join

variable {d : ℕ}

/-- The letters below `N` have the matrices `P`, all other letters have the matrices `T`. -/
def splitM {R : Type*} (N : ℕ) (P T : ℕ → Matrix (Fin d) (Fin d) R) (y : ℕ) : Matrix (Fin d) (Fin d) R :=
  if y < N then P y else T y

/-- The rules of the tower use the letters from `N` on. -/
theorem tower_letters {N k : ℕ} {ρ : List ℕ × List ℕ} (hρ : ρ ∈ tower N k) : ∀ a ∈ ρ.1 ++ ρ.2, N ≤ a := by
  intro a ha
  rcases mem_tower hρ with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · simp only [upR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · simp only [dnR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega

/-- The matrices `twM` are compatible with the tower and strict for the rules that the step removes. -/
theorem tower_matrices {i f : Fin d} (hne : i ≠ f) {N k : ℕ} {ρ : List ℕ × List ℕ} (hρ : ρ ∈ tower N (k + 1)) :
    EntryLe (matW (fun y => twM i f k (y - N)) ρ.2) (matW (fun y => twM i f k (y - N)) ρ.1) ∧
      (ρ ∉ tower N k → matW (fun y => twM i f k (y - N)) ρ.2 i f < matW (fun y => twM i f k (y - N)) ρ.1 i f) := by
  have e1 : ∀ j, j < k → twM i f k j = 1 := fun j h => if_pos h
  have e2 : twM i f k k = tM i f := by rw [twM, if_neg (lt_irrefl _), if_pos rfl]
  have e3 : twM i f k (k + 1) = gM i f := by rw [twM, if_neg (by omega), if_neg (by omega)]
  rcases mem_tower hρ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp only [upR, matW_cons, matW_nil, mul_one, Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge j k with h | h
    · refine ⟨?_, fun h' => absurd (upR_mem h) h'⟩
      rw [e1 j h, mul_one, mul_one, one_mul]
      exact EntryLe.refl _
    · obtain rfl : j = k := le_antisymm (Nat.lt_succ_iff.1 hj) h
      rw [e2, e3, tM_gM hne]
      refine ⟨fun a b => Nat.le_add_right _ _, fun _ => ?_⟩
      rw [Matrix.add_apply, Matrix.single_apply_same]
      exact Nat.lt_succ_self _
  · simp only [dnR, matW_cons, matW_nil, mul_one, Nat.add_sub_cancel_left]
    refine ⟨twM_mono k j, fun h => ?_⟩
    obtain rfl : k = j + 1 := by
      by_contra h'
      exact h (dnR_mem (by omega))
    rw [e1 j (Nat.lt_succ_self j), e2, Matrix.one_apply_ne hne, tM, Matrix.add_apply, Matrix.one_apply_ne hne,
      Matrix.single_apply_same]
    exact Nat.zero_lt_one

variable {R : Type*} [CommSemiring R]

theorem matW_split_low {N : ℕ} {P T : ℕ → Matrix (Fin d) (Fin d) R} {w : List ℕ} (h : ∀ a ∈ w, a < N) :
    matW (splitM N P T) w = matW P w := by
  unfold matW
  exact congrArg List.prod (List.map_congr_left fun a ha => if_pos (h a ha))

theorem matW_split_high {N : ℕ} {P T : ℕ → Matrix (Fin d) (Fin d) R} {w : List ℕ} (h : ∀ a ∈ w, N ≤ a) :
    matW (splitM N P T) w = matW T w := by
  unfold matW
  exact congrArg List.prod (List.map_congr_left fun a ha => if_neg (not_lt.2 (h a ha)))

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- **One step for both systems.** An automaton over `R` for the rules `X` with letters below `N` and with two different
end states also makes one step for the tower with the letters from `N` on. -/
theorem join_step {N k : ℕ} {X Y : List (List ℕ × List ℕ)} (h0 : Y ⊆ X) {P : ℕ → Matrix (Fin d) (Fin d) R}
    {i f : Fin d} (hne : i ≠ f) (hi : ∀ a, 1 ≤ P a i i) (hf : ∀ a, 1 ≤ P a f f)
    (hw : ∀ ρ ∈ X, EntryLe (matW P ρ.2) (matW P ρ.1)) (hs : ∀ ρ ∈ X, ρ ∉ Y → matW P ρ.2 i f < matW P ρ.1 i f)
    (hN : ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a < N) : Step R d (X ++ tower N (k + 1)) (Y ++ tower N k) := by
  let T : ℕ → Matrix (Fin d) (Fin d) ℕ := fun y => twM i f k (y - N)
  let T' : ℕ → Matrix (Fin d) (Fin d) R := fun y => (T y).map (Nat.castRingHom R)
  have hT : ∀ w, matW T' w = (matW T w).map (Nat.castRingHom R) := fun w => matW_map _ _ _
  have low : ∀ ρ ∈ X, matW (splitM N P T') ρ.1 = matW P ρ.1 ∧ matW (splitM N P T') ρ.2 = matW P ρ.2 := fun ρ hρ =>
    ⟨matW_split_low fun a ha => hN ρ hρ a (List.mem_append_left _ ha),
      matW_split_low fun a ha => hN ρ hρ a (List.mem_append_right _ ha)⟩
  have high : ∀ ρ ∈ tower N (k + 1), matW (splitM N P T') ρ.1 = (matW T ρ.1).map (Nat.castRingHom R) ∧
      matW (splitM N P T') ρ.2 = (matW T ρ.2).map (Nat.castRingHom R) := fun ρ hρ =>
    ⟨(matW_split_high fun a ha => tower_letters hρ a (List.mem_append_left _ ha)).trans (hT _),
      (matW_split_high fun a ha => tower_letters hρ a (List.mem_append_right _ ha)).trans (hT _)⟩
  have loop : ∀ y a, 1 ≤ T' y a a := fun y a => by
    show (1 : R) ≤ ((twM i f k (y - N) a a : ℕ) : R)
    exact_mod_cast twM_loop (i := i) (f := f) k (y - N) a
  refine ⟨?_, splitM N P T', i, f, fun a => ?_, fun a => ?_, fun ρ hρ => ?_, fun ρ hρ hY => ?_⟩
  · intro ρ hρ
    rcases List.mem_append.1 hρ with hρ | hρ
    · exact List.mem_append_left _ (h0 hρ)
    · exact List.mem_append_right _ (tower_mono (Nat.le_succ k) hρ)
  · unfold splitM
    split_ifs
    · exact hi a
    · exact loop _ _
  · unfold splitM
    split_ifs
    · exact hf a
    · exact loop _ _
  · rcases List.mem_append.1 hρ with hρ | hρ
    · rw [(low ρ hρ).1, (low ρ hρ).2]
      exact hw ρ hρ
    · rw [(high ρ hρ).1, (high ρ hρ).2]
      exact fun a b => Nat.cast_le.2 ((tower_matrices hne hρ).1 a b)
  · rcases List.mem_append.1 hρ with hρ | hρ
    · rw [(low ρ hρ).1, (low ρ hρ).2]
      exact hs ρ hρ fun h => hY (List.mem_append_left _ h)
    · rw [(high ρ hρ).1, (high ρ hρ).2]
      exact Nat.cast_lt.2 ((tower_matrices hne hρ).2 fun h => hY (List.mem_append_right _ h))

/-- An automaton that is strict for all rules of `X` starts a proof with `k + 1` steps for `X` and the tower. -/
theorem union_steps {N : ℕ} {X : List (List ℕ × List ℕ)} {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d} (hne : i ≠ f)
    (hA : Compatible A i f X) (hN : ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a < N) (k : ℕ) :
    Steps R d (k + 1) (X ++ tower N (k + 1)) [] :=
  ⟨tower N k, join_step (Y := []) (List.nil_subset _) hne hA.initial hA.final hA.weak (fun ρ hρ _ => hA.strict ρ hρ) hN,
    (tower_chain hne k).cast⟩

end Join

/-- Some number is above all letters of a finite system. -/
theorem exists_letter_bound (X : List (List ℕ × List ℕ)) : ∃ N, ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a < N := by
  refine ⟨(X.flatMap fun ρ => ρ.1 ++ ρ.2).toFinset.sup id + 1, fun ρ hρ a ha => Nat.lt_succ_of_le ?_⟩
  exact Finset.le_sup (f := id) (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨ρ, hρ, ha⟩))

/-! ## The levels with exact numbers of states and steps -/

/-- For each equation some automaton with `D + 3` states, natural weights and two different end states is compatible with
the system and strict for all rules. -/
theorem exists_universal_ne (D : ℕ) (p : List (List ℕ) × List (List ℕ)) :
    ∃ (A : ℕ → Matrix (Fin (D + 3)) (Fin (D + 3)) ℕ) (i f : Fin (D + 3)), i ≠ f ∧ Compatible A i f (sys D p) :=
  Automaton.numbered (n := D + 3) (by rw [Automaton.card_St]; omega) 0
    (fun a => Automaton.uni_loop_q (R := ℕ) (D := D) a) (fun a => Automaton.uni_loop_f a) (Automaton.uni_falls p)

/-- **The exact level.** Let `d ≥ 2` and `s ≥ 1`, and let the numbers from `N` on be new letters for the system of the
equation `p`. The union of this system and the tower with `s` rules `upR` has a proof with `d + 1` states, `s` steps and
natural weights. For all weights `R` it has no proof with fewer than `d` states and no proof with fewer than `s` steps. For
each `t ≥ s` it has a proof with `d` states and `t` steps over `R` if and only if the equation has a solution in `R`. -/
theorem exact_level {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (p : List (List ℕ) × List (List ℕ)) {N : ℕ}
    (hN : ∀ ρ ∈ sys (d - 2) p, ∀ a ∈ ρ.1 ++ ρ.2, a < N) :
    Steps ℕ (d + 1) s (sys (d - 2) p ++ tower N s) [] ∧
    ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R],
      (∀ e t, e < d ∨ t < s → ¬ Steps R e t (sys (d - 2) p ++ tower N s) []) ∧
      ∀ t, s ≤ t → (Steps R d t (sys (d - 2) p ++ tower N s) [] ↔ Solvable R p) := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel] at hN ⊢
  refine ⟨?_, fun R => ?_⟩
  · obtain ⟨A, i, f, hne, hA⟩ := exists_universal_ne D p
    exact union_steps hne hA hN k
  · intro _ _ _ _ _
    refine ⟨fun e t het h => ?_, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases het with he | ht
      · obtain ⟨A, i, f, a, b, c, g⟩ := h.first (B := sys D p) sys_ne_nil (List.subset_append_left _ _)
        have := sys_states a b c g
        omega
      · have := tower_steps (R := R) h (List.subset_append_right (sys D p) (tower N (k + 1)))
        omega
    · obtain ⟨A, i, f, a, b, c, g⟩ := h.first (B := sys D p) sys_ne_nil (List.subset_append_left _ _)
      exact solvable_of_states a b c g
    · obtain ⟨m, hm⟩ := h
      obtain ⟨A, i, f, hne, hA⟩ := exists_of_solution (D := D) hm
      exact (union_steps hne hA hN k).mono (by omega) le_rfl ht

/-- A solution over `S` and no solution over `R` give a system that needs all `d` states, all `s` steps and the weights
`S`. -/
theorem separate_levels {R S : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S] [CanonicallyOrderedAdd S] [Archimedean S]
    {p : List (List ℕ) × List (List ℕ)} (h1 : Solvable S p) (h2 : ¬ Solvable R p) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ X : List (List ℕ × List ℕ), Steps S d s X [] ∧ (∀ t, ¬ Steps R d t X []) ∧
      ∀ (Q : Type) [CommSemiring Q] [LinearOrder Q] [IsStrictOrderedRing Q] [CanonicallyOrderedAdd Q] [Archimedean Q],
        ∀ e t, e < d ∨ t < s → ¬ Steps Q e t X [] := by
  obtain ⟨N, hN⟩ := exists_letter_bound (sys (d - 2) p)
  have h := (exact_level hd hs p hN).2
  refine ⟨sys (d - 2) p ++ tower N s, ((h S).2 s le_rfl).2 h1, fun t ht => ?_, fun Q => ?_⟩
  · rcases Nat.lt_or_ge t s with h3 | h3
    · exact (h R).1 d t (Or.inr h3) ht
    · exact h2 (((h R).2 t h3).1 ht)
  · intro _ _ _ _ _
    exact (h Q).1

/-- The equation `x + x = 1` has a solution in the nonnegative rational numbers. -/
theorem half_solvable : Solvable ℚ≥0 (([[0], [0]], [[]]) : List (List ℕ) × List (List ℕ)) :=
  ⟨fun _ => 2⁻¹, by
    show value _ [[0], [0]] = value _ [[]]
    rw [show ([[0], [0]] : List (List ℕ)) = [[0]] ++ [[0]] from rfl, value_append, value_unknown, value_one, ← two_mul]
    exact mul_inv_cancel₀ two_ne_zero⟩

/-- The equation `x + x = 1` has no solution in the natural numbers. -/
theorem half_not_solvable : ¬ Solvable ℕ (([[0], [0]], [[]]) : List (List ℕ) × List (List ℕ)) := by
  rintro ⟨m, hm⟩
  simp [value] at hm
  omega

/-- The square root of two is a nonnegative real algebraic number. -/
theorem sqrt_two_algebraic : IsAlgebraic ℚ ((NNReal.sqrt 2 : ℝ≥0) : ℝ) := by
  refine IsAlgebraic.of_pow (n := 2) two_pos ?_
  rw [pow_two, ← NNReal.coe_mul, NNReal.mul_self_sqrt]
  have h4 := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
  simpa using h4

/-- The equation `x x = 1 + 1` has a solution in the nonnegative real algebraic numbers. -/
theorem root_solvable : Solvable algNN (([[0, 0]], [[], []]) : List (List ℕ) × List (List ℕ)) :=
  ⟨fun _ => ⟨NNReal.sqrt 2, sqrt_two_algebraic⟩, by
    show value _ (mulP [[0]] [[0]]) = value _ ([[]] ++ [[]])
    rw [value_mulP, value_append, value_unknown, value_one]
    refine Subtype.ext ?_
    show NNReal.sqrt 2 * NNReal.sqrt 2 = 1 + 1
    rw [NNReal.mul_self_sqrt, one_add_one_eq_two]⟩

/-- The equation `x x = 1 + 1` has no solution in the nonnegative rational numbers. -/
theorem root_not_solvable : ¬ Solvable ℚ≥0 (([[0, 0]], [[], []]) : List (List ℕ) × List (List ℕ)) := by
  rintro ⟨m, hm⟩
  have h2 : m 0 * m 0 = 2 := by
    simp [value] at hm
    rw [hm]
    norm_num
  have h3 : ((m 0 : ℚ) : ℝ) * ((m 0 : ℚ) : ℝ) = 2 := by exact_mod_cast h2
  refine irrational_sqrt_two ⟨(m 0 : ℚ), ?_⟩
  rw [← h3, Real.sqrt_mul_self (by exact_mod_cast (m 0).2)]

/-- **Rational weights at each level.** For `d ≥ 2` and `s ≥ 1` some system has a proof with `d` states, `s` steps and
nonnegative rational weights. It has no proof with `d` states and natural weights. For all weights it has no proof with
fewer states and no proof with fewer steps. -/
theorem half_level_steps {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ∃ X : List (List ℕ × List ℕ),
    Steps ℚ≥0 d s X [] ∧ (∀ t, ¬ Steps ℕ d t X []) ∧
      ∀ (Q : Type) [CommSemiring Q] [LinearOrder Q] [IsStrictOrderedRing Q] [CanonicallyOrderedAdd Q] [Archimedean Q],
        ∀ e t, e < d ∨ t < s → ¬ Steps Q e t X [] :=
  separate_levels half_solvable half_not_solvable hd hs

/-- **Algebraic weights at each level.** For `d ≥ 2` and `s ≥ 1` some system has a proof with `d` states, `s` steps and
nonnegative real algebraic weights. It has no proof with `d` states and rational weights. For all weights it has no proof
with fewer states and no proof with fewer steps. -/
theorem alg_level_steps {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ∃ X : List (List ℕ × List ℕ),
    Steps algNN d s X [] ∧ (∀ t, ¬ Steps ℚ≥0 d t X []) ∧
      ∀ (Q : Type) [CommSemiring Q] [LinearOrder Q] [IsStrictOrderedRing Q] [CanonicallyOrderedAdd Q] [Archimedean Q],
        ∀ e t, e < d ∨ t < s → ¬ Steps Q e t X [] :=
  separate_levels root_solvable root_not_solvable hd hs

/-! ## A pair of systems for each root of two -/

section Roots

/-- The rules `ε → b`, `u → ε`, `bᵏ u → u u bᵏ` and `u u bᵏ → bᵏ u`. The letters `b`, `u` and `v` have the numbers `0`,
`1` and `2`. -/
def rootY (k : ℕ) : List (List ℕ × List ℕ) :=
  [([], [0]), ([1], []), (List.replicate k 0 ++ [1], 1 :: 1 :: List.replicate k 0),
    (1 :: 1 :: List.replicate k 0, List.replicate k 0 ++ [1])]

/-- The rules of `rootY k` and the rule `u v → u b v`. -/
def rootX (k : ℕ) : List (List ℕ × List ℕ) := ([1, 2], [1, 0, 2]) :: rootY k

/-- The rule `u v → u b v` is not a rule of `rootY k`. -/
theorem root_rule_notMem (k : ℕ) : (([1, 2], [1, 0, 2]) : List ℕ × List ℕ) ∉ rootY k := by
  simp [rootY]

/-- A proof from `X` to `Y` removes each rule of `X` outside `Y` in some step. The automaton of this step is compatible with
the rules of `Y` and strict for the removed rule. -/
theorem Steps.removes {R : Type*} [CommSemiring R] [LinearOrder R] {d : ℕ} {Y : List (List ℕ × List ℕ)}
    {ρ : List ℕ × List ℕ} (hY : ρ ∉ Y) : ∀ {t : ℕ} {X : List (List ℕ × List ℕ)}, Steps R d t X Y → ρ ∈ X →
      ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), (∀ a, 1 ≤ A a i i) ∧ (∀ a, 1 ≤ A a f f) ∧
        (∀ σ ∈ Y, EntryLe (matW A σ.2) (matW A σ.1)) ∧ matW A ρ.2 i f < matW A ρ.1 i f
  | 0, _, h, hX => absurd (h.1 hX) hY
  | t + 1, X, ⟨Z, h1, h2⟩, hX => by
    by_cases hZ : ρ ∈ Z
    · exact Steps.removes hY h2 hZ
    · obtain ⟨h0, A, i, f, a, b, c, e⟩ := h1
      exact ⟨A, i, f, a, b, fun σ hσ => c σ (h0 (h2.sub hσ)), e ρ hX hZ⟩

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- The matrices of the letters `b`, `u` and `v` with two states for a number `β`. -/
def rootM (β : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => !![1, 0; 0, β]
  | 1 => !![1, 1; 0, 1]
  | 2 => !![1, 0; 1, 1]
  | _ => 1

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem rootM_pow (β : R) (k : ℕ) : (!![1, 0; 0, β] : Matrix (Fin 2) (Fin 2) R) ^ k = !![1, 0; 0, β ^ k] := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, Matrix.mul_fin_two, pow_succ]; simp

/-- A number `β` with `2 β ^ k = 1` is below one. -/
theorem root_lt_one {β : R} {k : ℕ} (h : 2 * β ^ k = 1) : β < 1 := by
  by_contra hn
  have h1 : (1 : R) ≤ β ^ k := one_le_pow_of_one_le' (not_lt.1 hn) k
  have h2 : (2 : R) ≤ 1 := by
    calc (2 : R) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * β ^ k := mul_le_mul_left' h1 2
      _ = 1 := h
  exact absurd h2 (not_le.2 one_lt_two)

/-- **Two states.** A number `β` of the weights with `2 β ^ k = 1` gives an automaton with two states for the pair. Both end
states are the same. -/
theorem root_step {β : R} {k : ℕ} (h : 2 * β ^ k = 1) : Step R 2 (rootX k) (rootY k) := by
  have hβ := root_lt_one h
  have h2 : β ^ k + β ^ k = 1 := by rw [← two_mul, h]
  have e3 : matW (rootM β) (List.replicate k 0 ++ [1]) = !![1, 1; 0, β ^ k] := by
    rw [matW_append, matW_replicate, matW_single]
    show (!![1, 0; 0, β] : Matrix (Fin 2) (Fin 2) R) ^ k * !![1, 1; 0, 1] = _
    rw [rootM_pow, Matrix.mul_fin_two]
    simp
  have e4 : matW (rootM β) (1 :: 1 :: List.replicate k 0) = !![1, 1; 0, β ^ k] := by
    rw [matW_cons, matW_cons, matW_replicate]
    show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) * (!![1, 1; 0, 1] * !![1, 0; 0, β] ^ k) = _
    rw [rootM_pow, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [h2]
  have e5 : matW (rootM β) [1, 2] = !![1 + 1, 1; 1, 1] := by
    rw [matW_cons, matW_single]
    show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; 1, 1] = _
    rw [Matrix.mul_fin_two]
    simp
  have e6 : matW (rootM β) [1, 0, 2] = !![1 + β, β; β, β] := by
    rw [matW_cons, matW_cons, matW_single]
    show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) * (!![1, 0; 0, β] * !![1, 0; 1, 1]) = _
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp
  have loop : ∀ a, 1 ≤ rootM β a 0 0 := fun a => by
    rcases a with _ | _ | _ | a <;> simp [rootM]
  refine ⟨List.subset_cons_self _ _, rootM β, 0, 0, loop, loop, fun ρ hρ => ?_, fun ρ hρ hY => ?_⟩
  · simp only [rootX, rootY, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl
    · show EntryLe (matW (rootM β) [1, 0, 2]) (matW (rootM β) [1, 2])
      rw [e5, e6]
      intro p q
      fin_cases p <;> fin_cases q <;> simp [hβ.le]
    · show EntryLe (matW (rootM β) [0]) (matW (rootM β) [])
      rw [matW_single, matW_nil, Matrix.one_fin_two]
      show EntryLe (!![1, 0; 0, β] : Matrix (Fin 2) (Fin 2) R) _
      intro p q
      fin_cases p <;> fin_cases q <;> simp [hβ.le]
    · show EntryLe (matW (rootM β) []) (matW (rootM β) [1])
      rw [matW_single, matW_nil, Matrix.one_fin_two]
      show EntryLe _ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R)
      intro p q
      fin_cases p <;> fin_cases q <;> simp
    · rw [e3, e4]
      exact EntryLe.refl _
    · rw [e3, e4]
      exact EntryLe.refl _
  · rcases List.mem_cons.1 hρ with rfl | hρ
    · show matW (rootM β) [1, 0, 2] 0 0 < matW (rootM β) [1, 2] 0 0
      rw [e5, e6]
      show (1 : R) + β < 1 + 1
      exact add_lt_add_left hβ 1
    · exact absurd hρ hY

/-- Let `h` be the entries of a diagonal matrix with `h i = 1`, and let `h M = (M + M + M M) h` for a matrix `M` with a
positive entry in the row `i`. Among the states `q` with `M i q > 0` the largest number `h q` is one half. -/
theorem half_entry {d : ℕ} {M : Matrix (Fin d) (Fin d) R} {h : Fin d → R} {i : Fin d} (hi : h i = 1)
    (e : ∀ p q, h p * M p q = (M p q + M p q + (M * M) p q) * h q) (hp : ∃ p, 0 < M i p) : ∃ q, h q + h q = 1 := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun q => 0 < M i q) h
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  have hq0 : 0 < M i q := (Finset.mem_filter.1 hq).2
  have e0 := e i q
  rw [hi, one_mul] at e0
  have hh : 0 < h q := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, mul_zero] at e0
    exact hq0.ne' e0
  have hz : (M * M) i q = 0 := by
    by_contra hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : 0 < M i x := pos_iff_ne_zero.2 (left_ne_zero_of_mul hx)
    have h2 : 0 < M x q := pos_iff_ne_zero.2 (right_ne_zero_of_mul hx)
    have h3 : h x ≤ h q := hmax x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    have h4 : M x q * (h q + h q) ≤ M x q * h x := by
      calc M x q * (h q + h q) = (M x q + M x q) * h q := by ring
        _ ≤ (M x q + M x q + (M * M) x q) * h q := mul_le_mul_right' (le_add_right le_rfl) _
        _ = M x q * h x := by rw [← e x q, mul_comm]
    have h5 : h q + h q ≤ h q + 0 := by
      rw [add_zero]
      exact (le_of_mul_le_mul_left h4 h2).trans h3
    exact absurd (le_of_add_le_add_left h5) (not_le.2 hh)
  refine ⟨q, ?_⟩
  rw [hz, add_zero] at e0
  have h7 : M i q * (h q + h q) = M i q * 1 := by
    calc M i q * (h q + h q) = (M i q + M i q) * h q := by ring
      _ = M i q * 1 := by rw [← e0, mul_one]
  exact le_antisymm (le_of_mul_le_mul_left h7.le hq0) (le_of_mul_le_mul_left h7.ge hq0)

/-- **Each number of states and steps.** A proof for the pair over `R` contains a number `β` with `2 β ^ k = 1`. -/
theorem root_of_steps {d s k : ℕ} (h : Steps R d s (rootX k) (rootY k)) : ∃ β : R, 2 * β ^ k = 1 := by
  obtain ⟨A, i, f, hi, _, hw, hs⟩ := h.removes (root_rule_notMem k) List.mem_cons_self
  have r1 := hw ([], [0]) (by simp [rootY])
  have r2 := hw ([1], []) (by simp [rootY])
  have r3 := hw (List.replicate k 0 ++ [1], 1 :: 1 :: List.replicate k 0) (by simp [rootY])
  have r4 := hw (1 :: 1 :: List.replicate k 0, List.replicate k 0 ++ [1]) (by simp [rootY])
  simp only [matW_append, matW_replicate, matW_cons, matW_nil, mul_one] at r1 r2 r3 r4 hs
  have hb : A 0 = Matrix.diagonal fun p => A 0 p p := by
    ext p q
    rcases eq_or_ne p q with rfl | hne
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hne]
      have h1 := r1 p q
      rw [Matrix.one_apply_ne hne] at h1
      exact le_antisymm h1 (zero_le _)
  have bi : A 0 i i = 1 := by
    have h1 := r1 i i
    rw [Matrix.one_apply_eq] at h1
    exact le_antisymm h1 (hi 0)
  have hk : A 0 ^ k = Matrix.diagonal fun p => A 0 p p ^ k :=
    calc A 0 ^ k = (Matrix.diagonal fun p => A 0 p p) ^ k := congrArg (fun C => C ^ k) hb
      _ = Matrix.diagonal fun p => A 0 p p ^ k := Matrix.diagonal_pow _ _
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin d) (Fin d) R, A 1 = 1 + M := by
    have h1 : ∀ p q, ∃ c, A 1 p q = (1 : Matrix (Fin d) (Fin d) R) p q + c := fun p q => exists_add_of_le (r2 p q)
    choose c hc using h1
    exact ⟨Matrix.of c, by ext p q; rw [Matrix.add_apply, hc p q, Matrix.of_apply]⟩
  have e : ∀ p q, A 0 p p ^ k * M p q = (M p q + M p q + (M * M) p q) * A 0 q q ^ k := by
    intro p q
    have h1 : A 0 p p ^ k * A 1 p q = (A 1 * A 1) p q * A 0 q q ^ k := by
      have h2 := le_antisymm (r4 p q) (r3 p q)
      rw [← mul_assoc, hk, Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
      exact h2
    have h3 : (A 1 * A 1) p q = (1 : Matrix (Fin d) (Fin d) R) p q + (M p q + M p q + (M * M) p q) := by
      rw [hM, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
      simp only [Matrix.add_apply]
      ring
    have h4 : A 0 p p ^ k * (1 : Matrix (Fin d) (Fin d) R) p q = (1 : Matrix (Fin d) (Fin d) R) p q * A 0 q q ^ k := by
      rcases eq_or_ne p q with rfl | hne
      · rw [mul_comm]
      · rw [Matrix.one_apply_ne hne, mul_zero, zero_mul]
    rw [h3, hM, Matrix.add_apply, mul_add, add_mul, h4] at h1
    exact le_antisymm (le_of_add_le_add_left h1.le) (le_of_add_le_add_left h1.ge)
  have hp : ∃ p, 0 < M i p := by
    by_contra hn
    push_neg at hn
    have h0 : ∀ p, A 1 i p = (1 : Matrix (Fin d) (Fin d) R) i p := fun p => by
      rw [hM, Matrix.add_apply, le_antisymm (hn p) (zero_le _), add_zero]
    have h1 : ∀ C : Matrix (Fin d) (Fin d) R, (A 1 * C) i f = C i f := fun C => by
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun p _ => by rw [h0 p], ← Matrix.mul_apply, Matrix.one_mul]
    rw [h1, h1, hb, Matrix.diagonal_mul, bi, one_mul] at hs
    exact lt_irrefl _ hs
  obtain ⟨q, hq⟩ := half_entry (h := fun p => A 0 p p ^ k) (by show A 0 i i ^ k = 1; rw [bi, one_pow]) e hp
  exact ⟨A 0 q q, by rw [two_mul]; exact hq⟩

/-- **The pair for the `k`-th root of one half.** If the weights contain a number `β` with `2 β ^ k = 1`, the pair has a
proof with two states and one step. Otherwise it has no proof, for any number of states and steps. -/
theorem root_pair (k : ℕ) : ((∃ β : R, 2 * β ^ k = 1) → Step R 2 (rootX k) (rootY k)) ∧
    ((¬ ∃ β : R, 2 * β ^ k = 1) → ∀ d s, ¬ Steps R d s (rootX k) (rootY k)) :=
  ⟨fun ⟨_, h⟩ => root_step h, fun hn _ _ h => hn (root_of_steps h)⟩

/-- **The pair for a subring of the real numbers.** Let the weights be the nonnegative elements of a subring `S` of the real
numbers, and let `k ≥ 1`. If the number `2 ^ (-1 / k)` is in `S`, the pair has a proof with two states and one step. Otherwise
it has no proof, for any number of states and steps. -/
theorem root_pair_subring (S : Subring ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (-1 / (k : ℝ)) ∈ S → Step {x : S // 0 ≤ x} 2 (rootX k) (rootY k)) ∧
      ((2 : ℝ) ^ (-1 / (k : ℝ)) ∉ S → ∀ d s, ¬ Steps {x : S // 0 ≤ x} d s (rootX k) (rootY k)) := by
  have hk0 : k ≠ 0 := by omega
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  have h0 : ((2 : ℝ) ^ (-1 / (k : ℝ))) ^ k = 2⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hk', Real.rpow_neg_one]
  refine ⟨fun h => ?_, fun h d s h1 => h ?_⟩
  · refine root_step (β := ⟨⟨_, h⟩, (Real.rpow_pos_of_pos two_pos _).le⟩) (Subtype.ext (Subtype.ext ?_))
    show 2 * ((2 : ℝ) ^ (-1 / (k : ℝ))) ^ k = 1
    rw [h0]
    exact mul_inv_cancel₀ two_ne_zero
  · obtain ⟨β, hβ⟩ := root_of_steps h1
    have h2 : 2 * ((β : S) : ℝ) ^ k = 1 := congrArg (fun x : {x : S // 0 ≤ x} => ((x : S) : ℝ)) hβ
    have h3 : ((β : S) : ℝ) ^ k = ((2 : ℝ) ^ (-1 / (k : ℝ))) ^ k := by
      rw [h0]
      exact eq_inv_of_mul_eq_one_right h2
    have h5 : (0 : ℝ) ≤ ((β : S) : ℝ) := β.2
    have h4 : ((β : S) : ℝ) = (2 : ℝ) ^ (-1 / (k : ℝ)) :=
      (pow_left_inj₀ h5 (Real.rpow_nonneg two_pos.le _) hk0).1 h3
    rw [← h4]
    exact (β : S).2

end Roots

/-! ## Algebraic approximations of finitely many real numbers -/

section Approximation

open Filter Topology Polynomial

/-- The field of the real algebraic numbers. -/
local notation "𝔸" => algebraicClosure ℚ ℝ

variable {K : Type*} [CommRing K]

/-- The filter `l` on the homomorphisms from the ring `K` to the real algebraic numbers approximates the homomorphism `e` from
`K` to the real numbers. The values at each element `a` tend to `e a`. If `e a = 0`, the values at `a` are eventually zero. -/
structure AlgApprox (l : Filter (K →+* 𝔸)) (e : K →+* ℝ) : Prop where
  neBot : l.NeBot
  tends : ∀ a, Tendsto (fun φ : K →+* 𝔸 => ((φ a : 𝔸) : ℝ)) l (𝓝 (e a))
  zero : ∀ a, e a = 0 → ∀ᶠ φ in l, φ a = 0

theorem coe_map_sub (φ : K →+* 𝔸) (a b : K) : ((φ (a - b) : 𝔸) : ℝ) = ((φ a : 𝔸) : ℝ) - ((φ b : 𝔸) : ℝ) := by
  rw [map_sub]
  rfl

theorem coe_map_one (φ : K →+* 𝔸) : ((φ 1 : 𝔸) : ℝ) = 1 := by
  rw [map_one]
  rfl

/-- The only homomorphism on the integers. -/
theorem algApprox_int : AlgApprox (pure (Int.castRingHom 𝔸)) (Int.castRingHom ℝ) where
  neBot := pure_neBot
  tends a := by
    have h : ((Int.castRingHom 𝔸 a : 𝔸) : ℝ) = Int.castRingHom ℝ a := by simp
    rw [← h]
    exact tendsto_pure_nhds (fun φ : ℤ →+* 𝔸 => ((φ a : 𝔸) : ℝ)) _
  zero a ha := by
    have h : a = 0 := by simpa using ha
    rw [h]
    exact Eventually.of_forall fun φ => map_zero φ

section Signs

variable {l : Filter (K →+* 𝔸)} {e : K →+* ℝ}

/-- A positive value has positive approximations. -/
theorem AlgApprox.pos (h : AlgApprox l e) {a : K} (ha : 0 < e a) : ∀ᶠ φ in l, 0 < ((φ a : 𝔸) : ℝ) :=
  (tendsto_order.1 (h.tends a)).1 0 ha

/-- A nonnegative value has nonnegative approximations. -/
theorem AlgApprox.nonneg (h : AlgApprox l e) {a : K} (ha : 0 ≤ e a) : ∀ᶠ φ in l, 0 ≤ ((φ a : 𝔸) : ℝ) := by
  rcases ha.eq_or_lt with h0 | h0
  · filter_upwards [h.zero a h0.symm] with φ hφ
    rw [hφ]
    exact le_rfl
  · filter_upwards [h.pos h0] with φ hφ
    exact hφ.le

theorem AlgApprox.ne_zero (h : AlgApprox l e) {a : K} (ha : e a ≠ 0) : ∀ᶠ φ in l, φ a ≠ 0 := by
  filter_upwards [(h.tends a).eventually_ne ha] with φ h1 h2
  exact h1 (by rw [h2]; rfl)

/-- Let `p` be a polynomial and `y` a real number. Let some multiple `cᵏ g` of each polynomial `g` with the zero `y` be the sum
of a multiple of `p` and of a polynomial with coefficients in the kernel of `e`. If the approximations have zeros of `p` near
`y`, the values at `y` have algebraic approximations. -/
theorem AlgApprox.extend (h : AlgApprox l e) {y : ℝ} (p : K[X]) {c : K} (hc : e c ≠ 0)
    (h3 : ∀ g : K[X], g.eval₂ e y = 0 → ∃ (k : ℕ) (q r : K[X]), C c ^ k * g = q * p + r ∧ ∀ j, e (r.coeff j) = 0)
    (h4 : ∀ U ∈ l, ∀ V ∈ 𝓝 y, ∃ φ ∈ U, ∃ z : 𝔸, (z : ℝ) ∈ V ∧ p.eval₂ φ z = 0) :
    ∃ m : Filter (K[X] →+* 𝔸), AlgApprox m (eval₂RingHom e y) := by
  let m : Filter ((K →+* 𝔸) × 𝔸) := (l ×ˢ comap (fun z : 𝔸 => (z : ℝ)) (𝓝 y)) ⊓ 𝓟 {t | p.eval₂ t.1 t.2 = 0}
  have t1 : Tendsto Prod.fst m l := tendsto_fst.mono_left inf_le_left
  have t2 : Tendsto (fun t : (K →+* 𝔸) × 𝔸 => (t.2 : ℝ)) m (𝓝 y) :=
    (tendsto_comap.comp tendsto_snd).mono_left inf_le_left
  have t3 : ∀ᶠ t in m, p.eval₂ t.1 t.2 = 0 := mem_inf_of_right (mem_principal_self _)
  refine ⟨m.map fun t => eval₂RingHom t.1 t.2, ⟨?_, fun g => ?_, fun g hg => ?_⟩⟩
  · have h5 : m.NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨U1, hU1, U2, hU2, hU3⟩ := mem_prod_iff.1 hU
      obtain ⟨V, hV, hV2⟩ := mem_comap.1 hU2
      obtain ⟨φ, hφ, z, hz, h0⟩ := h4 U1 hU1 V hV
      exact ⟨(φ, z), hU3 ⟨hφ, hV2 hz⟩, h0⟩
    exact h5.map _
  · rw [tendsto_map'_iff]
    have h5 : ∀ t : (K →+* 𝔸) × 𝔸, ((eval₂RingHom t.1 t.2 g : 𝔸) : ℝ) =
        ∑ j ∈ Finset.range (g.natDegree + 1), ((t.1 (g.coeff j) : 𝔸) : ℝ) * (t.2 : ℝ) ^ j := fun t => by
      rw [coe_eval₂RingHom, eval₂_eq_sum_range]
      push_cast
      rfl
    have h6 : eval₂RingHom e y g = ∑ j ∈ Finset.range (g.natDegree + 1), e (g.coeff j) * y ^ j := by
      rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    rw [h6]
    refine Tendsto.congr (fun t => (h5 t).symm) ?_
    exact tendsto_finset_sum _ fun j _ => ((h.tends _).comp t1).mul (t2.pow j)
  · obtain ⟨k, q, r, h5, h6⟩ := h3 g hg
    have h8 : ∀ᶠ φ in l, ∀ j ∈ Finset.range (r.natDegree + 1), φ (r.coeff j) = 0 :=
      (eventually_all_finset _).2 fun j _ => h.zero _ (h6 j)
    rw [eventually_map]
    filter_upwards [t1.eventually (h.ne_zero hc), t1.eventually h8, t3] with t h9 h10 h11
    have h12 := congrArg (eval₂ t.1 t.2) h5
    rw [eval₂_mul, eval₂_pow, eval₂_C, eval₂_add, eval₂_mul, h11, mul_zero, zero_add] at h12
    have h13 : r.eval₂ t.1 t.2 = 0 := by
      rw [eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun j hj => by rw [h10 j hj, zero_mul]
    rw [h13] at h12
    exact (mul_eq_zero.1 h12).resolve_left (pow_ne_zero _ h9)

/-- Near a simple zero `y` of a polynomial `p` the approximations have zeros of `p`. These zeros are algebraic numbers. -/
theorem AlgApprox.root_near (h : AlgApprox l e) {y : ℝ} {p : K[X]} (hp : p.eval₂ e y = 0) (hc : e p.leadingCoeff ≠ 0)
    (hd : (derivative p).eval₂ e y ≠ 0) :
    ∀ U ∈ l, ∀ V ∈ 𝓝 y, ∃ φ ∈ U, ∃ z : 𝔸, (z : ℝ) ∈ V ∧ p.eval₂ φ z = 0 := by
  intro U hU V hV
  obtain ⟨Q, hQ⟩ : X - C y ∣ p.map e := dvd_iff_isRoot.2 (by rw [IsRoot, eval_map, hp])
  have hQy : Q.eval y ≠ 0 := by
    rw [eval₂_eq_eval_map, ← derivative_map, hQ] at hd
    simpa using hd
  have hfac : ∀ x, p.eval₂ e x = (x - y) * Q.eval x := fun x => by
    rw [eval₂_eq_eval_map, hQ, eval_mul, eval_sub, eval_X, eval_C]
  have hV' : V ∩ {x | 0 < Q.eval x * Q.eval y} ∈ 𝓝 y :=
    inter_mem hV ((isOpen_lt continuous_const (Q.continuous.mul continuous_const)).mem_nhds (mul_self_pos.2 hQy))
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hV'
  rw [Real.closedBall_eq_Icc] at hball
  have hl : y - η ≤ y + η := by linarith
  have a1 : 0 < Q.eval (y - η) * Q.eval y := (hball (Set.left_mem_Icc.2 hl)).2
  have a2 : 0 < Q.eval (y + η) * Q.eval y := (hball (Set.right_mem_Icc.2 hl)).2
  have a3 : 0 < Q.eval (y - η) * Q.eval (y + η) := by
    refine (mul_pos_iff_of_pos_right (mul_self_pos.2 hQy)).1 ?_
    calc 0 < (Q.eval (y - η) * Q.eval y) * (Q.eval (y + η) * Q.eval y) := mul_pos a1 a2
      _ = Q.eval (y - η) * Q.eval (y + η) * (Q.eval y * Q.eval y) := by ring
  have hneg : p.eval₂ e (y - η) * p.eval₂ e (y + η) < 0 := by
    have a5 : p.eval₂ e (y - η) * p.eval₂ e (y + η) = -(η * η * (Q.eval (y - η) * Q.eval (y + η))) := by
      rw [hfac, hfac]
      ring
    rw [a5]
    exact neg_neg_of_pos (mul_pos (mul_pos hη hη) a3)
  have hlim : ∀ x : ℝ, Tendsto (fun φ : K →+* 𝔸 => p.eval₂ ((algebraMap 𝔸 ℝ).comp φ) x) l (𝓝 (p.eval₂ e x)) := fun x => by
    simp only [eval₂_eq_sum_range]
    exact tendsto_finset_sum _ fun j _ => (h.tends _).mul tendsto_const_nhds
  have hev := (tendsto_order.1 ((hlim (y - η)).mul (hlim (y + η)))).2 0 hneg
  haveI := h.neBot
  obtain ⟨φ, ⟨h1, h2⟩, hφ⟩ := ((hev.and (h.ne_zero hc)).and (eventually_mem_set.2 hU)).exists
  have hf : Continuous fun x : ℝ => p.eval₂ ((algebraMap 𝔸 ℝ).comp φ) x := by
    simp only [eval₂_eq_eval_map]
    exact Polynomial.continuous _
  have h0 : (0 : ℝ) ∈ Set.uIcc (p.eval₂ ((algebraMap 𝔸 ℝ).comp φ) (y - η)) (p.eval₂ ((algebraMap 𝔸 ℝ).comp φ) (y + η)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.1 h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inr ⟨b2.le, b1.le⟩
    · exact Or.inl ⟨b1.le, b2.le⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hf.continuousOn h0
  rw [Set.uIcc_of_le hl] at hz
  have halg : IsAlgebraic 𝔸 z := by
    refine ⟨p.map φ, fun h5 => h2 ?_, ?_⟩
    · have h6 := congrArg (fun P : 𝔸[X] => P.coeff p.natDegree) h5
      simpa only [coeff_map, coeff_zero] using h6
    · rw [aeval_def, eval₂_map]
      exact hz0
  refine ⟨φ, hφ, ⟨z, mem_algebraicClosure_iff.2 (halg.restrictScalars ℚ)⟩, (hball hz).1, Subtype.ext ?_⟩
  exact (hom_eval₂ p φ (algebraMap 𝔸 ℝ) _).trans hz0

end Signs

/-- Division by a polynomial `p` of least degree among the polynomials with the zero `y` and with a coefficient outside the
kernel of `e`. The remainder has all coefficients in this kernel. -/
theorem pseudo_division {e : K →+* ℝ} {y : ℝ} {p : K[X]} (hm : 0 < p.natDegree) (hp : p.eval₂ e y = 0)
    (hmin : ∀ g : K[X], g.natDegree < p.natDegree → g.eval₂ e y = 0 → ∀ j, e (g.coeff j) = 0) :
    ∀ (n : ℕ) (g : K[X]), g.natDegree < n → g.eval₂ e y = 0 →
      ∃ (k : ℕ) (q r : K[X]), C p.leadingCoeff ^ k * g = q * p + r ∧ ∀ j, e (r.coeff j) = 0
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, g, h, h0 => by
    rcases Nat.lt_or_ge g.natDegree p.natDegree with h1 | h1
    · exact ⟨0, 0, g, by rw [pow_zero, one_mul, zero_mul, zero_add], hmin g h1 h0⟩
    · have h2 := natDegree_cancelLeads_lt_of_natDegree_le_natDegree h1 (hm.trans_le h1)
      have h3 : (p.cancelLeads g).eval₂ e y = 0 := by
        simp only [cancelLeads, eval₂_sub, eval₂_mul, h0, hp, mul_zero, sub_zero]
      obtain ⟨k, q, r, h4, h5⟩ := pseudo_division hm hp hmin n (p.cancelLeads g) (by omega) h3
      refine ⟨k + 1, q + C p.leadingCoeff ^ k * (C g.leadingCoeff * X ^ (g.natDegree - p.natDegree)), r, ?_, h5⟩
      have h6 : C p.leadingCoeff * g =
          p.cancelLeads g + C g.leadingCoeff * X ^ (g.natDegree - p.natDegree) * p := by
        rw [cancelLeads, Nat.sub_eq_zero_of_le h1, pow_zero, mul_one, sub_add_cancel]
      rw [pow_succ, mul_assoc, h6, mul_add, h4]
      ring

/-- **One more number.** If `e` has algebraic approximations and `y` is a real number, the values of the polynomials at `y`
have algebraic approximations. -/
theorem AlgApprox.step {l : Filter (K →+* 𝔸)} {e : K →+* ℝ} (h : AlgApprox l e) (y : ℝ) :
    ∃ m : Filter (K[X] →+* 𝔸), AlgApprox m (eval₂RingHom e y) := by
  classical
  by_cases hy : ∃ n, ∃ p : K[X], p.natDegree = n ∧ p.eval₂ e y = 0 ∧ ∃ j, e (p.coeff j) ≠ 0
  · obtain ⟨p, hn, hp, j, hj⟩ := Nat.find_spec hy
    have hmin : ∀ g : K[X], g.natDegree < p.natDegree → g.eval₂ e y = 0 → ∀ j, e (g.coeff j) = 0 := by
      intro g hg h0 j
      by_contra hne
      exact Nat.find_min hy (hn ▸ hg) ⟨g, rfl, h0, j, hne⟩
    have hc : e p.leadingCoeff ≠ 0 := by
      intro h0
      have h5 : p.eraseLead.eval₂ e y = 0 := by
        have h6 := congrArg (eval₂ e y) (eraseLead_add_C_mul_X_pow p)
        rw [eval₂_add, eval₂_mul, eval₂_C, h0, zero_mul, add_zero, hp] at h6
        exact h6
      have h7 : ∀ j, e (p.eraseLead.coeff j) = 0 := by
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h8 | h8
        · exact hmin _ h8 h5
        · intro j
          rw [h8, coeff_zero, map_zero]
      rcases eq_or_ne j p.natDegree with h9 | h9
      · rw [h9] at hj
        exact hj h0
      · exact hj (by rw [← eraseLead_coeff_of_ne j h9]; exact h7 j)
    have hm : 0 < p.natDegree := by
      refine Nat.pos_of_ne_zero fun h5 => hc ?_
      have h6 := eq_C_of_natDegree_eq_zero h5
      rw [h6, eval₂_C] at hp
      rw [leadingCoeff, h5]
      exact hp
    have hd : (derivative p).eval₂ e y ≠ 0 := by
      intro h0
      have h5 := hmin _ (natDegree_derivative_lt hm.ne') h0 (p.natDegree - 1)
      rw [coeff_derivative, Nat.sub_add_cancel hm, map_mul] at h5
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact hc h6
      · rw [map_add, map_natCast, map_one] at h6
        exact absurd h6 (by positivity)
    exact h.extend p hc (fun g hg => pseudo_division hm hp hmin _ g (Nat.lt_succ_self _) hg) (h.root_near hp hc hd)
  · push_neg at hy
    refine h.extend (0 : K[X]) (c := 1) (by rw [map_one]; exact one_ne_zero)
      (fun g hg => ⟨0, 0, g, by rw [pow_zero, one_mul, zero_mul, zero_add], hy _ g rfl hg⟩) fun U hU V hV => ?_
    haveI := h.neBot
    obtain ⟨φ, hφ⟩ := nonempty_of_mem hU
    obtain ⟨V', hV', hVo, hyV⟩ := mem_nhds_iff.1 hV
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hVo ⟨y, hyV⟩
    refine ⟨φ, hφ, algebraMap ℚ 𝔸 q, hV' ?_, eval₂_zero _ _⟩
    show algebraMap ℚ ℝ q ∈ V'
    rw [eq_ratCast]
    exact hq

/-- **Finitely many numbers.** Each finite list of real numbers consists of values of a homomorphism with algebraic
approximations. -/
theorem exists_algApprox : ∀ L : List ℝ, ∃ (K : Type) (_ : CommRing K) (l : Filter (K →+* 𝔸)) (e : K →+* ℝ),
    AlgApprox l e ∧ ∀ x ∈ L, ∃ g, e g = x
  | [] => ⟨ℤ, inferInstance, _, _, algApprox_int, fun x hx => absurd hx List.not_mem_nil⟩
  | y :: L => by
    obtain ⟨K, _, l, e, h, hL⟩ := exists_algApprox L
    obtain ⟨m, hm⟩ := h.step y
    refine ⟨K[X], inferInstance, m, eval₂RingHom e y, hm, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨X, eval₂_X _ _⟩
    · obtain ⟨g, hg⟩ := hL x hx
      exact ⟨C g, (eval₂_C _ _).trans hg⟩

/-! ## The same proofs for real and for algebraic weights -/

/-- **Algebraic weights.** Each step with nonnegative real weights gives a step with nonnegative real algebraic weights and the
same number of states. -/
theorem Step.algebraic {d : ℕ} {X Y : List (List ℕ × List ℕ)} (h : Step ℝ≥0 d X Y) : Step algNN d X Y := by
  classical
  obtain ⟨h0, B, i, f, hi, hf, hw, hs⟩ := h
  obtain ⟨N, hN⟩ := exists_letter_bound X
  let κ : ℕ → Fin (N + 1) := fun a => ⟨min a N, Nat.lt_succ_of_le (min_le_right a N)⟩
  have hκ : ∀ a, a < N → (κ a : ℕ) = a := fun a ha => min_eq_left ha.le
  obtain ⟨K, _, l, e, hl, hL⟩ := exists_algApprox
    ((Finset.univ : Finset (Fin (N + 1) × Fin d × Fin d)).toList.map fun t => ((B t.1 t.2.1 t.2.2 : ℝ≥0) : ℝ))
  have h3 : ∀ t : Fin (N + 1) × Fin d × Fin d, ∃ g, e g = ((B t.1 t.2.1 t.2.2 : ℝ≥0) : ℝ) := fun t =>
    hL _ (List.mem_map.2 ⟨t, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  choose g hg using h3
  let G : ℕ → Matrix (Fin d) (Fin d) K := fun a => Matrix.of fun p q => g (κ a, p, q)
  have he : ∀ w : List ℕ, (∀ a ∈ w, a < N) → ∀ p q, e (matW G w p q) = ((matW B w p q : ℝ≥0) : ℝ) := by
    intro w hN' p q
    have h5 : (matW G w).map e = (matW B w).map NNReal.toRealHom := by
      rw [← matW_map, ← matW_map]
      unfold matW
      refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
      ext p q
      show e (g (κ a, p, q)) = ((B a p q : ℝ≥0) : ℝ)
      rw [hg]
      show ((B (κ a : ℕ) p q : ℝ≥0) : ℝ) = _
      rw [hκ a (hN' a ha)]
    exact congrFun (congrFun h5 p) q
  have hN1 : ∀ ρ ∈ X, ∀ a ∈ ρ.1, a < N := fun ρ hρ a ha => hN ρ hρ a (List.mem_append_left _ ha)
  have hN2 : ∀ ρ ∈ X, ∀ a ∈ ρ.2, a < N := fun ρ hρ a ha => hN ρ hρ a (List.mem_append_right _ ha)
  have c1 : ∀ᶠ φ in l, ∀ t, 0 ≤ ((φ (g t) : 𝔸) : ℝ) :=
    eventually_all.2 fun t => hl.nonneg (by rw [hg]; exact NNReal.coe_nonneg _)
  have c2 : ∀ x : Fin d, (∀ a, 1 ≤ B a x x) → ∀ᶠ φ in l, ∀ u : Fin (N + 1), 0 ≤ ((φ (g (u, x, x) - 1) : 𝔸) : ℝ) :=
    fun x hx => eventually_all.2 fun u => hl.nonneg (by
      rw [map_sub, hg, map_one]
      exact sub_nonneg.2 (by exact_mod_cast hx u))
  have c4 : ∀ᶠ φ in l, ∀ ρ ∈ X.toFinset, ∀ p q, 0 ≤ ((φ (matW G ρ.1 p q - matW G ρ.2 p q) : 𝔸) : ℝ) := by
    refine (eventually_all_finset _).2 fun ρ hρ => eventually_all.2 fun p => eventually_all.2 fun q => hl.nonneg ?_
    have hρ' := List.mem_toFinset.1 hρ
    rw [map_sub, he _ (hN1 ρ hρ'), he _ (hN2 ρ hρ')]
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 (hw ρ hρ' p q))
  have c5 : ∀ᶠ φ in l, ∀ ρ ∈ X.toFinset, ρ ∉ Y → 0 < ((φ (matW G ρ.1 i f - matW G ρ.2 i f) : 𝔸) : ℝ) := by
    refine (eventually_all_finset _).2 fun ρ hρ => ?_
    have hρ' := List.mem_toFinset.1 hρ
    by_cases hY : ρ ∈ Y
    · exact Eventually.of_forall fun _ h => absurd hY h
    · have h6 : 0 < e (matW G ρ.1 i f - matW G ρ.2 i f) := by
        rw [map_sub, he _ (hN1 ρ hρ'), he _ (hN2 ρ hρ')]
        exact sub_pos.2 (NNReal.coe_lt_coe.2 (hs ρ hρ' hY))
      filter_upwards [hl.pos h6] with φ hφ _
      exact hφ
  haveI := hl.neBot
  obtain ⟨φ, ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := ((((c1.and (c2 i hi)).and (c2 f hf)).and c4).and c5).exists
  let A : ℕ → Matrix (Fin d) (Fin d) algNN := fun a => Matrix.of fun p q =>
    ⟨⟨((φ (g (κ a, p, q)) : 𝔸) : ℝ), d1 _⟩, mem_algebraicClosure_iff.1 (φ (g (κ a, p, q))).2⟩
  have hA : ∀ w p q, (((matW A w p q : algNN) : ℝ≥0) : ℝ) = ((φ (matW G w p q) : 𝔸) : ℝ) := by
    intro w p q
    have h5 : (matW A w).map (NNReal.toRealHom.comp algNN.subtype) = (matW G w).map ((algebraMap 𝔸 ℝ).comp φ) := by
      rw [← matW_map, ← matW_map]
      rfl
    exact congrFun (congrFun h5 p) q
  refine ⟨h0, A, i, f, fun a => ?_, fun a => ?_, fun ρ hρ p q => ?_, fun ρ hρ hY => ?_⟩
  · have h5 := d2 (κ a)
    rw [coe_map_sub, coe_map_one] at h5
    have h6 := sub_nonneg.1 h5
    exact h6
  · have h5 := d3 (κ a)
    rw [coe_map_sub, coe_map_one] at h5
    have h6 := sub_nonneg.1 h5
    exact h6
  · have h5 := d4 ρ (List.mem_toFinset.2 hρ) p q
    rw [coe_map_sub, ← hA, ← hA] at h5
    have h6 := sub_nonneg.1 h5
    exact h6
  · have h5 := d5 ρ (List.mem_toFinset.2 hρ) hY
    rw [coe_map_sub, ← hA, ← hA] at h5
    have h6 := sub_pos.1 h5
    exact h6

theorem Steps.algebraic {d : ℕ} : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps ℝ≥0 d s X Y → Steps algNN d s X Y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨Z, h1, h2⟩ => ⟨Z, h1.algebraic, h2.algebraic⟩

/-- **Equal levels.** For each number of states and steps the nonnegative real numbers and the nonnegative real algebraic
numbers prove the same pairs. -/
theorem steps_real_iff_algebraic {d s : ℕ} {X Y : List (List ℕ × List ℕ)} : Steps ℝ≥0 d s X Y ↔ Steps algNN d s X Y :=
  ⟨Steps.algebraic, Steps.map algNN.subtype subtype_strictMono⟩

/-- An equation has a solution in the nonnegative real numbers if and only if it has one in the nonnegative real algebraic
numbers. -/
theorem solvable_real_iff_algebraic (p : List (List ℕ) × List (List ℕ)) : Solvable ℝ≥0 p ↔ Solvable algNN p :=
  (step_iff (R := ℝ≥0) (D := 0)).symm.trans
    (Iff.trans ⟨Step.algebraic, Step.map algNN.subtype subtype_strictMono⟩ (step_iff (R := algNN) (D := 0)))

end Approximation

/-! ## All inclusions between the levels -/

section AllInclusions

/-- The four domains of the weights. -/
inductive Domain
  /-- the natural numbers -/
  | nat
  /-- the nonnegative rational numbers -/
  | rat
  /-- the nonnegative real algebraic numbers -/
  | alg
  /-- the nonnegative real numbers -/
  | real

/-- The pair `(X, Y)` has a proof with `d` states and `s` steps over the domain. -/
def Domain.Proves : Domain → ℕ → ℕ → List (List ℕ × List ℕ) → List (List ℕ × List ℕ) → Prop
  | .nat, d, s, X, Y => Steps ℕ d s X Y
  | .rat, d, s, X, Y => Steps ℚ≥0 d s X Y
  | .alg, d, s, X, Y => Steps algNN d s X Y
  | .real, d, s, X, Y => Steps ℝ≥0 d s X Y

/-- The set of the numbers of a domain. -/
def Domain.set : Domain → Set ℝ
  | .nat => {x | ∃ n : ℕ, (n : ℝ) = x}
  | .rat => {x | ∃ q : ℚ≥0, ((q : ℚ) : ℝ) = x}
  | .alg => {x | 0 ≤ x ∧ IsAlgebraic ℚ x}
  | .real => {x | 0 ≤ x}

/-- The position in the chain of the four domains. -/
def Domain.rank : Domain → ℕ
  | .nat => 0
  | .rat => 1
  | .alg => 2
  | .real => 3

theorem Domain.set_subset {W W' : Domain} (h : W.rank ≤ W'.rank) : W.set ⊆ W'.set := by
  have h1 : Domain.nat.set ⊆ Domain.rat.set := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℚ≥0), by simp⟩
  have h2 : Domain.rat.set ⊆ Domain.alg.set := by
    rintro _ ⟨q, rfl⟩
    refine ⟨by exact_mod_cast q.2, ?_⟩
    rw [← eq_ratCast (algebraMap ℚ ℝ)]
    exact isAlgebraic_algebraMap _
  have h3 : Domain.alg.set ⊆ Domain.real.set := fun x (hx : 0 ≤ x ∧ IsAlgebraic ℚ x) => hx.1
  cases W <;> cases W' <;> first
    | exact Set.Subset.rfl
    | exact absurd h (by decide)
    | exact h1
    | exact h2
    | exact h3
    | exact h1.trans h2
    | exact h2.trans h3
    | exact (h1.trans h2).trans h3

/-- One domain is a subset of another domain if and only if its position is at most the position of the other domain. -/
theorem Domain.set_subset_iff {W W' : Domain} : W.set ⊆ W'.set ↔ W.rank ≤ W'.rank := by
  refine ⟨fun h => ?_, Domain.set_subset⟩
  by_contra hr
  cases W' with
  | nat =>
    have h0 : (2 : ℝ)⁻¹ ∈ Domain.rat.set := ⟨2⁻¹, by simp⟩
    obtain ⟨n, hn⟩ := h (Domain.set_subset (W := .rat) (by simp only [Domain.rank] at hr ⊢; omega) h0)
    have h2 : ((n * 2 : ℕ) : ℝ) = 1 := by
      push_cast
      rw [hn]
      exact inv_mul_cancel₀ two_ne_zero
    have h3 : n * 2 = 1 := by exact_mod_cast h2
    omega
  | rat =>
    have h0 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ∈ Domain.alg.set := ⟨NNReal.coe_nonneg _, sqrt_two_algebraic⟩
    obtain ⟨q, hq⟩ := h (Domain.set_subset (W := .alg) (by simp only [Domain.rank] at hr ⊢; omega) h0)
    exact irrational_sqrt_two ⟨(q : ℚ), hq.trans (by simp)⟩
  | alg =>
    have hW : W = .real := by
      cases W with
      | real => rfl
      | nat => exact absurd (by decide) hr
      | rat => exact absurd (by decide) hr
      | alg => exact absurd (by decide) hr
    subst hW
    have h1 : (Set.Ici (0 : ℝ)).Countable := (Algebraic.countable ℚ ℝ).mono fun x hx => (h hx).2
    have h2 := h1.le_aleph0
    rw [Cardinal.mk_Ici_real] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  | real => exact hr (by cases W <;> decide)

/-- A proof over a domain is a proof over each larger domain. -/
theorem Domain.Proves.larger {W W' : Domain} (h : W.rank ≤ W'.rank) {d s : ℕ} {X Y : List (List ℕ × List ℕ)}
    (h1 : W.Proves d s X Y) : W'.Proves d s X Y := by
  have h2 : StrictMono (algebraMap ℚ≥0 ℝ≥0) := fun a b h => by simpa using h
  cases W <;> cases W' <;> first
    | exact h1
    | exact absurd h (by decide)
    | exact Steps.cast h1
    | exact Steps.map ratAlg ratAlg_strictMono h1
    | exact Steps.map (algebraMap ℚ≥0 ℝ≥0) h2 h1
    | exact Steps.map algNN.subtype subtype_strictMono h1

/-- A proof with more states and more steps. -/
theorem Domain.Proves.mono {W : Domain} {d d' s s' : ℕ} (h0 : 1 ≤ d) (hd : d ≤ d') (hs : s ≤ s')
    {X Y : List (List ℕ × List ℕ)} (h : W.Proves d s X Y) : W.Proves d' s' X Y := by
  cases W <;> exact Steps.mono h0 hd hs h

/-- The pair for `k = 1` separates the natural numbers from the three larger domains. -/
theorem half_pair {W : Domain} (hW : 1 ≤ W.rank) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    W.Proves d s (rootX 1) (rootY 1) ∧ ∀ d' s', ¬ Domain.nat.Proves d' s' (rootX 1) (rootY 1) := by
  constructor
  · have h1 : (2 : ℚ≥0) * 2⁻¹ ^ 1 = 1 := by
      rw [pow_one]
      exact mul_inv_cancel₀ two_ne_zero
    have h2 : Domain.rat.Proves d s (rootX 1) (rootY 1) := ((root_step h1).steps hs).mono (by omega) hd le_rfl
    exact Domain.Proves.larger (W := .rat) hW h2
  · refine (root_pair (R := ℕ) 1).2 ?_
    rintro ⟨β, h⟩
    rw [pow_one] at h
    omega

/-- The pair for `k = 2` separates the rational numbers from the two larger domains. -/
theorem root_two_pair {W : Domain} (hW : 2 ≤ W.rank) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    W.Proves d s (rootX 2) (rootY 2) ∧ ∀ d' s', ¬ Domain.rat.Proves d' s' (rootX 2) (rootY 2) := by
  constructor
  · have h0 : NNReal.sqrt 2⁻¹ * NNReal.sqrt 2⁻¹ = 2⁻¹ := NNReal.mul_self_sqrt _
    have h1 : IsAlgebraic ℚ ((NNReal.sqrt 2⁻¹ : ℝ≥0) : ℝ) := by
      refine IsAlgebraic.of_pow (n := 2) two_pos ?_
      rw [pow_two, ← NNReal.coe_mul, h0]
      have h4 := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2⁻¹
      simpa using h4
    have h2 : (2 : algNN) * (⟨NNReal.sqrt 2⁻¹, h1⟩ : algNN) ^ 2 = 1 := by
      refine Subtype.ext ?_
      show (2 : ℝ≥0) * NNReal.sqrt 2⁻¹ ^ 2 = 1
      rw [pow_two, h0]
      exact mul_inv_cancel₀ two_ne_zero
    have h3 : Domain.alg.Proves d s (rootX 2) (rootY 2) := ((root_step h2).steps hs).mono (by omega) hd le_rfl
    exact Domain.Proves.larger (W := .alg) hW h3
  · refine (root_pair (R := ℚ≥0) 2).2 ?_
    rintro ⟨β, h⟩
    refine root_not_solvable ⟨fun _ => 2 * β, ?_⟩
    show value _ (mulP [[0]] [[0]]) = value _ ([[]] ++ [[]])
    rw [value_mulP, value_append, value_unknown, value_one]
    calc (2 * β) * (2 * β) = 2 * (2 * β ^ 2) := by ring
      _ = 1 + 1 := by rw [h, mul_one, one_add_one_eq_two]

/-- **All inclusions between the levels.** Let `W` and `W'` be two of the four domains, and let `d ≥ 2` and `s ≥ 1`. Each pair
with a proof with `d` states and `s` steps over `W` has a proof with `d'` states and `s'` steps over `W'` if and only if
`d ≤ d'`, `s ≤ s'` and one of two conditions is true. Either `W` is a subset of `W'`, or `W` consists of the nonnegative real
numbers and `W'` of the nonnegative real algebraic numbers. -/
theorem domain_inclusions {W W' : Domain} {d s d' s' : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y, W.Proves d s X Y → W'.Proves d' s' X Y) ↔
      d ≤ d' ∧ s ≤ s' ∧ (W.set ⊆ W'.set ∨ W = .real ∧ W' = .alg) := by
  rw [Domain.set_subset_iff]
  constructor
  · intro h
    have h1 : d ≤ d' ∧ s ≤ s' := by
      by_contra hn
      obtain ⟨X, h1, h2⟩ := steps_not_subset hd hs hn
      have h3 : Domain.nat.Proves d s X [] := h1
      have h4 : W'.Proves d' s' X [] := h X [] (h3.larger (Nat.zero_le _))
      have h5 : Domain.real.Proves d' s' X [] := h4.larger (by cases W' <;> decide)
      exact h2 ℝ≥0 h5
    refine ⟨h1.1, h1.2, ?_⟩
    by_contra hn
    obtain ⟨hr, hW⟩ := not_or.1 hn
    cases W' with
    | nat =>
      have h2 := half_pair (W := W) (by simp only [Domain.rank] at hr ⊢; omega) hd hs
      exact h2.2 d' s' (h _ _ h2.1)
    | rat =>
      have h2 := root_two_pair (W := W) (by simp only [Domain.rank] at hr ⊢; omega) hd hs
      exact h2.2 d' s' (h _ _ h2.1)
    | alg =>
      cases W with
      | real => exact hW ⟨rfl, rfl⟩
      | nat => exact hr (by decide)
      | rat => exact hr (by decide)
      | alg => exact hr (by decide)
    | real => exact hr (by cases W <;> decide)
  · rintro ⟨h1, h2, h3⟩ X Y h
    have h4 : W'.Proves d s X Y := by
      rcases h3 with h3 | ⟨rfl, rfl⟩
      · exact h.larger h3
      · exact Steps.algebraic h
    exact h4.mono (by omega) h1 h2

end AllInclusions

end ObservationBoundary.Meta.MatrixTermination.Levels
