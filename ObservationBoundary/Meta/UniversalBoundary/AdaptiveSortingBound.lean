import ObservationBoundary.Meta.UniversalBoundary.SortingComparisonBound

/-!
# Adaptive and randomized comparison sorting under the counting theorem

`SortingComparisonBound` proves `n! ≤ 2^k` for algorithms whose `k` comparisons are fixed in advance.
This module removes that restriction. An adaptive deterministic comparison algorithm is a comparison
tree: each node compares the keys at two positions and continues in one of two subtrees, so every
question may depend on the earlier answers, and each leaf names an output permutation. The depth of
the tree bounds the number of comparisons on every input.

* `run_eq_decode_transcript` and `transcript_licenses_of_sortsAll`: the output is a function of the
  answer transcript, so a correct tree has a transcript observer that licenses the sorting verdict.
* `correctInputs_card_le`: a tree sorts at most `2 ^ depth` inputs correctly, since every correctly
  sorted input is one of at most `2 ^ depth` leaf outputs.
* `adaptive_comparison_count_lower_bound`: a tree that sorts every input satisfies
  `n! ≤ 2 ^ depth`; with at most `k` comparisons on every input, `n! ≤ 2 ^ k`.
* `randomized_comparison_success_bound`: for a family of trees indexed by a finite seed type, some
  input is sorted correctly by at most a fraction `2 ^ k / n!` of the seeds.
* `randomized_zeroError_comparison_count_lower_bound`: a randomized algorithm that sorts every input
  under every seed satisfies `n! ≤ 2 ^ k`.

Ledger row 12-010 (b); Higher Order Boundary Section 9 (`Sorting`); submission
`thm:permitted-equivalence`, `thm:finite-experiment-bank` (adaptive experiments).
Relation: equality on Boolean comparison transcripts. Closure: not applicable.
Strategy: adaptive deterministic comparisons; randomized algorithms as finite families of them.
Trust: kernel and Mathlib only.
-/

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniversalBoundary.AdaptiveSortingBound

open scoped Nat
open ObservationBoundary.Meta.UniversalBoundary.SortingComparisonBound
open ObservationBoundary.Meta.OperationalInexpressibility.LicenseCriterion

/-! ## Comparison trees -/

/-- An adaptive deterministic comparison algorithm on `n` keys: a leaf names its output permutation;
a node compares the keys at positions `i` and `j` and continues in `less` when the key at `i` is
smaller, in `notLess` otherwise. -/
inductive ComparisonTree (n : Nat) : Type where
  | leaf (out : Equiv.Perm (Fin n)) : ComparisonTree n
  | node (i j : Fin n) (less notLess : ComparisonTree n) : ComparisonTree n

namespace ComparisonTree

variable {n : Nat}

/-- The largest number of comparisons on a path from the root to a leaf. -/
def depth : ComparisonTree n → Nat
  | leaf _ => 0
  | node _ _ l r => max (depth l) (depth r) + 1

/-- The output of the tree on an input. -/
def run : ComparisonTree n → Input n → Equiv.Perm (Fin n)
  | leaf out, _ => out
  | node i j l r, p => if p i < p j then run l p else run r p

/-- The answers given on an input, in the order the questions are asked. -/
def transcript : ComparisonTree n → Input n → List Bool
  | leaf _, _ => []
  | node i j l r, p => if p i < p j then true :: transcript l p else false :: transcript r p

/-- The output reached by following a list of answers from the root. -/
def decode : ComparisonTree n → List Bool → Equiv.Perm (Fin n)
  | leaf out, _ => out
  | node _ _ l _, true :: bs => decode l bs
  | node _ _ _ r, false :: bs => decode r bs
  | node _ _ l _, [] => decode l []

/-- The outputs named by the leaves, from left to right. -/
def outputs : ComparisonTree n → List (Equiv.Perm (Fin n))
  | leaf out => [out]
  | node _ _ l r => outputs l ++ outputs r

/-- Proves: the output is the decoding of the answer transcript, so it is a function of the
transcript.
Does not prove: anything about correctness.
Relation: equality of permutations. Trust: kernel only.
Scope: every tree and every input. -/
theorem run_eq_decode_transcript (T : ComparisonTree n) (p : Input n) :
    run T p = decode T (transcript T p) := by
  induction T with
  | leaf out => rfl
  | node i j l r ihl ihr =>
      by_cases h : p i < p j
      · simp only [run, transcript, h, if_true, decode]
        exact ihl
      · simp only [run, transcript, h, if_false, decode]
        exact ihr

/-- Proves: no transcript is longer than the depth.
Does not prove: equality; shallow branches give shorter transcripts.
Relation: list length. Trust: kernel only. Scope: every tree and every input. -/
theorem transcript_length_le (T : ComparisonTree n) (p : Input n) :
    (transcript T p).length ≤ depth T := by
  induction T with
  | leaf out => simp [transcript, depth]
  | node i j l r ihl ihr =>
      by_cases h : p i < p j
      · simp only [transcript, h, if_true, List.length_cons, depth]
        have := le_max_left (depth l) (depth r)
        omega
      · simp only [transcript, h, if_false, List.length_cons, depth]
        have := le_max_right (depth l) (depth r)
        omega

/-- Proves: the output on every input is one of the leaf outputs.
Does not prove: that every leaf output is reached.
Relation: list membership. Trust: kernel only. Scope: every tree and every input. -/
theorem run_mem_outputs (T : ComparisonTree n) (p : Input n) : run T p ∈ outputs T := by
  induction T with
  | leaf out => simp [run, outputs]
  | node i j l r ihl ihr =>
      by_cases h : p i < p j
      · simp only [run, h, if_true, outputs, List.mem_append]
        exact Or.inl ihl
      · simp only [run, h, if_false, outputs, List.mem_append]
        exact Or.inr ihr

/-- Proves: a tree of depth `d` has at most `2 ^ d` leaves.
Does not prove: equality; an unbalanced tree has fewer.
Relation: list length. Trust: kernel only. Scope: every tree. -/
theorem outputs_length_le (T : ComparisonTree n) : (outputs T).length ≤ 2 ^ depth T := by
  induction T with
  | leaf out => simp [outputs, depth]
  | node i j l r ihl ihr =>
      simp only [outputs, List.length_append, depth]
      have hl : 2 ^ depth l ≤ 2 ^ max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have hr : 2 ^ depth r ≤ 2 ^ max (depth l) (depth r) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_succ]
      omega

/-- The tree sorts every input: its output is the input permutation, the sorting verdict. -/
def SortsAll (T : ComparisonTree n) : Prop :=
  ∀ p : Input n, run T p = sortingVerdict p

/-- The inputs that the tree sorts correctly. -/
noncomputable def correctInputs (T : ComparisonTree n) : Finset (Input n) := by
  classical
  exact Finset.univ.filter (fun p => run T p = sortingVerdict p)

theorem mem_correctInputs (T : ComparisonTree n) (p : Input n) :
    p ∈ correctInputs T ↔ run T p = sortingVerdict p := by
  classical
  simp [correctInputs]

end ComparisonTree

open ComparisonTree

/-! ## The observer form -/

/-- **The adaptive transcript licenses the sorting verdict.** A tree that sorts every input has a
transcript observer under which equal transcripts force equal verdicts.
Proves: `Licensed (transcript T) sortingVerdict` from `SortsAll T`.
Does not prove: the converse.
Relation: `Licensed` for the transcript observer and the sorting verdict.
Trust: kernel only. Scope: every comparison tree. -/
theorem transcript_licenses_of_sortsAll {n : Nat} (T : ComparisonTree n) (h : SortsAll T) :
    Licensed (transcript T) sortingVerdict := by
  intro p q hpq
  rw [← h p, ← h q, run_eq_decode_transcript, run_eq_decode_transcript, hpq]

/-! ## The counting theorem for adaptive algorithms -/

/-- Proves: a comparison tree sorts at most `2 ^ depth` inputs correctly: every correctly sorted
input equals a leaf output.
Does not prove: that the bound is attained.
Relation: cardinality of the correct set. Trust: kernel only. Scope: every comparison tree. -/
theorem correctInputs_card_le {n : Nat} (T : ComparisonTree n) :
    (correctInputs T).card ≤ 2 ^ depth T := by
  classical
  have hsub : correctInputs T ⊆ (outputs T).toFinset := by
    intro p hp
    rw [mem_correctInputs] at hp
    rw [List.mem_toFinset]
    have hm := run_mem_outputs T p
    rw [hp] at hm
    exact hm
  calc (correctInputs T).card ≤ (outputs T).toFinset.card := Finset.card_le_card hsub
    _ ≤ (outputs T).length := List.toFinset_card_le _
    _ ≤ 2 ^ depth T := outputs_length_le T

/-- **The adaptive comparison-sorting lower bound.** A comparison tree that sorts every input of `n`
keys satisfies `n! ≤ 2 ^ depth`.
Proves: `(Fintype.card (Fin n))! ≤ 2 ^ depth T` from `SortsAll T`; every question may depend on the
earlier answers.
Does not prove: an upper bound, or a bound on the expected number of comparisons.
Relation: cardinality of the correct set. Closure: not applicable.
Strategy: adaptive deterministic comparisons. Trust: kernel only.
Scope: every comparison tree on `n` keys. -/
theorem adaptive_comparison_count_lower_bound {n : Nat} (T : ComparisonTree n)
    (h : SortsAll T) : (Fintype.card (Fin n))! ≤ 2 ^ depth T := by
  classical
  have hall : correctInputs T = Finset.univ := by
    ext p
    simp only [mem_correctInputs, Finset.mem_univ, iff_true]
    exact h p
  calc (Fintype.card (Fin n))! = Fintype.card (Input n) := Fintype.card_perm.symm
    _ = (Finset.univ : Finset (Input n)).card := Finset.card_univ.symm
    _ = (correctInputs T).card := by rw [hall]
    _ ≤ 2 ^ depth T := correctInputs_card_le T

/-- Proves: a comparison tree that sorts every input with at most `k` comparisons on every input
satisfies `n! ≤ 2 ^ k`.
Does not prove: an upper bound.
Relation: cardinality. Strategy: adaptive deterministic comparisons. Trust: kernel only.
Scope: every comparison tree of depth at most `k`. -/
theorem adaptive_comparison_count_lower_bound_of_depth_le {n k : Nat} (T : ComparisonTree n)
    (h : SortsAll T) (hk : depth T ≤ k) : (Fintype.card (Fin n))! ≤ 2 ^ k :=
  (adaptive_comparison_count_lower_bound T h).trans (Nat.pow_le_pow_right (by norm_num) hk)

/-! ## Randomized algorithms -/

/-- The number of seeds whose tree sorts the input correctly. -/
noncomputable def seedsSorting {n : Nat} {R : Type} [Fintype R] (T : R → ComparisonTree n)
    (p : Input n) : Nat := by
  classical
  exact (Finset.univ.filter (fun r => p ∈ correctInputs (T r))).card

/-- **The randomized comparison-sorting bound.** For a family of comparison trees indexed by a
finite seed type, each with at most `k` comparisons on every input, some input is sorted correctly
by at most a fraction `2 ^ k / n!` of the seeds: the number of seeds that sort it, times `n!`, is at
most the number of seeds times `2 ^ k`.
Proves: the averaging bound over seeds, from `correctInputs_card_le` and a double count.
Does not prove: a bound on the expected number of comparisons.
Relation: cardinality of seed sets. Strategy: a finite family of adaptive deterministic trees.
Trust: kernel only. Scope: every finite seed type and every family of trees of depth at most `k`. -/
theorem randomized_comparison_success_bound {n k : Nat} {R : Type} [Fintype R]
    (T : R → ComparisonTree n) (hk : ∀ r, depth (T r) ≤ k) :
    ∃ p : Input n, seedsSorting T p * (Fintype.card (Fin n))! ≤ Fintype.card R * 2 ^ k := by
  classical
  by_contra hcon
  push_neg at hcon
  have hcount : ∑ p : Input n, seedsSorting T p ≤ Fintype.card R * 2 ^ k := by
    calc ∑ p : Input n, seedsSorting T p
        = ∑ p : Input n, ∑ r : R, (if p ∈ correctInputs (T r) then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          unfold seedsSorting
          rw [Finset.card_filter]
      _ = ∑ r : R, ∑ p : Input n, (if p ∈ correctInputs (T r) then 1 else 0) := Finset.sum_comm
      _ = ∑ r : R, (correctInputs (T r)).card := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext p
          simp
      _ ≤ ∑ _r : R, 2 ^ k := by
          apply Finset.sum_le_sum
          intro r _
          exact (correctInputs_card_le (T r)).trans (Nat.pow_le_pow_right (by norm_num) (hk r))
      _ = Fintype.card R * 2 ^ k := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsumR : ∑ p : Input n, seedsSorting T p * (Fintype.card (Fin n))! ≤
      (Fintype.card (Fin n))! * (Fintype.card R * 2 ^ k) := by
    rw [← Finset.sum_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hcount
  have hsumL : ∑ _p : Input n, Fintype.card R * 2 ^ k =
      (Fintype.card (Fin n))! * (Fintype.card R * 2 ^ k) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Input n))
    (fun p _ => hcon p)
  rw [hsumL] at hlt
  exact absurd hlt (not_lt.mpr hsumR)

/-- **Zero-error randomized sorting.** A family of comparison trees indexed by a nonempty finite
seed type, each with at most `k` comparisons on every input and each sorting every input, satisfies
`n! ≤ 2 ^ k`.
Proves: the comparison-sorting lower bound for randomized algorithms that never err.
Does not prove: a bound for algorithms that err with positive probability; that is
`randomized_comparison_success_bound`.
Relation: cardinality. Trust: kernel only.
Scope: every nonempty finite seed type and every family of correct trees of depth at most `k`. -/
theorem randomized_zeroError_comparison_count_lower_bound {n k : Nat} {R : Type} [Fintype R]
    [Nonempty R] (T : R → ComparisonTree n) (hk : ∀ r, depth (T r) ≤ k)
    (hsorts : ∀ r, SortsAll (T r)) : (Fintype.card (Fin n))! ≤ 2 ^ k := by
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  exact adaptive_comparison_count_lower_bound_of_depth_le (T r) (hsorts r) (hk r)

/-! ## Non-vacuity -/

/-- The tree on two keys that compares them once and outputs the matching permutation. -/
def twoKeySorter : ComparisonTree 2 :=
  .node 0 1 (.leaf (Equiv.refl _)) (.leaf (Equiv.swap 0 1))

/-- Proves: `twoKeySorter` sorts every permutation of two keys with one comparison, so the
hypothesis of `adaptive_comparison_count_lower_bound` is inhabited; the bound reads `2! ≤ 2 ^ 1`.
Does not prove: anything about larger inputs.
Relation: equality of permutations. Trust: kernel only, by `decide` over the two permutations.
Scope: the tree `twoKeySorter` (ledger row 12-010 (b), non-vacuity). -/
theorem twoKeySorter_sortsAll : SortsAll twoKeySorter ∧ depth twoKeySorter = 1 := by
  refine ⟨fun p => ?_, rfl⟩
  have hrun : run twoKeySorter p =
      if p 0 < p 1 then Equiv.refl (Fin 2) else Equiv.swap 0 1 := by
    by_cases h : p 0 < p 1 <;> simp [twoKeySorter, run, h]
  rw [hrun]
  have hne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  have hne' : (p 0).val ≠ (p 1).val := fun h => hne (Fin.ext h)
  have h0 := (p 0).isLt
  have h1 := (p 1).isLt
  split_ifs with hlt
  · have hlt' : (p 0).val < (p 1).val := hlt
    have e0 : p 0 = 0 := Fin.ext (by simp; omega)
    have e1 : p 1 = 1 := Fin.ext (by simp; omega)
    ext x
    fin_cases x <;> simp [sortingVerdict, e0, e1]
  · have hlt' : ¬ (p 0).val < (p 1).val := hlt
    have e0 : p 0 = 1 := Fin.ext (by simp; omega)
    have e1 : p 1 = 0 := Fin.ext (by simp; omega)
    ext x
    fin_cases x <;> simp [sortingVerdict, e0, e1]

end ObservationBoundary.Meta.UniversalBoundary.AdaptiveSortingBound
