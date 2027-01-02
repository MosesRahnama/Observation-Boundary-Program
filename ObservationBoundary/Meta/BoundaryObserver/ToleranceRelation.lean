set_option autoImplicit false

/-!
# A heap of grains: a tolerance relation on counts

The states `Fin (n + 1)` count the grains of a heap, from `0` to `n`. Two counts are alike if they
differ by at most one grain. This module states the worked case that follows Proposition
`prop:tables` of the observation-principle manuscript. The relation is reflexive and symmetric. For
`2 ≤ n` it is not transitive, so it is the kernel of no observer. A map that takes one value on every
pair of adjacent counts is constant. A two-valued test with different values at `0` and at `n`
changes value between two adjacent counts.

Relation: `Alike` on `Fin (n + 1)`; no rewriting relation.
Property: not applicable. Strategy: not applicable.
Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
Non-vacuity: `exists_test_ne` supplies, for every `n ≥ 1`, a test with different values at `0` and
at `n`; the hypothesis `2 ≤ n` holds at `n = 2`.
-/

namespace ObservationBoundary.Meta.BoundaryObserver.ToleranceRelation

universe u

variable {n : Nat}

/-- Two counts of grains are alike if they differ by at most one grain. -/
def Alike (i j : Fin (n + 1)) : Prop :=
  (i : Nat) ≤ (j : Nat) + 1 ∧ (j : Nat) ≤ (i : Nat) + 1

/-- Proves: every count is alike to itself. Trust: kernel-only. -/
theorem alike_refl (i : Fin (n + 1)) : Alike i i :=
  ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- Proves: the relation `Alike` is symmetric. Trust: kernel-only. -/
theorem alike_symm {i j : Fin (n + 1)} (h : Alike i j) : Alike j i :=
  ⟨h.2, h.1⟩

/-- Proves: for `2 ≤ n` the relation `Alike` is not transitive. The counts `0` and `1` are alike,
the counts `1` and `2` are alike, and the counts `0` and `2` differ by two grains.
Trust: kernel-only. -/
theorem alike_not_transitive (hn : 2 ≤ n) :
    ¬ ∀ i j k : Fin (n + 1), Alike i j → Alike j k → Alike i k := by
  intro h
  have h02 : Alike (⟨0, by omega⟩ : Fin (n + 1)) ⟨2, by omega⟩ :=
    h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (show (0 : Nat) ≤ 1 + 1 ∧ (1 : Nat) ≤ 0 + 1 from ⟨by omega, by omega⟩)
      (show (1 : Nat) ≤ 2 + 1 ∧ (2 : Nat) ≤ 1 + 1 from ⟨by omega, by omega⟩)
  exact absurd (show (2 : Nat) ≤ 0 + 1 from h02.2) (by omega)

/-- Proves: for `2 ≤ n` no map `q` on the counts has `Alike` as its kernel, so no `q` satisfies
`Alike i j ↔ q i = q j` for all counts `i` and `j`. The kernel of a map is transitive, and
`Alike` is not. Trust: kernel-only. -/
theorem alike_ne_kernel (hn : 2 ≤ n) {Y : Type u} (q : Fin (n + 1) → Y) :
    ¬ ∀ i j : Fin (n + 1), Alike i j ↔ q i = q j := by
  intro h
  exact alike_not_transitive hn fun i j k hij hjk =>
    (h i k).mpr (((h i j).mp hij).trans ((h j k).mp hjk))

/-- Proves: a map on the counts with one value at `i.castSucc` and at `i.succ` for every
`i : Fin n` has one value at every two counts. Trust: kernel-only. -/
theorem const_of_adjacent_eq {Y : Type u} (q : Fin (n + 1) → Y)
    (h : ∀ i : Fin n, q i.castSucc = q i.succ) (i j : Fin (n + 1)) : q i = q j := by
  have base : ∀ (k : Nat) (hk : k < n + 1), q ⟨k, hk⟩ = q ⟨0, Nat.succ_pos n⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      calc q ⟨k + 1, hk⟩ = q (Fin.succ ⟨k, hk'⟩) := rfl
        _ = q (Fin.castSucc ⟨k, hk'⟩) := (h ⟨k, hk'⟩).symm
        _ = q ⟨k, by omega⟩ := rfl
        _ = q ⟨0, Nat.succ_pos n⟩ := ih (by omega)
  exact (base i.val i.isLt).trans (base j.val j.isLt).symm

/-- Proves: a map `P` from the counts to `Bool` with `P 0 ≠ P (Fin.last n)` has an index
`i : Fin n` with `P i.castSucc ≠ P i.succ`, a pair of adjacent counts at which the test changes
value. Trust: kernel-only. -/
theorem exists_adjacent_ne_of_ne (P : Fin (n + 1) → Bool) (h : P 0 ≠ P (Fin.last n)) :
    ∃ i : Fin n, P i.castSucc ≠ P i.succ :=
  Classical.byContradiction fun hne =>
    h (const_of_adjacent_eq P
      (fun i => Classical.byContradiction fun hi => hne ⟨i, hi⟩) 0 (Fin.last n))

/-- Non-vacuity: for every `n ≥ 1` the test that reads whether a count is at least one takes
different values at `0` and at `n`, so `exists_adjacent_ne_of_ne` applies to it.
Trust: kernel-only. -/
theorem exists_test_ne (hn : 1 ≤ n) : ∃ P : Fin (n + 1) → Bool, P 0 ≠ P (Fin.last n) := by
  refine ⟨fun i => decide (1 ≤ (i : Nat)), fun heq => ?_⟩
  have h1 : decide (1 ≤ ((0 : Fin (n + 1)) : Nat)) = true := heq.trans (decide_eq_true hn)
  have h0 : ((0 : Fin (n + 1)) : Nat) = 0 := rfl
  rw [h0] at h1
  exact absurd h1 (by decide)

end ObservationBoundary.Meta.BoundaryObserver.ToleranceRelation
