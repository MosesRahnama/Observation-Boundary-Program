import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

/-!
# The surprise test

Days are natural numbers, and a finite set `S` of days holds the possible test days. On the eve of
day `d` the record says only whether the test came before `d`, so as a map of the test day `t` it
is `t ↦ decide (t < d)`. Two test days on or after `d` give the same record on the eve of `d`. A day
of `S` is a surprise day if `S` holds a later day. This module states the worked case at the end of
the subsection `sec:diagonal` of the observation-principle manuscript. The surprise days of a
nonempty `S` are `S` without its largest day, so they number one fewer than the days of `S`. The
announcement of a surprise test asks for a set equal to its own surprise days, and the empty set is
the only such set. `k` applications of the surprise-day map empty every set of at most `k` days.

Relation: none; the objects are finite sets of natural numbers.
Property: not applicable. Strategy: not applicable.
Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
Non-vacuity: the hypothesis `S.Nonempty` holds for every set with a day, for example `{0}`.
-/

namespace ObservationBoundary.Meta.BoundaryObserver.SurpriseTest

/-- The record on the eve of day `d`, as a map of the test day `t`: `true` if the test came before
`d`, and `false` otherwise. -/
def eveRecord (d t : ℕ) : Bool :=
  decide (t < d)

/-- Proves: two test days `t` and `t'` on or after day `d` give the same record on the eve of
`d`. Trust: kernel-only. -/
theorem eveRecord_eq_of_le {d t t' : ℕ} (ht : d ≤ t) (ht' : d ≤ t') :
    eveRecord d t = eveRecord d t' :=
  (decide_eq_false (Nat.not_lt.mpr ht)).trans (decide_eq_false (Nat.not_lt.mpr ht')).symm

/-- The surprise days of a set `S` of possible test days: the days `d` of `S` such that `S` holds a
day after `d`. -/
def surpriseDays (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun d => ∃ t ∈ S, d < t)

/-- Proves: the surprise days of a nonempty set `S` of days are `S` without its largest day.
Trust: kernel-only. -/
theorem surpriseDays_eq_erase_max' (S : Finset ℕ) (h : S.Nonempty) :
    surpriseDays S = S.erase (S.max' h) := by
  ext d
  simp only [surpriseDays, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hd, t, ht, hdt⟩
    exact ⟨ne_of_lt (lt_of_lt_of_le hdt (S.le_max' t ht)), hd⟩
  · rintro ⟨hne, hd⟩
    exact ⟨hd, S.max' h, S.max'_mem h, lt_of_le_of_ne (S.le_max' d hd) hne⟩

/-- Proves: the surprise days of a nonempty set `S` of days number one fewer than the days of `S`.
Trust: kernel-only. -/
theorem card_surpriseDays (S : Finset ℕ) (h : S.Nonempty) :
    (surpriseDays S).card + 1 = S.card := by
  rw [surpriseDays_eq_erase_max' S h]
  exact Finset.card_erase_add_one (S.max'_mem h)

/-- Proves: a set of days equals its own set of surprise days if and only if it is empty.
Trust: kernel-only. -/
theorem surpriseDays_eq_self_iff (S : Finset ℕ) : surpriseDays S = S ↔ S = ∅ := by
  constructor
  · intro hS
    rcases S.eq_empty_or_nonempty with h | h
    · exact h
    · have hc := card_surpriseDays S h
      rw [hS] at hc
      omega
  · rintro rfl
    exact Finset.filter_empty _

/-- Proves: `k` applications of the surprise-day map send every set of at most `k` days to the
empty set. Trust: kernel-only. -/
theorem iterate_surpriseDays_of_card_le :
    ∀ (k : ℕ) (S : Finset ℕ), S.card ≤ k → surpriseDays^[k] S = ∅
  | 0, S, h => Finset.card_eq_zero.mp (Nat.le_zero.mp h)
  | k + 1, S, h => by
    rw [Function.iterate_succ_apply]
    apply iterate_surpriseDays_of_card_le k
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, (surpriseDays_eq_self_iff ∅).mpr rfl, Finset.card_empty]
      exact Nat.zero_le k
    · have hc := card_surpriseDays S hS
      omega

/-- Proves: `S.card` applications of the surprise-day map send the set `S` of days to the empty
set. Trust: kernel-only. -/
theorem iterate_card_surpriseDays (S : Finset ℕ) : surpriseDays^[S.card] S = ∅ :=
  iterate_surpriseDays_of_card_le S.card S (Nat.le_refl _)

end ObservationBoundary.Meta.BoundaryObserver.SurpriseTest
