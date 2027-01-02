/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelInclusions
import ObservationBoundary.Meta.MatrixTermination.LevelFamilies

set_option autoImplicit false

/-!
# Exact budgets on a fixed alphabet

An enumerable predicate can control the least dimension of a family even after fixing
the minimum number of removal steps. A single family works at every step budget.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open scoped NNRat

/-- A common alphabet, a constant list length, and the entire set of feasible budgets.
The list length bounds the number of distinct rules. -/
def ExactFamily (R : Type) [CommSemiring R] [LinearOrder R] (d s : ℕ) (S : ℕ → Prop)
    (X : ℕ → List (List ℕ × List ℕ)) : Prop :=
  Primrec X ∧ ∃ (L : List ℕ) (K : ℕ), ∀ n,
    (X n).length = K ∧ (∀ ρ ∈ X n, ∀ a ∈ ρ.1 ++ ρ.2, a ∈ L) ∧
    Steps ℕ (d + 1) s (X n) [] ∧
    (∀ (T : Type) [CommSemiring T] [LinearOrder T] [IsStrictOrderedRing T]
      [CanonicallyOrderedAdd T] [Archimedean T], ∀ e t, e < d ∨ t < s → ¬ Steps T e t (X n) []) ∧
    ∀ e t, Steps R e t (X n) [] ↔ s ≤ t ∧ (d < e ∨ (d = e ∧ S n))

/-- A common list of monomials and suffixes leaves the tower alphabet independent of the input. -/
theorem exact_family_of_words {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] {S : ℕ → Prop} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (P : ℕ → List (List ℕ) × List (List ℕ)) (hP : Primrec P)
    (hw : ∀ n w, w ∈ words (P n) ↔ w ∈ words (P 0))
    (hS : ∀ n, S n ↔ Solvable R (P n)) :
    ∃ X, ExactFamily R d s S X := by
  let L := alph (d - 2) (P 0)
  let N := L.toFinset.sup id + 1
  let Y := tower N s
  let X := fun n => sys (d - 2) (P n) ++ Y
  refine ⟨X, Primrec.list_append.comp ((sys_primrec (d - 2)).comp hP) (Primrec.const Y),
    L ++ Y.flatMap (fun ρ => ρ.1 ++ ρ.2), (sys (d - 2) (P 0)).length + Y.length, ?_⟩
  intro n
  have hN : ∀ ρ ∈ sys (d - 2) (P n), ∀ a ∈ ρ.1 ++ ρ.2, a < N := by
    intro ρ hρ a ha
    have haL : a ∈ L := sys_letters (hw n) ρ hρ a ha
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr haL))
  obtain ⟨hn, h⟩ := exact_level hd hs (P n) hN
  refine ⟨?_, ?_, hn, fun T _ _ _ _ _ => (h T).1, ?_⟩
  · unfold X
    rw [List.length_append, sys_length_eq (hw n)]
  · intro ρ hρ a ha
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact List.mem_append_left _ (sys_letters (hw n) ρ hρ a ha)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ρ, hρ, ha⟩)
  · intro e t
    constructor
    · intro hx
      have lo : ¬ (e < d ∨ t < s) := fun hlt => (h R).1 e t hlt hx
      have st : s ≤ t := by omega
      refine ⟨st, ?_⟩
      rcases lt_or_eq_of_le (show d ≤ e by omega) with he | he
      · exact Or.inl he
      · subst e
        exact Or.inr ⟨rfl, (hS n).mpr (((h R).2 t st).mp hx)⟩
    · rintro ⟨st, he | ⟨rfl, hSn⟩⟩
      · exact (Steps.cast (R := R) hn).mono (Nat.succ_pos d) he st
      · exact ((h R).2 t st).mpr ((hS n).mp hSn)

theorem nat_exact_family {S : ℕ → Prop} (hS : REPred S) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ X, ExactFamily ℕ d s S X := by
  obtain ⟨p, hp⟩ := natural_family hS
  exact exact_family_of_words hd hs _ (add_primrec p) (fun n w => by rw [words_add, words_add]) hp

theorem rat_exact_family (hJ : IntegersDiophantine) {S : ℕ → Prop} (hS : REPred S)
    {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ∃ X, ExactFamily ℚ≥0 d s S X := by
  obtain ⟨P, hp, hw, h⟩ := rational_family hJ hS
  exact exact_family_of_words hd hs P hp hw h

/-- Even on just the displayed family, any partial algorithm that answers every promised
input correctly would decide the original predicate. -/
theorem ExactFamily.no_decider {R : Type} [CommSemiring R] [LinearOrder R]
    {S : ℕ → Prop} {d s : ℕ} {X : ℕ → List (List ℕ × List ℕ)} (h : ExactFamily R d s S X)
    (hu : ¬ ComputablePred S) {t : ℕ} (ht : s ≤ t) :
    ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ n, ∃ b ∈ f (X n), (b = true ↔ Steps R d t (X n) []) := by
  rintro ⟨f, hf, hfam⟩
  obtain ⟨hx, _, _, hX⟩ := h
  apply hu
  refine decide_of_promise hx.to_comp hf fun n => ?_
  obtain ⟨b, hb, he⟩ := hfam n
  refine ⟨b, hb, he.trans ?_⟩
  rw [(hX n).2.2.2.2 d t]
  simp [ht]

theorem nat_exact_undecidable {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ X, ExactFamily ℕ d s Problem28.Halts X ∧ ∀ t, s ≤ t →
      ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
        ∀ n, ∃ b ∈ f (X n), (b = true ↔ Steps ℕ d t (X n) []) := by
  obtain ⟨X, h⟩ := nat_exact_family Problem28.halts_enumerable hd hs
  exact ⟨X, h, fun _ ht => h.no_decider Problem28.halts_undecidable ht⟩

theorem rat_exact_undecidable (hJ : IntegersDiophantine) {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ X, ExactFamily ℚ≥0 d s Problem28.Halts X ∧ ∀ t, s ≤ t →
      ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
        ∀ n, ∃ b ∈ f (X n), (b = true ↔ Steps ℚ≥0 d t (X n) []) := by
  obtain ⟨X, h⟩ := rat_exact_family hJ Problem28.halts_enumerable hd hs
  exact ⟨X, h, fun _ ht => h.no_decider Problem28.halts_undecidable ht⟩

end ObservationBoundary.Meta.MatrixTermination.Levels
