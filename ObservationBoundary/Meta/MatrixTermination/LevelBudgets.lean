/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelRelations

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatrixTermination.Levels

variable {R : Type*} [CommSemiring R] [LinearOrder R]
variable {d s : ℕ} {X Y U Z : List (List ℕ × List ℕ)}

theorem Step.restrictSource (h : Step R d X Y) (hu : U ⊆ X) (hy : Y ⊆ U) :
    Step R d U Y := by
  obtain ⟨_, A, i, f, a, b, c, e⟩ := h
  exact ⟨hy, A, i, f, a, b, fun r hr => c r (hu hr), fun r hr => e r (hu hr)⟩

theorem Steps.replaceSource (h : Steps R d s X Y) (hu : U ⊆ X) (hx : X ⊆ U) :
    Steps R d s U Y := by
  cases s with
  | zero => exact ⟨List.Subset.trans hu h.1, List.Subset.trans h.2 hx⟩
  | succ s =>
    obtain ⟨W, huW, hW⟩ := h
    exact ⟨W, huW.restrictSource hu (List.Subset.trans huW.1 hx), hW⟩

/-- A strict reduction of the set of rules accounts for each remaining step.
The cardinal counts ignore both the order of the list and repetitions. -/
theorem Steps.short (h : Steps R d s X Y) :
    ∃ k ≤ s, k + Y.toFinset.card ≤ X.toFinset.card ∧ Steps R d k X Y := by
  induction s generalizing X with
  | zero =>
    have hsub : Y.toFinset ⊆ X.toFinset := by
      intro r hr
      exact List.mem_toFinset.mpr (h.2 (List.mem_toFinset.mp hr))
    exact ⟨0, le_rfl, by simpa using Finset.card_le_card hsub, h⟩
  | succ s ih =>
    obtain ⟨Z, h1, h2⟩ := h
    obtain ⟨k, hk, hc, hZ⟩ := ih h2
    have hsub : Z.toFinset ⊆ X.toFinset := by
      intro r hr
      exact List.mem_toFinset.mpr (h1.1 (List.mem_toFinset.mp hr))
    by_cases hx : X ⊆ Z
    · exact ⟨k, by omega, hc.trans (Finset.card_le_card hsub), hZ.replaceSource hx h1.1⟩
    have hlt : Z.toFinset.card < X.toFinset.card := by
      apply Finset.card_lt_card
      refine ⟨hsub, fun hback => hx ?_⟩
      exact fun _ hr => List.mem_toFinset.mp (hback (List.mem_toFinset.mpr hr))
    exact ⟨k + 1, by omega, by omega, Z, h1, hZ⟩

/-- A decreasing prefix suffices before the last arbitrary target. -/
theorem LooseSteps.lastStep (h : LooseSteps R d (s + 1) X Y) (hu : U ⊆ X) :
    ∃ Z, Steps R d s U Z ∧ LooseStep R d Z Y := by
  induction s generalizing U X with
  | zero =>
    obtain ⟨Z, ⟨_, A, i, f, a, b, c, e⟩, hZ⟩ := h
    have hsub : U ++ Y ⊆ X ++ Z :=
      fun _ hr => (List.mem_append.mp hr).elim
        (fun hr' => List.mem_append_left _ (hu hr'))
        (fun hr' => List.mem_append_right _ (hZ.2 hr'))
    refine ⟨U, ⟨List.Subset.refl _, List.Subset.refl _⟩,
      List.subset_append_right _ _, A, i, f, a, b, fun r hr => c r (hsub hr), ?_⟩
    exact fun r hr hY => e r (hsub hr) fun hz => hY (hZ.1 hz)
  | succ s ih =>
    obtain ⟨Z, ⟨_, A, i, f, a, b, c, e⟩, hZ⟩ := h
    let V := U.filter fun r => decide (r ∈ Z)
    have hm : ∀ r, r ∈ V ↔ r ∈ U ∧ r ∈ Z := by simp [V]
    have hstep : Step R d U V := by
      refine ⟨fun r hr => ((hm r).mp hr).1, A, i, f, a, b,
        fun r hr => c r (List.mem_append_left _ (hu hr)), ?_⟩
      exact fun r hr hv => e r (List.mem_append_left _ (hu hr))
        fun hz => hv ((hm r).mpr ⟨hr,hz⟩)
    obtain ⟨W, hW, hw⟩ := ih hZ (U := V) fun r hr => ((hm r).mp hr).2
    exact ⟨W, ⟨V, hstep, hW⟩, hw⟩

theorem Steps.withLast (h : Steps R d s X Z) (hz : LooseStep R d Z Y) :
    LooseSteps R d (s + 1) X Y := by
  induction s generalizing X with
  | zero =>
    have hsub : X ++ Y ⊆ Z ++ Y := fun _ hr => (List.mem_append.mp hr).elim
      (fun hx => List.mem_append_left _ (h.1 hx)) (List.mem_append_right _)
    exact ⟨Y, Step.restrictSource hz hsub (List.subset_append_right _ _),
      List.Subset.refl _, List.Subset.refl _⟩
  | succ s ih =>
    obtain ⟨V, hv, hV⟩ := h
    exact ⟨V, hv.loose, ih hV⟩

theorem loose_last_iff :
    LooseSteps R d (s + 1) X Y ↔ ∃ Z, Steps R d s X Z ∧ LooseStep R d Z Y :=
  ⟨fun h => h.lastStep (List.Subset.refl _), fun ⟨_, hp, hl⟩ => hp.withLast hl⟩

variable [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

theorem steps_cap_iff (hd : 1 ≤ d) :
    Steps R d s X Y ↔ Steps R d (min s (X.toFinset.card - Y.toFinset.card)) X Y := by
  refine ⟨fun h => ?_, fun h => h.mono hd le_rfl (min_le_left _ _)⟩
  obtain ⟨k, hk, hc, h'⟩ := h.short
  exact h'.mono hd le_rfl (by omega)

theorem loose_cap_iff (hd : 1 ≤ d) :
    LooseSteps R d s X Y ↔ LooseSteps R d (min s (X.toFinset.card + 1)) X Y := by
  refine ⟨fun h => ?_, fun h => h.pad hd (min_le_left _ _)⟩
  cases s with
  | zero => simpa using h
  | succ s =>
    obtain ⟨Z, hp, hl⟩ := loose_last_iff.mp h
    obtain ⟨k, hk, hc, hx⟩ := hp.short
    exact (hx.withLast hl).pad hd (by omega)

theorem bit_iff {c : R} : c * c = c ↔ c = 0 ∨ c = 1 := by
  constructor
  · intro hc
    by_cases h : c = 0
    · exact Or.inl h
    right
    have hp := pos_iff_ne_zero.mpr h
    rcases lt_trichotomy c 1 with lt | eq | gt
    · have ht := mul_lt_mul_of_pos_left lt hp
      rw [hc, mul_one] at ht
      exact absurd ht (lt_irrefl _)
    · exact eq
    · have ht := mul_lt_mul_of_pos_left gt hp
      rw [hc, mul_one] at ht
      exact absurd ht (lt_irrefl _)
  · rintro (rfl | rfl) <;> simp

theorem selected_le_iff {c u v : R} (hc : c * c = c) :
    (∃ z, c * (u + z) = c * v) ↔ (c = 1 → u ≤ v) := by
  rcases bit_iff.mp hc with rfl | rfl
  · simp
  simp only [one_mul, forall_const]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ le_self_add,
    fun h => (exists_add_of_le h).imp fun _ he => he.symm⟩

/-- An active comparison needs a positive slack. The inactive comparison takes three zeros. -/
theorem selected_lt_iff [Archimedean R] {c u v : R} (hc : c * c = c) :
    (∃ z y t, c * (u + z) = c * v ∧ z * y = c + t) ↔ (c = 1 → u < v) := by
  constructor
  · rintro ⟨z, y, t, h, he⟩ rfl
    rw [one_mul, one_mul] at h
    have hp : 0 < z := by
      apply pos_iff_ne_zero.mpr
      intro hz
      rw [hz, zero_mul] at he
      exact (not_le.mpr zero_lt_one) (he.symm ▸ (le_self_add : (1 : R) ≤ 1 + t))
    rw [← h]
    exact lt_add_of_pos_right _ hp
  intro h
  rcases bit_iff.mp hc with rfl | rfl
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨z, hz⟩ := exists_add_of_le (h rfl).le
  have hp : 0 < z := by
    apply pos_iff_ne_zero.mpr
    intro he
    rw [he, add_zero] at hz
    exact (h rfl).ne hz.symm
  obtain ⟨n, hn⟩ := Archimedean.arch 1 hp
  rw [nsmul_eq_mul, mul_comm] at hn
  obtain ⟨t, ht⟩ := exists_add_of_le hn
  exact ⟨z, n, t, by simp only [one_mul, hz], ht⟩

end ObservationBoundary.Meta.MatrixTermination.Levels
