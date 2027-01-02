/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelInclusions

set_option autoImplicit false

/-!
# Relative proofs with arbitrary targets

A step from X to Y checks weak compatibility on their union and strictness on X outside Y.
Intersection with the preceding systems recovers the decreasing chain on systems.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

section Arbitrary
variable (R : Type*) [CommSemiring R] [LinearOrder R]

/-- The form of the weighted automata relation on arbitrary pairs. -/
def LooseStep (d : ℕ) (X Y : List (List ℕ × List ℕ)) : Prop := Step R d (X ++ Y) Y

def LooseSteps (d : ℕ) : ℕ → List (List ℕ × List ℕ) → List (List ℕ × List ℕ) → Prop
  | 0, X, Y => X ⊆ Y ∧ Y ⊆ X
  | s + 1, X, Y => ∃ Z, LooseStep R d X Z ∧ LooseSteps d s Z Y

variable {R} {d s : ℕ} {X Y U V : List (List ℕ × List ℕ)}

theorem Step.loose (h : Step R d X Y) : LooseStep R d X Y := by
  obtain ⟨hsub, A, i, f, hi, hf, hw, hs⟩ := h
  have sub : X ++ Y ⊆ X := fun _ ht => (List.mem_append.mp ht).elim id (fun hy => hsub hy)
  exact ⟨List.subset_append_right _ _, A, i, f, hi, hf,
    fun r hr => hw r (sub hr), fun r hr => hs r (sub hr)⟩

theorem Steps.loose (h : Steps R d s X Y) : LooseSteps R d s X Y := by
  induction s generalizing X with
  | zero => exact h
  | succ s ih =>
    obtain ⟨Z, h₁, h₂⟩ := h
    exact ⟨Z, h₁.loose, ih h₂⟩

/-- Intersections give a decreasing chain to some subset of the final target. -/
theorem LooseSteps.restrict (h : LooseSteps R d s X Y) (hu : U ⊆ X) :
    ∃ V, V ⊆ Y ∧ Steps R d s U V := by
  induction s generalizing X U with
  | zero =>
    change X ⊆ Y ∧ Y ⊆ X at h
    exact ⟨U, List.Subset.trans hu h.1, List.Subset.refl _, List.Subset.refl _⟩
  | succ s ih =>
    obtain ⟨Z, ⟨_, A, i, f, hi, hf, hw, ht⟩, hz⟩ := h
    let W := U.filter (fun r => decide (r ∈ Z))
    have mw : ∀ r, r ∈ W ↔ r ∈ U ∧ r ∈ Z := by simp [W]
    have hstep : Step R d U W := by
      refine ⟨fun r hr => ((mw r).mp hr).1, A, i, f, hi, hf,
        fun r hr => hw r (List.mem_append_left _ (hu hr)), ?_⟩
      exact fun r hr hn => ht r (List.mem_append_left _ (hu hr))
        (fun hm => hn ((mw r).mpr ⟨hr, hm⟩))
    obtain ⟨V, hv, hV⟩ := ih hz (U := W) (fun r hr => ((mw r).mp hr).2)
    exact ⟨V, hv, W, hstep, hV⟩

theorem loose_empty_iff : LooseSteps R d s X [] ↔ Steps R d s X [] := by
  refine ⟨fun h => ?_, Steps.loose⟩
  obtain ⟨V, hv, hV⟩ := h.restrict (List.Subset.refl X)
  rwa [List.subset_nil.mp hv] at hV

variable [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

theorem LooseStep.add (hd : 1 ≤ d) (h : X ⊆ Y) : LooseStep R d X Y :=
  Step.of_same hd (fun _ hr => (List.mem_append.mp hr).elim (fun hx => h hx) id)
    (List.subset_append_right _ _)

theorem LooseSteps.pad (hd : 1 ≤ d) {t : ℕ} (hst : s ≤ t) (h : LooseSteps R d s X Y) :
    LooseSteps R d t X Y := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ⟨X, (Step.refl hd X).loose, ih⟩

/-- After two steps, only the rules in the intersection have to be kept in a one state proof. -/
theorem loose_one_state [Archimedean R] (hs : 2 ≤ s) :
    LooseSteps R 1 s X Y ↔ Step R 1 X (X.filter fun r => decide (r ∈ Y)) := by
  constructor
  · intro h
    obtain ⟨V, hv, hV⟩ := h.restrict (List.Subset.refl X)
    refine ((one_state_iff (by omega : 1 ≤ s)).mp hV).weaken ?_ ?_
    · exact fun r hr => List.mem_filter.mpr ⟨hV.sub hr, decide_eq_true (hv hr)⟩
    · exact fun r hr => (List.mem_filter.mp hr).1
  · intro h
    have hsub : (X.filter fun r => decide (r ∈ Y)) ⊆ Y :=
      fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
    exact LooseSteps.pad le_rfl hs ⟨_, h.loose, Y, LooseStep.add le_rfl hsub,
      List.Subset.refl _, List.Subset.refl _⟩

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem loose_opposite :
    LooseSteps ℕ 1 2 [([0], [])] [([], [0])] ∧
    ∀ e, ¬ LooseSteps R e 1 [([0], [])] [([], [0])] := by
  constructor
  · have hx : Step ℕ 1 [([0], [])] [] := by
      refine step_nil_iff.mpr ⟨fun _ => Matrix.of fun _ _ => 2, 0, 0, fun _ => by decide,
        fun _ => by decide, fun r hr p q => ?_, fun r hr => ?_⟩
      · rw [List.mem_singleton.mp hr]
        fin_cases p
        fin_cases q
        decide
      · rw [List.mem_singleton.mp hr]
        decide
    exact ⟨[], hx.loose, _, LooseStep.add le_rfl (List.nil_subset _), List.Subset.refl _, List.Subset.refl _⟩
  · rintro e ⟨Z, ⟨_, A, i, f, _, _, hw, ht⟩, hz⟩
    change Z ⊆ [([], [0])] ∧ [([], [0])] ⊆ Z at hz
    have h₁ := ht ([0], []) (List.mem_append_left _ List.mem_cons_self)
      (fun hm => (by decide : ([0], []) ∉ [(([], [0]) : List ℕ × List ℕ)]) (hz.1 hm))
    have h₂ := hw ([], [0]) (List.mem_append_right _ (hz.2 List.mem_cons_self)) i f
    exact (not_lt_of_ge h₂) h₁

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The first loss of an original rule is strict under all the original weak constraints. -/
theorem Steps.first_drop (h : Steps R d s X Y) (hn : ¬ X ⊆ Y) :
    ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), (∀ a, 1 ≤ A a i i) ∧
      (∀ a, 1 ≤ A a f f) ∧ (∀ r ∈ X, EntryLe (matW A r.2) (matW A r.1)) ∧
      ∃ r ∈ X, r ∉ Y ∧ matW A r.2 i f < matW A r.1 i f := by
  induction s generalizing X with
  | zero => exact (hn h.1).elim
  | succ s ih =>
    obtain ⟨Z, ⟨hz, A, i, f, hi, hf, hw, ht⟩, hZ⟩ := h
    by_cases he : X ⊆ Z
    · obtain ⟨B, j, g, hj, hg, hu, r, hr, hrY, hr'⟩ := ih hZ (fun hsub => hn (List.Subset.trans he hsub))
      exact ⟨B, j, g, hj, hg, fun x hx => hu x (he hx), r, hz hr, hrY, hr'⟩
    · obtain ⟨r, hr, hrZ⟩ : ∃ r ∈ X, r ∉ Z := by
        by_contra! hsub
        exact he (fun r => hsub r)
      exact ⟨A, i, f, hi, hf, hw, r, hr, fun hy => hrZ (hZ.sub hy), ht r hr hrZ⟩

end Arbitrary

theorem loose_tower_gap :
    LooseSteps ℕ 2 3 (tower 0 2) [upR 0 1, dnR 0 0] ∧
    ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
      [CanonicallyOrderedAdd R] [Archimedean R] (d s : ℕ),
      ¬ Steps R d s (tower 0 2) [upR 0 1, dnR 0 0] := by
  constructor
  · have h : Steps ℕ 2 2 (tower 0 2) [] := tower_chain (i := 0) (f := 1) (by decide) 2
    obtain ⟨Z, hZ, V, hV, h0⟩ := h
    change V ⊆ [] ∧ [] ⊆ V at h0
    rw [List.subset_nil.mp h0.1] at hV
    exact ⟨Z, hZ.loose, [], hV.loose, _, LooseStep.add (by decide) (List.nil_subset _),
      List.Subset.refl _, List.Subset.refl _⟩
  · intro R _ _ _ _ _ d s h
    have hkeep : ∀ r ∈ tower 0 2, r ≠ upR 0 0 → r ∈ [upR 0 1, dnR 0 0] := by
      have ht : tower 0 2 = [upR 0 0, upR 0 1, dnR 0 0] := by decide
      rw [ht]
      intro r hr hn
      exact (List.mem_cons.mp hr).resolve_left hn
    obtain ⟨A, i, f, hi, hf, hw, r, hr, hn, ht⟩ :=
      h.first_drop (show ¬ tower 0 2 ⊆ [upR 0 1, dnR 0 0] from
        fun hsub => (by decide : upR 0 0 ∉ [upR 0 1, dnR 0 0]) (hsub (upR_mem (by decide))))
    have he : r = upR 0 0 := Classical.byContradiction fun hne => hn (hkeep r hr hne)
    subst r
    exact upR_not_strict (N := 0) (j := 0) hi hf
      (hw _ (dnR_mem (by decide))) (hw _ hr) (hw _ (upR_mem (by decide))) ht

open Matrix
open scoped NNReal

section Persistence
variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- Weak compatibility with the four retained rules forces equality at the endpoints. -/
theorem root_guards {d k : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d}
    (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    (hw : ∀ r ∈ rootY k, EntryLe (matW A r.2) (matW A r.1)) :
    ∀ r ∈ rootY k, matW A r.1 i f ≤ matW A r.2 i f := by
  have r1 := hw ([], [0]) (by simp [rootY])
  have r2 := hw ([1], []) (by simp [rootY])
  have r3 := hw (List.replicate k 0 ++ [1], 1 :: 1 :: List.replicate k 0) (by simp [rootY])
  have r4 := hw (1 :: 1 :: List.replicate k 0, List.replicate k 0 ++ [1]) (by simp [rootY])
  intro r hr
  simp only [rootY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [matW_nil, matW_single]
    rcases eq_or_ne i f with he | he
    · subst f
      rw [Matrix.one_apply_eq]
      exact hi 0
    · rw [Matrix.one_apply_ne he]
      exact zero_le _
  · simp only [matW_single, matW_nil]
    simp only [matW_append, matW_replicate, matW_cons, matW_nil, mul_one] at r1 r2 r3 r4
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
    have bf : A 0 f f = 1 := by
      have h1 := r1 f f
      rw [Matrix.one_apply_eq] at h1
      exact le_antisymm h1 (hf 0)
    have hif := e i f
    rw [bi, bf, one_pow, one_mul, mul_one] at hif
    have hm : M i f ≤ 0 := by
      have hle : M i f + M i f ≤ M i f + 0 := by
        rw [add_zero]
        exact (le_add_of_nonneg_right (zero_le ((M * M) i f))).trans hif.ge
      exact le_of_add_le_add_left hle
    rw [hM, Matrix.add_apply, le_antisymm hm (zero_le _), add_zero]
  · exact r4 i f
  · exact r3 i f

/-- A proof with arbitrary intermediate targets still needs the indicated root. -/
theorem loose_root_of_steps {d s k : ℕ} (h : LooseSteps R d s (rootX k) (rootY k)) :
    ∃ β : R, 2 * β ^ k = 1 := by
  obtain ⟨V, hv, hV⟩ := h.restrict (List.Subset.refl (rootX k))
  have hn : ¬ rootX k ⊆ V := fun hsub => root_rule_notMem k (hv (hsub List.mem_cons_self))
  obtain ⟨A, i, f, hi, hf, hw, r, hr, _, hlt⟩ := hV.first_drop hn
  have he : r = ([1, 2], [1, 0, 2]) := by
    rcases List.mem_cons.mp hr with hh | hh
    · exact hh
    · exact False.elim ((not_lt_of_ge (root_guards (k := k) hi hf
        (fun a ha => hw a (List.mem_cons_of_mem _ ha)) r hh)) hlt)
  subst r
  have hstep : Step R d (rootX k) (rootY k) := by
    refine ⟨fun _ ha => List.mem_cons_of_mem _ ha, A, i, f, hi, hf, hw, ?_⟩
    intro a ha hn
    rw [(List.mem_cons.mp ha).resolve_right hn]
    exact hlt
  exact root_of_steps (hstep.steps le_rfl)

end Persistence

section Inclusions

/-- The four domains with arbitrary intermediate systems. -/
def Domain.Loose : Domain → ℕ → ℕ → List (List ℕ × List ℕ) → List (List ℕ × List ℕ) → Prop
  | .nat, d, s, X, Y => LooseSteps ℕ d s X Y
  | .rat, d, s, X, Y => LooseSteps ℚ≥0 d s X Y
  | .alg, d, s, X, Y => LooseSteps algNN d s X Y
  | .real, d, s, X, Y => LooseSteps ℝ≥0 d s X Y

variable {W W' : Domain} {d d' s s' : ℕ} {X Y : List (List ℕ × List ℕ)}

theorem Domain.Proves.loose (h : W.Proves d s X Y) : W.Loose d s X Y := by
  cases W <;> exact Steps.loose h

theorem Domain.Loose.system (h : W.Loose d s X []) : W.Proves d s X [] := by
  cases W <;> exact loose_empty_iff.mp h

theorem Domain.Loose.root (h : W.Loose d s (rootX d') (rootY d')) (hd : 2 ≤ d) (hs : 1 ≤ s) :
    W.Proves d s (rootX d') (rootY d') := by
  cases W <;> obtain ⟨β, hβ⟩ := loose_root_of_steps h <;>
    exact ((root_step hβ).steps hs).mono (by decide) hd le_rfl

theorem steps_single_iff {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] : Steps R d 1 X Y ↔ Step R d X Y := by
  constructor
  · rintro ⟨Z, h, hz⟩
    change Z ⊆ Y ∧ Y ⊆ Z at hz
    exact h.weaken hz.1 (List.Subset.trans hz.2 h.1)
  · exact fun h => h.steps le_rfl

theorem Domain.loose_succ :
    W.Loose d (s + 1) X Y ↔ ∃ Z, W.Proves d 1 (X ++ Z) Z ∧ W.Loose d s Z Y := by
  cases W <;> simp only [Domain.Loose, Domain.Proves, LooseSteps, LooseStep, steps_single_iff]

theorem Domain.Loose.extend (h : W.Loose d s X Y)
    (H : ∀ A B, W.Proves d 1 A B → W'.Proves d' 1 A B) : W'.Loose d' s X Y := by
  induction s generalizing X with
  | zero => cases W <;> cases W' <;> exact h
  | succ s ih =>
    obtain ⟨Z, hz, hZ⟩ := Domain.loose_succ.mp h
    exact Domain.loose_succ.mpr ⟨Z, H _ _ hz, ih hZ⟩

/-- The same inclusion criterion holds for arbitrary targets at every positive step count. -/
theorem loose_inclusions (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y, W.Loose d s X Y → W'.Loose d' s' X Y) ↔
      d ≤ d' ∧ s ≤ s' ∧ (W.set ⊆ W'.set ∨ W = .real ∧ W' = .alg) := by
  constructor
  · intro h
    have h1 : d ≤ d' ∧ s ≤ s' := by
      by_contra hn
      obtain ⟨X, h1, h2⟩ := steps_not_subset hd hs hn
      have h3 : Domain.nat.Proves d s X [] := h1
      have h4 : W'.Proves d' s' X [] := (h X [] (h3.larger (W' := W) (Nat.zero_le _)).loose).system
      have h5 : Domain.real.Proves d' s' X [] := h4.larger (by cases W' <;> decide)
      exact h2 ℝ≥0 h5
    refine ⟨h1.1, h1.2, ?_⟩
    rw [Domain.set_subset_iff]
    by_contra hn
    obtain ⟨hr, hW⟩ := not_or.mp hn
    cases W' with
    | nat =>
      have h2 := half_pair (W := W) (by simp only [Domain.rank] at hr ⊢; omega) hd hs
      exact h2.2 d' s' ((h _ _ h2.1.loose).root (by omega) (by omega))
    | rat =>
      have h2 := root_two_pair (W := W) (by simp only [Domain.rank] at hr ⊢; omega) hd hs
      exact h2.2 d' s' ((h _ _ h2.1.loose).root (by omega) (by omega))
    | alg =>
      cases W with
      | real => exact hW ⟨rfl, rfl⟩
      | nat => exact hr (by decide)
      | rat => exact hr (by decide)
      | alg => exact hr (by decide)
    | real => exact hr (by cases W <;> decide)
  · rintro ⟨h1,h2,h3⟩ X Y h
    have step : ∀ A B, W.Proves d 1 A B → W'.Proves d' 1 A B :=
      (domain_inclusions hd le_rfl).mpr ⟨h1, le_rfl, h3⟩
    have h4 := h.extend step
    cases W' <;> exact LooseSteps.pad (by omega) h2 h4

end Inclusions

end ObservationBoundary.Meta.MatrixTermination.Levels
