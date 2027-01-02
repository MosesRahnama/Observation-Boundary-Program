import ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.UniversalEmbedding
import ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance

/-!
# Exact independent five-role comparator instance

This file reuses only the standalone comparator carrier/relation from
`DiagonalForkClassicInstance`; it does not reuse that file's legacy closure
claim. The exact schema below fixes joinability to `Quantitative.Reach Rel`.
-/

set_option autoImplicit false

namespace ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.IndependentClassicInstance

open ObservationBoundary.Meta.DistinctionBoundary.Quantitative
open ObservationBoundary.Meta.DistinctionBoundary.MinimalFork

/-- Exact schema for the independent role-separated comparator. -/
def exactClassicFork : ExactDiagonalForkSchema ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm where
  R := ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel
  E := ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.cmp
  Z := ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.eq
  D := fun _ _ => ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.diff
  refl_rule := ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel.cmpRefl
  diff_rule := ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel.cmpDiff

/-- Equal verdict is normal in the exact one-step relation. -/
theorem classic_eq_normal :
    ObservationBoundary.Meta.DistinctionBoundary.Quantitative.NormalForm
      ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel
      ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.eq := by
  intro y h
  cases h

/-- Difference verdict is normal in the exact one-step relation. -/
theorem classic_diff_normal :
    ObservationBoundary.Meta.DistinctionBoundary.Quantitative.NormalForm
      ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel
      ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.diff := by
  intro y h
  cases h

/-- Exact terminal diagonal certificate at `base0`. -/
theorem classic_terminalDiagonal : TerminalDiagonal exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 where
  equal_normal := classic_eq_normal
  different_normal := classic_diff_normal
  verdicts_distinct := by intro h; cases h

/-- The independent comparator has no third one-step output on its diagonal. -/
theorem classic_diagonalDetermined :
    DiagonalDetermined exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 := by
  intro t h
  cases h with
  | cmpRefl _ => exact Or.inl rfl
  | cmpDiff _ _ => exact Or.inr rfl

/-- Exact nonconfluence of the independent comparator, obtained from the schema crown. -/
theorem classic_exact_localJoin_fails :
    ¬ LocalJoinAt exactClassicFork (ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.cmp ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0) :=
  localConfluence_fails_of_terminal_distinct
    exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 classic_terminalDiagonal

/-- Canonical `Fork3` embedding into the independent comparator. -/
def classicFork3Embedding :=
  fork3Embedding exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 classic_terminalDiagonal

/-- The embedding is injective. -/
theorem classicFork3Embedding_injective :
    Function.Injective classicFork3Embedding.toFun :=
  fork3Embedding_injective exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 classic_terminalDiagonal

/-- The exact marked local cone is relation-isomorphic to `Fork3`. -/
noncomputable def classicLocalConeIso :
    RelIso Fork3Step (LocalConeStep exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 classic_terminalDiagonal) :=
  determined_terminal_diagonal_localCone_equiv_fork3
    exactClassicFork ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 classic_terminalDiagonal classic_diagonalDetermined

/-- Concrete nonvacuity witness. -/
theorem classic_exact_peak_nonempty :
    ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel (ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.cmp ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0) ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.eq ∧
    ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel (ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.cmp ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0 ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.base0) ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Tm.diff :=
  ⟨ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel.cmpRefl _, ObservationBoundary.Meta.SafeStep.DiagonalForkClassicInstance.Rel.cmpDiff _ _⟩

end ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.IndependentClassicInstance

