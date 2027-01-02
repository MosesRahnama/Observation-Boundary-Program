import ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.UniversalEmbedding
import ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance

/-!
# Exact equality-reflection comparator instance

A second independent carrier realizes the same exact diagonal obstruction. The
legacy closure stored by the old instance is not used for the exact theorem.
-/

set_option autoImplicit false

namespace ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.ReflectionInstanceBridge

open ObservationBoundary.Meta.DistinctionBoundary.Quantitative
open ObservationBoundary.Meta.DistinctionBoundary.MinimalFork

/-- Exact schema for the equality-reflection carrier. -/
def exactReflectionFork : ExactDiagonalForkSchema ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm where
  R := ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel
  E := ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.idQuery
  Z := ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.reflVerdict
  D := fun _ _ => ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.impossibleDiseqVerdict
  refl_rule := ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel.idRefl
  diff_rule := ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel.reflectedDiseq

/-- Equal verdict is exact-normal. -/
theorem reflection_equal_normal :
    ObservationBoundary.Meta.DistinctionBoundary.Quantitative.NormalForm
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.reflVerdict := by
  intro y h
  cases h

/-- Difference verdict is exact-normal. -/
theorem reflection_diff_normal :
    ObservationBoundary.Meta.DistinctionBoundary.Quantitative.NormalForm
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.impossibleDiseqVerdict := by
  intro y h
  cases h

/-- Terminal diagonal certificate. -/
theorem reflection_terminalDiagonal :
    TerminalDiagonal exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 where
  equal_normal := reflection_equal_normal
  different_normal := reflection_diff_normal
  verdicts_distinct := by intro h; cases h

/-- The reflection diagonal has exactly the two declared one-step verdicts. -/
theorem reflection_diagonalDetermined :
    DiagonalDetermined exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 := by
  intro t h
  cases h with
  | idRefl _ => exact Or.inl rfl
  | reflectedDiseq _ _ => exact Or.inr rfl

/-- Exact nonconfluence follows from terminal verdict separation. -/
theorem reflection_exact_localJoin_fails :
    ¬ LocalJoinAt exactReflectionFork
      (ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.idQuery ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0) :=
  localConfluence_fails_of_terminal_distinct
    exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 reflection_terminalDiagonal

/-- Canonical `Fork3` embedding into equality reflection. -/
def reflectionFork3Embedding :=
  fork3Embedding exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 reflection_terminalDiagonal

/-- The embedding is injective. -/
theorem reflectionFork3Embedding_injective :
    Function.Injective reflectionFork3Embedding.toFun :=
  fork3Embedding_injective exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 reflection_terminalDiagonal

/-- Exact marked local cone relation isomorphism. -/
noncomputable def reflectionLocalConeIso :
    RelIso Fork3Step
      (LocalConeStep exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 reflection_terminalDiagonal) :=
  determined_terminal_diagonal_localCone_equiv_fork3
    exactReflectionFork ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 reflection_terminalDiagonal
    reflection_diagonalDetermined

/-- Concrete one-step peak witness. -/
theorem reflection_exact_peak_nonempty :
    ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel
      (ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.idQuery ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0)
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.reflVerdict ∧
    ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel
      (ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.idQuery ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0 ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.base0)
      ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.TyTerm.impossibleDiseqVerdict :=
  ⟨ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel.idRefl _, ObservationBoundary.Meta.SafeStep.EqualityReflectionInstance.EqReflectionRel.reflectedDiseq _ _⟩

end ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.ReflectionInstanceBridge

