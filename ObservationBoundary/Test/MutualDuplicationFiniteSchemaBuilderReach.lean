import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_Instances

namespace MutualDuplicationFiniteSchemaBuilderReach

open ObservationBoundary

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.advance
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.toKCycleSystem
  trivial

#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.cycle_realized_at

#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.no_global_orients_ctx_additive

#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.no_global_orients_ctx_affine_of_unbounded_at

example (D : ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData)
    (i : Fin 3) (b s n : D.T) :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.StepCtx D.toFiniteCycleBuilder)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        D.toFiniteCycleBuilder.toKCycleSystem.toKCycleSchema i b s n)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        D.toFiniteCycleBuilder.toKCycleSystem.toKCycleSchema i b s n) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.cycle_realized_at
      D.toFiniteCycleBuilder i b s n

example :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData.toFiniteCycleBuilder)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData.toFiniteCycleBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData.toFiniteCycleBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder.cycle_realized_at
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData.toFiniteCycleBuilder
      0
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base

end MutualDuplicationFiniteSchemaBuilderReach
