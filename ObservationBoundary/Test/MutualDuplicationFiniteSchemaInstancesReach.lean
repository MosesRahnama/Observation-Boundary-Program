import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_Instances

namespace MutualDuplicationFiniteSchemaInstancesReach

open ObservationBoundary

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData.toMutualSystem
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData.toKCycleSystem
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData.toKCycleSystem
  trivial

example (D : ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData)
    (i : Fin 2) (b s n : D.T) :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.StepCtx D.toKCycleSystem)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource D.toKCycleSystem.toKCycleSchema i b s n)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget D.toKCycleSystem.toKCycleSchema i b s n) := by
  exact ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData.cycle_realized_at D i b s n

example (D : ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData)
    (i : Fin 3) (b s n : D.T) :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.StepCtx D.toKCycleSystem)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource D.toKCycleSystem.toKCycleSchema i b s n)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget D.toKCycleSystem.toKCycleSchema i b s n) := by
  exact ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData.cycle_realized_at D i b s n

example :
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData.toKCycleSystem =
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessData_toKCycleSystem_eq

example :
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessData.toKCycleSystem =
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessData_toKCycleSystem_eq

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AdditiveMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem.toKCycleSchema) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem M.eval (· < ·) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem_no_global_orients_ctx_additive M

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AffineMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem.toKCycleSchema)
    (i : Fin 3)
    (hunbounded : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.HasUnboundedRange
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.KCycleAffineAt i M)) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem M.eval (· < ·) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem_no_global_orients_ctx_affine_of_unbounded_at
      M i hunbounded

end MutualDuplicationFiniteSchemaInstancesReach
