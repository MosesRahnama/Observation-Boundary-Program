import ObservationBoundary.Meta.MutualDuplication_FiniteSchema
import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_Instances

namespace MutualDuplicationFiniteSchemaReach

open ObservationBoundary

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.no_additive_orients_cycle
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.no_affine_orients_cycle_of_unbounded
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.toCycleWitness
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.no_global_orients_ctx_additive
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.no_global_orients_ctx_affine_of_unbounded
  trivial

#check ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.KCycleAffineAt

#check ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.no_global_orients_ctx_affine_of_unbounded_at

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.System.toKCycleSystem_two
  trivial

#check ObservationBoundary.MutualDuplicationSchema.Schema.cycleSource_two_eq_schema

#check ObservationBoundary.MutualDuplicationSchema.Schema.cycleTarget_two_eq_schema

#check ObservationBoundary.MutualDuplicationSchema.System.cycle_realized_via_finiteSchema

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.toKNodeWitness
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.cycle_realized_via_kNode
  trivial

example :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.two_rule_nonvacuous
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base

example :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.three_rule_nonvacuous
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base

end MutualDuplicationFiniteSchemaReach
