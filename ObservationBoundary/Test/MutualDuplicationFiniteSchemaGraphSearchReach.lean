import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_GraphSearch

namespace MutualDuplicationFiniteSchemaGraphSearchReach

open ObservationBoundary

#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.toSearchCertificate
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.toBuilder
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.StepCtx
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.local_step_succ_derived
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.cycle_realized_at
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.no_global_orients_ctx_additive
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.no_global_orients_ctx_affine_of_unbounded_at
#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.no_global_orients_ctx_affine_of_unbounded

#check ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.TwoRuleData.toGraphSearchCertificate
#check ObservationBoundary.MutualDuplicationFiniteSchema.Constructors.ThreeRuleData.toGraphSearchCertificate

#check ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate
#check ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate

example :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base
        ObservationBoundary.MutualDuplicationCase.AltTerm.base) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.cycle_realized_at
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate
      0
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base

example :
    ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toSearchCertificate.toBuilder =
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toBuilder := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.toSearchCertificate_toBuilder_eq
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AdditiveMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate M.eval (· < ·) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.no_global_orients_ctx_additive
      M

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AffineMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema)
    (hunbounded : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.HasUnboundedRange
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.KCycleAffineAtZero
        (C := ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate) M)) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate M.eval (· < ·) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.no_global_orients_ctx_affine_of_unbounded
      M hunbounded

end MutualDuplicationFiniteSchemaGraphSearchReach
