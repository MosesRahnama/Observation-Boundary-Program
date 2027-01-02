import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_API

namespace MutualDuplicationFiniteSchemaAPIReach

open ObservationBoundary

#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.GraphSearchCertificate
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.FinalCatalog
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.CloseoutCatalog
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.final_catalog
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.closeout_catalog
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.cycle_realization
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.additive_barrier
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.affine_barrier
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.certified_successor_edge_boundary
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.two_rule_witness
#check ObservationBoundary.MutualDuplicationFiniteSchemaAPI.three_rule_witness

example :
    ObservationBoundary.MutualDuplicationFiniteSchemaAPI.FinalCatalog
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate :=
  ObservationBoundary.MutualDuplicationFiniteSchemaAPI.two_rule_witness

example : ObservationBoundary.MutualDuplicationFiniteSchemaAPI.CloseoutCatalog :=
  ObservationBoundary.MutualDuplicationFiniteSchemaAPI.closeout_catalog
    ObservationBoundary.MutualDuplicationFiniteSchemaAPI.two_rule_encoded_search_space

example (i : Fin 2) (b s n : ObservationBoundary.MutualDuplicationCase.AltTerm) :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        i b s n)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        i b s n) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchemaAPI.cycle_realization
      ObservationBoundary.MutualDuplicationFiniteSchemaAPI.two_rule_witness i b s n

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AdditiveMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate M.eval (· < ·) := by
  exact ObservationBoundary.MutualDuplicationFiniteSchemaAPI.additive_barrier
    ObservationBoundary.MutualDuplicationFiniteSchemaAPI.two_rule_witness M

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AffineMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema)
    (hunbounded : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.HasUnboundedRange
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.KCycleAffineAtZero
        (C := ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate) M)) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate M.eval (· < ·) := by
  exact ObservationBoundary.MutualDuplicationFiniteSchemaAPI.affine_barrier
    ObservationBoundary.MutualDuplicationFiniteSchemaAPI.three_rule_witness M hunbounded

end MutualDuplicationFiniteSchemaAPIReach
