import ObservationBoundary.Meta.MutualDuplication_FiniteSchema_FinalCatalog

namespace MutualDuplicationFiniteSchemaFinalCatalogReach

open ObservationBoundary

#check ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleMutualDuplicationFinalCatalog
#check ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_search_certificate
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_builder
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_cycle_realization
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_additive_barrier
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_affine_barrier_at
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_affine_barrier_zero
#check ObservationBoundary.MutualDuplicationFiniteSchema.graph_search_requires_certified_successor_edges
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_two_rule_nonvacuous
#check ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_three_rule_nonvacuous

example :
    Nonempty (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilderMapping.SearchCertificate 1) :=
  ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_search_certificate
    (ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate)

example :
    Nonempty (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleBuilder.Builder 2) :=
  ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_builder
    (ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate)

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
    ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_cycle_realization
      (ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate)
      i b s n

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
    ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_two_rule_nonvacuous
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base
      ObservationBoundary.MutualDuplicationCase.AltTerm.base

example :
    Relation.TransGen
      (ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.StepCtx
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleSource
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base)
      (ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.cycleTarget
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema
        0
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_three_rule_nonvacuous
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.ThreeRuleWitness.Term.base

example
    (M : ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSchema.AdditiveMeasure
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate.toBuilder.toKCycleSystem.toKCycleSchema) :
    ¬ ObservationBoundary.MutualDuplicationFiniteSchema.FiniteCycleGraphSearch.GraphSearchCertificate.GlobalOrientsCtx
      ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate M.eval (· < ·) := by
  exact
    ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_additive_barrier
      (ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.twoRuleWitnessGraphSearchCertificate)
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
    ObservationBoundary.MutualDuplicationFiniteSchema.final_catalog_projects_affine_barrier_zero
      (ObservationBoundary.MutualDuplicationFiniteSchema.finite_cycle_mutual_duplication_final_catalog
        ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.threeRuleWitnessGraphSearchCertificate)
      M hunbounded

end MutualDuplicationFiniteSchemaFinalCatalogReach
