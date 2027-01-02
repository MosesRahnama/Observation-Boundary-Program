import ObservationBoundary.PrimitiveSchemaAPI

namespace PrimitiveSchemaAPIReach

open ObservationBoundary

example : True := by
  have := @ObservationBoundary.StepDuplicating.StepDuplicatingSchema.ProjectionRank.ext_rank
  trivial

example : True := by
  have := @ObservationBoundary.TextbookDupInstance.textbookSchema
  trivial

example : True := by
  have := @ObservationBoundary.DependencyPairsFragment.DPProjection.wfRev
  trivial

example : True := by
  have := @ObservationBoundary.StepDuplicating.StepDuplicatingSchema.BaseDuplicatingSystem.per_step_exchange
  trivial

example : True := by
  have := @ObservationBoundary.SchemaSeedCarrier.PayloadObservable.factorization_criterion
  trivial

example : True := by
  have := @ObservationBoundary.StepDuplicating.StepDuplicatingSchema.SchemaWitnessTower.OB_iff_no_directWhole
  trivial

example : True := by
  have := @ObservationBoundary.StepDuplicating.StepDuplicatingSchema.nat_direct_escape_trichotomy
  trivial

end PrimitiveSchemaAPIReach
