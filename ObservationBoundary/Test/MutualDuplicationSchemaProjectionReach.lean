import ObservationBoundary.Meta.MutualDuplication_SchemaProjection

namespace MutualDuplicationSchemaProjectionReach

open ObservationBoundary

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.no_global_orients_ctx_transparent_compositional
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.no_global_orients_ctx_of_scalar_projection_affine_of_unbounded
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.System.no_global_orients_ctx_transparent_compositional
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.System.no_global_orients_ctx_of_scalar_projection_affine_of_unbounded
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.Schema.CompositionalMeasure.toPrimaryMeasure
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.Schema.projectionSchema
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationFiniteSchema.KCycleSystem.projectionSchemaAtZero
  trivial

end MutualDuplicationSchemaProjectionReach
