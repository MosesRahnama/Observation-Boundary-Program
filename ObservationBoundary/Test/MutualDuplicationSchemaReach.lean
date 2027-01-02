import ObservationBoundary.Meta.MutualDuplication_SchemaBarrier

namespace MutualDuplicationSchemaReach

open ObservationBoundary
open ObservationBoundary.MutualDuplicationCase

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.Schema.no_additive_orients_cycle
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.Schema.no_affine_orients_cycle_of_unbounded
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.System.no_global_orients_ctx_additive
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationSchema.System.no_global_orients_ctx_affine_of_unbounded
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationGeneral.AlternatingDupSchema.no_additive_orients_via_mutualSchema
  trivial

example : True := by
  have := @ObservationBoundary.MutualDuplicationGeneral.AlternatingDupSchema.no_affine_orients_of_unbounded_via_mutualSchema
  trivial

example : True := by
  have :=
    @ObservationBoundary.MutualDuplicationGeneral.AlternatingDupSchema.AlternatingDupSystem.cycle_realized_via_mutualSchema
  trivial

example :
    ∃ u,
      ObservationBoundary.MutualDuplicationSchema.System.StepCtx mutualWitnessSystem
        (ObservationBoundary.MutualDuplicationSchema.Schema.cycleSource
          mutualWitnessSystem.toSchema AltTerm.base AltTerm.base AltTerm.base) u ∧
      ObservationBoundary.MutualDuplicationSchema.System.StepCtx mutualWitnessSystem u
        (ObservationBoundary.MutualDuplicationSchema.Schema.cycleTarget
          mutualWitnessSystem.toSchema AltTerm.base AltTerm.base AltTerm.base) := by
  exact
    ObservationBoundary.MutualDuplicationCase.mutualWitnessSystem_nonvacuous
      AltTerm.base AltTerm.base AltTerm.base

end MutualDuplicationSchemaReach
