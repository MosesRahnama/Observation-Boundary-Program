import ObservationBoundary.Meta.MatrixBarrierArbitrary_Schema
import ObservationBoundary.Meta.CompositionalMeasure_Impossibility

namespace ObservationBoundary.MatrixBarrierArbitrary

open ObservationBoundary
open ObservationBoundary.StepDuplicating
open ObservationBoundary.CompositionalImpossibility

/-- KO7 specialization of the arbitrary mixed-matrix scalar-dominance barrier. -/
theorem no_global_step_orientation_matrixArbitrary_of_scalar_dominance_pump
    {d : Nat}
    (M : StepDuplicatingSchema.MatrixArbitraryMeasure ko7Schema d)
    {R : StepDuplicatingSchema.MatrixVec d → StepDuplicatingSchema.MatrixVec d → Prop}
    (D : StepDuplicatingSchema.MatrixScalarDominance M.weight R)
    (hunbounded : StepDuplicatingSchema.HasUnboundedScalarizedRange M) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval R := by
  exact
    StepDuplicatingSchema.no_global_orients_matrixArbitrary_of_scalar_dominance_pump
      (Sys := ko7System) M D hunbounded

end ObservationBoundary.MatrixBarrierArbitrary
