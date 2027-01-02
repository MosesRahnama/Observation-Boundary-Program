import ObservationBoundary.Meta.MatrixBarrierMix2_Schema
import ObservationBoundary.Meta.CompositionalMeasure_Impossibility

namespace ObservationBoundary.MatrixBarrierMix2

open ObservationBoundary
open ObservationBoundary.Trace
open ObservationBoundary.StepDuplicating
open ObservationBoundary.CompositionalImpossibility

/-- KO7 specialization of the balanced mixed-coordinate dimension-2 barrier. -/
theorem no_global_step_orientation_matrixMix2_of_sum_pump
    (M : StepDuplicatingSchema.MatrixMix2Measure ko7Schema)
    (hunbounded : StepDuplicatingSchema.HasUnboundedRangeSum M) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval StepDuplicatingSchema.PairLt := by
  exact
    StepDuplicatingSchema.no_global_orients_matrixMix2_of_sum_pump
      (Sys := ko7System) M hunbounded

end ObservationBoundary.MatrixBarrierMix2
