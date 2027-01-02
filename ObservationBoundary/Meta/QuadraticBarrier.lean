import ObservationBoundary.Meta.QuadraticBarrier_Schema
import ObservationBoundary.Meta.CompositionalMeasure_Impossibility

namespace ObservationBoundary.QuadraticBarrier

open ObservationBoundary
open ObservationBoundary.Trace
open ObservationBoundary.StepDuplicating
open ObservationBoundary.CompositionalImpossibility

/-- KO7 root-orientation cannot be proved by a restricted quadratic counter measure
whenever the measure has an unbounded affine pump along the schema constructors. -/
theorem no_global_step_orientation_quadratic_of_unbounded
    (M : StepDuplicatingSchema.QuadraticCounterMeasure ko7Schema)
    (hunbounded : StepDuplicatingSchema.HasUnboundedRangeQ M) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval (· < ·) := by
  exact
    StepDuplicatingSchema.no_global_orients_quadratic_of_unbounded
      (Sys := ko7System) M hunbounded

/-- KO7 successor-pump specialization of the restricted quadratic barrier. -/
theorem no_global_step_orientation_quadratic_of_succ_pump
    (M : StepDuplicatingSchema.QuadraticCounterMeasure ko7Schema)
    (h_succ_bias : 1 ≤ M.succ_bias) (h_succ_scale : 1 ≤ M.succ_scale) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval (· < ·) := by
  exact
    StepDuplicatingSchema.no_global_orients_quadratic_of_succ_pump
      (Sys := ko7System) M h_succ_bias h_succ_scale

/-- KO7 wrap-pump specialization of the restricted quadratic barrier. -/
theorem no_global_step_orientation_quadratic_of_wrap_pump
    (M : StepDuplicatingSchema.QuadraticCounterMeasure ko7Schema)
    (h_wrap_bias : 1 ≤ M.wrap_const + M.wrap_right * M.c_base) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval (· < ·) := by
  exact
    StepDuplicatingSchema.no_global_orients_quadratic_of_wrap_pump
      (Sys := ko7System) M h_wrap_bias

end ObservationBoundary.QuadraticBarrier
