import ObservationBoundary.Meta.MatrixBarrierLexPermD_Schema
import ObservationBoundary.Meta.CompositionalMeasure_Impossibility

namespace ObservationBoundary.MatrixBarrierLexPermD

open ObservationBoundary
open ObservationBoundary.Trace
open ObservationBoundary.StepDuplicating
open ObservationBoundary.CompositionalImpossibility

/-- KO7 unconditional specialization for the strengthened permutation-priority subclass. -/
theorem no_global_step_orientation_matrixLexPermD_with_primary_pump
    {d : Nat} (M : StepDuplicatingSchema.MatrixLexPermMeasureDWithPrimaryPump ko7Schema d) :
    ¬ StepDuplicatingSchema.GlobalOrients ko7System M.eval
        (StepDuplicatingSchema.VecPermLexLt M.priority) := by
  exact
    StepDuplicatingSchema.no_global_orients_matrixLexPermD_with_primary_pump
      (Sys := ko7System) M

end ObservationBoundary.MatrixBarrierLexPermD
