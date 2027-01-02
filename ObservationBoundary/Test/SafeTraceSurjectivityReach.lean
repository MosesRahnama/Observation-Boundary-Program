import ObservationBoundary.Meta.SafeTrace_TripleLexExactness_FinalCatalog

namespace SafeTraceSurjectivityReach

open ObservationBoundary.SafeTraceTripleLexExactness
open ObservationBoundary.SafeTraceTripleLexExactnessFinalCatalog

#check concreteCarrierFaithfulnessObstruction
#check exists_trace_carrier_collision
#check final_catalog_projects_concreteCarrierFaithfulnessObstruction
#check final_catalog_projects_exists_trace_carrier_collision

example :
    ∃ t1 t2 : ObservationBoundary.Trace,
      t1 ≠ t2 ∧ traceRealization.toCarrier t1 = traceRealization.toCarrier t2 :=
  exists_trace_carrier_collision

example : ¬ Function.Injective traceRealization.toCarrier :=
  concreteCarrierFaithfulnessObstruction.not_toCarrier_injective

example :
    ∃ t1 t2 : ObservationBoundary.Trace,
      t1 ≠ t2 ∧ traceRealization.toCarrier t1 = traceRealization.toCarrier t2 :=
  final_catalog_projects_exists_trace_carrier_collision

end SafeTraceSurjectivityReach
