import ObservationBoundary.Meta.RDRSTerminationMethodUniverseCloseout

/-!
# Reachability check: RDRS termination-method universe certificate

Every layer marker is reachable through the final
certificate and the 76-row universe substrate is
visible at the top level.

All theorems pin existing aggregate facts by structural projection
on the certificate. The checks use kernel axioms only.
-/

set_option autoImplicit false

namespace RDRSTerminationMethodUniverseCloseoutReach

open ObservationBoundary.RDRSTerminationMethodUniverse
open ObservationBoundary.RDRSTerminationMethodUniverseCloseout

#check RDRSUniverseClosed
#check rdrs_termination_method_universe_closed
#check rdrs_termination_method_universe_closed_anchor
#check rdrs_termination_method_universe_closed.universeRowCount
#check rdrs_termination_method_universe_closed.universeRowsNodup
#check rdrs_termination_method_universe_closed.universeRowsComplete
#check rdrs_termination_method_universe_closed.statusTotal
#check rdrs_termination_method_universe_closed.atlasComplete
#check rdrs_termination_method_universe_closed.pathOrderLayerClosed
#check rdrs_termination_method_universe_closed.algebraicInterpretationLayerClosed
#check rdrs_termination_method_universe_closed.semanticStructuralLayerClosed
#check rdrs_termination_method_universe_closed.dpProcessorClassificationClosed
#check rdrs_termination_method_universe_closed.typeComputabilityNoBarrierZonesClosed
#check rdrs_termination_method_universe_closed.nonconservativeEscapeLayerClosed
#check rdrs_termination_method_universe_closed.conditionalTypedLayerClosed

/-- The 76-row universe count is reachable through the closeout. -/
theorem reach_universe_row_count :
    ObservationBoundary.RDRSTerminationMethodUniverse.allMethodFamilies.length = 76 :=
  rdrs_termination_method_universe_closed.universeRowCount

/-- The universe row enum is `Nodup` through the closeout. -/
theorem reach_universe_rows_nodup :
    ObservationBoundary.RDRSTerminationMethodUniverse.allMethodFamilies.Nodup :=
  rdrs_termination_method_universe_closed.universeRowsNodup

/-- Every termination-method family appears in the universe row list. -/
theorem reach_universe_rows_complete
    (family : ObservationBoundary.RDRSTerminationMethodUniverse.RDRSMethodFamily) :
    family ∈ ObservationBoundary.RDRSTerminationMethodUniverse.allMethodFamilies :=
  rdrs_termination_method_universe_closed.universeRowsComplete family

/-- Every row has a terminal `statusOf` through the closeout. -/
theorem reach_status_total
    (family : ObservationBoundary.RDRSTerminationMethodUniverse.RDRSMethodFamily) :
    ∃ status : ObservationBoundary.RDRSTerminationMethodUniverse.RDRSMethodStatus,
      ObservationBoundary.RDRSTerminationMethodUniverse.statusOf family = status :=
  rdrs_termination_method_universe_closed.statusTotal family

/-- The audit anchor is the expected fully-qualified Lean name. -/
theorem reach_anchor_value :
    rdrs_termination_method_universe_closed_anchor =
      "ObservationBoundary.RDRSTerminationMethodUniverseCloseout.rdrs_termination_method_universe_closed" :=
  rfl

end RDRSTerminationMethodUniverseCloseoutReach
