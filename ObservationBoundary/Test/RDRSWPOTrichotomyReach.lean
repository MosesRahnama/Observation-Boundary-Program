import ObservationBoundary.Meta.RDRSWPOTrichotomy

/-!
Reachability check for the WPO-trichotomy shim at
`Meta/RDRSWPOTrichotomy.lean`. Confirms that:

* The shim's namespace is reachable.
* The supersession marker is closed.
* The two real substitute modules' closure markers resolve transitively.
-/

namespace ObservationBoundary.Test.RDRSWPOTrichotomyReach

#check @ObservationBoundary.RDRSWPOTrichotomy.supersededBy
#check @ObservationBoundary.RDRSWPOTrichotomy.rdrs_wpo_trichotomy_shim_marker
#check @ObservationBoundary.RDRSAlgebraicInterpretationAtlas.rdrs_algebraic_interpretation_layer_closed
#check @ObservationBoundary.RDRSPathOrderDichotomy.pathOrderAtlasRows_length

end ObservationBoundary.Test.RDRSWPOTrichotomyReach
