import ObservationBoundary.Meta.HigherOrderRewriting_Closeout

namespace HigherOrderRewritingCloseoutReach

open ObservationBoundary

#check ObservationBoundary.HigherOrderRewritingCloseout.HOCloseoutRow
#check ObservationBoundary.HigherOrderRewritingCloseout.HOCloseoutRowStatus
#check ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRows
#check ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRowStatus
#check ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRows_length
#check ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRows_mem_iff
#check ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRows_nodup
#check ObservationBoundary.HigherOrderRewritingCloseout.HigherOrderRewritingCloseoutCatalog
#check ObservationBoundary.HigherOrderRewritingCloseout.higher_order_rewriting_closeout_catalog

example : ObservationBoundary.HigherOrderRewritingCloseout.HigherOrderRewritingCloseoutCatalog :=
  ObservationBoundary.HigherOrderRewritingCloseout.higher_order_rewriting_closeout_catalog

example : ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.HigherOrderFullCaptureBoundaryCatalog :=
  ObservationBoundary.HigherOrderRewritingCloseout.higher_order_rewriting_closeout_catalog.fullCaptureRowEvidence

example : ¬ ObservationBoundary.HigherOrderRewritingBoundary.UnqualifiedHigherOrderRewritingLiftClaim :=
  ObservationBoundary.HigherOrderRewritingCloseout.higher_order_rewriting_closeout_catalog.unrestrictedHigherOrderRowEvidence

/-! ## Status/evidence projections and preserved nonclaim -/

section CloseoutEvidenceReach

open ObservationBoundary.HigherOrderRewritingPolicyAudit
open ObservationBoundary.HigherOrderRewritingFullCaptureBoundary
open ObservationBoundary.HigherOrderRewritingCloseout

#check @hoCloseoutRowStatus_fullCapture
#check @hoCloseoutRowStatus_unrestrictedHigherOrder
#check @hoCloseoutRowStatus_never_open
#check @HOCloseoutRowEvidence
#check @hoCloseoutRowEvidence_total
#check @hoCloseoutRowStatus_fullCapture_is_evidence_backed
#check @closeout_full_capture_avoidance_law_blocked
#check @closeout_full_capture_avoidance_law_body_fresh_obligation
#check @closeout_no_unrestricted_higher_order_impossibility

#print axioms hoCloseoutRows_length
#print axioms hoCloseoutRows_mem_iff
#print axioms hoCloseoutRows_nodup
#print axioms hoCloseoutRowStatus
#print axioms hoCloseoutRowStatus_fullCapture
#print axioms hoCloseoutRowStatus_unrestrictedHigherOrder
#print axioms hoCloseoutRowStatus_never_open
#print axioms HOCloseoutRowEvidence
#print axioms hoCloseoutRowEvidence_total
#print axioms hoCloseoutRowStatus_fullCapture_is_evidence_backed
#print axioms closeout_full_capture_avoidance_law_blocked
#print axioms closeout_full_capture_avoidance_law_body_fresh_obligation
#print axioms closeout_no_unrestricted_higher_order_impossibility
#print axioms higher_order_rewriting_closeout_catalog

/-- Gate: the closeout full-capture row agrees with the policy-audit status. -/
example : hoCloseoutRowStatus .fullCapture = .theoremBlocked :=
  hoCloseoutRowStatus_fullCapture

/-- Gate: closeout evidence is total. -/
example : ∀ row : HOCloseoutRow, HOCloseoutRowEvidence row :=
  hoCloseoutRowEvidence_total

/-- Gate: the theorem refuting `FullCaptureAvoidanceLaw` is preserved. -/
example : ¬ FullCaptureAvoidanceLaw :=
  closeout_full_capture_avoidance_law_blocked

/-- Gate: the body-fresh repaired obligation is preserved. -/
example : FullCaptureAvoidanceLawUpstreamObligation :=
  closeout_full_capture_avoidance_law_body_fresh_obligation

/-- Gate: no unrestricted higher-order impossibility theorem follows. -/
example : ¬ ObservationBoundary.HigherOrderRewritingBoundary.UnqualifiedHigherOrderRewritingLiftClaim :=
  closeout_no_unrestricted_higher_order_impossibility

end CloseoutEvidenceReach

end HigherOrderRewritingCloseoutReach

/-! ## Axiom footprints for the anchors above. -/

#print axioms ObservationBoundary.HigherOrderRewritingCloseout.HigherOrderRewritingCloseoutCatalog
#print axioms ObservationBoundary.HigherOrderRewritingCloseout.HOCloseoutRow
#print axioms ObservationBoundary.HigherOrderRewritingCloseout.hoCloseoutRows
