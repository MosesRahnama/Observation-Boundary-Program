import ObservationBoundary.Meta.HigherOrderRewriting_PolicyAudit

namespace HigherOrderRewritingPolicyAuditReach

open ObservationBoundary

#check ObservationBoundary.HigherOrderRewritingPolicyAudit.HOPolicyRow
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.HOPolicyRowStatus
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows_length
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows_mem_iff
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows_nodup
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_tree
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_sharedSurrogate
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_explicitSharing
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_betaCompatible
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_binderAware
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_captureSafe
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_fullCapture
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_unrestrictedHigherOrder
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.HigherOrderPolicyAuditCatalog
#check ObservationBoundary.HigherOrderRewritingPolicyAudit.higher_order_policy_audit_catalog

example : ObservationBoundary.HigherOrderRewritingPolicyAudit.HigherOrderPolicyAuditCatalog :=
  ObservationBoundary.HigherOrderRewritingPolicyAudit.higher_order_policy_audit_catalog

example : ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows.length = 8 :=
  ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows_length

example : ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows.Nodup :=
  ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRows_nodup

/-! ## Theorem-blocked full capture and total indexed row evidence -/

section RowEvidenceReach

open ObservationBoundary.HigherOrderRewritingPolicyAudit

#check @hoPolicyRowStatus_never_open
#check @HOPolicyRowEvidence
#check @hoPolicyRowEvidence_tree
#check @hoPolicyRowEvidence_sharedSurrogate
#check @hoPolicyRowEvidence_explicitSharing
#check @hoPolicyRowEvidence_betaCompatible
#check @hoPolicyRowEvidence_binderAware
#check @hoPolicyRowEvidence_captureSafe
#check @hoPolicyRowEvidence_fullCapture
#check @hoPolicyRowEvidence_unrestrictedHigherOrder
#check @hoPolicyRowEvidence_total
#check @hoPolicyRowStatus_fullCapture_is_evidence_backed

#print axioms HOPolicyRow
#print axioms HOPolicyRowStatus
#print axioms hoPolicyRows
#print axioms hoPolicyRowStatus
#print axioms hoPolicyRows_length
#print axioms hoPolicyRows_mem_iff
#print axioms hoPolicyRows_nodup
#print axioms hoPolicyRowStatus_fullCapture
#print axioms hoPolicyRowStatus_unrestrictedHigherOrder
#print axioms hoPolicyRowStatus_never_open
#print axioms HOPolicyRowEvidence
#print axioms hoPolicyRowEvidence_tree
#print axioms hoPolicyRowEvidence_sharedSurrogate
#print axioms hoPolicyRowEvidence_explicitSharing
#print axioms hoPolicyRowEvidence_betaCompatible
#print axioms hoPolicyRowEvidence_binderAware
#print axioms hoPolicyRowEvidence_captureSafe
#print axioms hoPolicyRowEvidence_fullCapture
#print axioms hoPolicyRowEvidence_unrestrictedHigherOrder
#print axioms hoPolicyRowEvidence_total
#print axioms hoPolicyRowStatus_fullCapture_is_evidence_backed
#print axioms higher_order_policy_audit_catalog

/-- Gate: the status enumeration is unchanged; the unused constructor is still available. -/
example : HOPolicyRowStatus := .open

/-- Gate: the full-capture row is theorem-blocked, not open. -/
example : hoPolicyRowStatus .fullCapture = .theoremBlocked :=
  hoPolicyRowStatus_fullCapture

/-- Gate: no row carries the `.open` tag any more. -/
example : ∀ row : HOPolicyRow, hoPolicyRowStatus row ≠ .open :=
  hoPolicyRowStatus_never_open

/-- Gate: evidence is total over the finite row taxonomy. -/
example : ∀ row : HOPolicyRow, HOPolicyRowEvidence row :=
  hoPolicyRowEvidence_total

/-- Gate: the unrestricted higher-order row records a refutation, so no unrestricted impossibility
theorem is being claimed. -/
example : ¬ ObservationBoundary.HigherOrderRewritingBoundary.UnqualifiedHigherOrderRewritingLiftClaim :=
  hoPolicyRowEvidence_unrestrictedHigherOrder

end RowEvidenceReach

end HigherOrderRewritingPolicyAuditReach
/-! ## Axiom footprints for the anchors above. -/

#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.HigherOrderPolicyAuditCatalog
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_betaCompatible
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_binderAware
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_captureSafe
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_explicitSharing
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_sharedSurrogate
#print axioms ObservationBoundary.HigherOrderRewritingPolicyAudit.hoPolicyRowStatus_tree
