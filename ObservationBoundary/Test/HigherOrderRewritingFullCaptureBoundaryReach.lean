import ObservationBoundary.Meta.HigherOrderRewriting_FullCaptureBoundary

namespace HigherOrderRewritingFullCaptureBoundaryReach

open ObservationBoundary

#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureBoundaryRow
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureBoundaryRowStatus
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureBoundaryRows
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureBoundaryRowStatus
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureBoundaryRows_length
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureBoundaryRows_mem_iff
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureBoundaryRows_nodup
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLaw
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLawUpstreamObligation
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureTargetInterface
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureAvoidanceLaw_requiresBodyFreshness
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureAvoidanceLaw_counterexample
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureAvoidanceLaw_blocked
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_syntax_carrier
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_substitution_semantics
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.binder_aware_substitution_exact_capture_fragment
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.binder_aware_substitution_certified_fragment_success
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_sharing_policy_evidence
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_orientation_interface_blocked
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_target_interface_blocked
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_exact_boundary_status
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.HigherOrderFullCaptureBoundaryCatalog
#check ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.higher_order_full_capture_boundary_catalog

example : ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.HigherOrderFullCaptureBoundaryCatalog :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.higher_order_full_capture_boundary_catalog

example :
    ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLawUpstreamObligation :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureAvoidanceLaw_requiresBodyFreshness

example : ¬ ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLaw :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.fullCaptureAvoidanceLaw_blocked

example : ¬ ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureTargetInterface :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_target_interface_blocked

example : ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.FullCaptureSemanticsStatus :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.full_capture_exact_boundary_status

example :
    ObservationBoundary.HigherOrderRewritingBetaBinder.FreshFor 1
      (ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute 0
        ObservationBoundary.HigherOrderRewritingSyntax.HOTerm.atom
        ObservationBoundary.HigherOrderRewritingSyntax.HOTerm.atom) := by
  simp [ObservationBoundary.HigherOrderRewritingBetaBinder.FreshFor,
    ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute,
    ObservationBoundary.HigherOrderRewritingSyntax.substitute,
    ObservationBoundary.HigherOrderRewritingBetaBinder.FreeVarOccurs]

/-! ## Justification for tagging the full-capture row theorem-blocked -/

section BlockedJustificationReach

open ObservationBoundary.HigherOrderRewritingCaptureSubfamilies
open ObservationBoundary.HigherOrderRewritingFullCaptureBoundary

#check @FullCaptureRowBlockedJustification
#check @FullCaptureRowBlockedJustification.captureAvoidanceLawBlocked
#check @FullCaptureRowBlockedJustification.bodyFreshRepairedObligation
#check @FullCaptureRowBlockedJustification.targetInterfaceBlocked
#check @FullCaptureRowBlockedJustification.exactBoundaryStatus
#check @FullCaptureRowBlockedJustification.universalDirectMeasureNoGo
#check @FullCaptureRowBlockedJustification.varConstantFamilyUnboundedInhabitant
#check @FullCaptureRowBlockedJustification.varConstantUniversalNoGo
#check @FullCaptureRowBlockedJustification.varConstantConditionalNoGo
#check @FullCaptureRowBlockedJustification.varConstantZeroUnconditionalNoGo
#check @full_capture_row_blocked_justification
#check @full_capture_block_does_not_yield_unrestricted_impossibility

#print axioms FullCaptureBoundaryRow
#print axioms FullCaptureBoundaryRowStatus
#print axioms fullCaptureBoundaryRows
#print axioms fullCaptureBoundaryRowStatus
#print axioms fullCaptureBoundaryRows_length
#print axioms fullCaptureBoundaryRows_mem_iff
#print axioms fullCaptureBoundaryRows_nodup
#print axioms fullCaptureAvoidanceLaw_requiresBodyFreshness
#print axioms fullCaptureAvoidanceLaw_counterexample
#print axioms fullCaptureAvoidanceLaw_blocked
#print axioms full_capture_syntax_carrier
#print axioms full_capture_substitution_semantics
#print axioms binder_aware_substitution_exact_capture_fragment
#print axioms binder_aware_substitution_certified_fragment_success
#print axioms full_capture_sharing_policy_evidence
#print axioms full_capture_orientation_interface_blocked
#print axioms full_capture_target_interface_blocked
#print axioms full_capture_exact_boundary_status
#print axioms higher_order_full_capture_boundary_catalog
#print axioms FullCaptureRowBlockedJustification
#print axioms FullCaptureRowBlockedJustification.captureAvoidanceLawBlocked
#print axioms FullCaptureRowBlockedJustification.bodyFreshRepairedObligation
#print axioms FullCaptureRowBlockedJustification.targetInterfaceBlocked
#print axioms FullCaptureRowBlockedJustification.exactBoundaryStatus
#print axioms FullCaptureRowBlockedJustification.universalDirectMeasureNoGo
#print axioms FullCaptureRowBlockedJustification.varConstantFamilyUnboundedInhabitant
#print axioms FullCaptureRowBlockedJustification.varConstantUniversalNoGo
#print axioms FullCaptureRowBlockedJustification.varConstantConditionalNoGo
#print axioms FullCaptureRowBlockedJustification.varConstantZeroUnconditionalNoGo
#print axioms full_capture_row_blocked_justification
#print axioms full_capture_block_does_not_yield_unrestricted_impossibility

/-- Gate: every component of the theorem-blocked justification is proved. -/
example : FullCaptureRowBlockedJustification :=
  full_capture_row_blocked_justification

/-- Gate: the conditional arbitrary-`c` no-go is carried with its premise intact. -/
example :
    ∀ (c : Nat) (M : VarConstantDirectHOMeasure c),
      UnboundedRange M → ¬ VarConstantOrientsDuplicatingBeta M :=
  full_capture_row_blocked_justification.varConstantConditionalNoGo

/-- Gate: the stronger arbitrary-`c` no-go is carried without a range premise. -/
example :
    ∀ (c : Nat) (M : VarConstantDirectHOMeasure c),
      ¬ VarConstantOrientsDuplicatingBeta M :=
  full_capture_row_blocked_justification.varConstantUniversalNoGo

/-- Gate: the unconditional `c = 0` no-go is carried separately, with no premise. -/
example : ∀ M : VarConstantDirectHOMeasure 0, ¬ VarConstantOrientsDuplicatingBeta M :=
  full_capture_row_blocked_justification.varConstantZeroUnconditionalNoGo

/-- Gate: the family is inhabited by an unbounded member at every `c`. -/
example : ∀ c : Nat, ∃ M : VarConstantDirectHOMeasure c, UnboundedRange M :=
  full_capture_row_blocked_justification.varConstantFamilyUnboundedInhabitant

/-- Gate: blocking does not upgrade into an unrestricted higher-order impossibility theorem. -/
example : ¬ ObservationBoundary.HigherOrderRewritingBoundary.UnqualifiedHigherOrderRewritingLiftClaim :=
  full_capture_block_does_not_yield_unrestricted_impossibility

end BlockedJustificationReach

end HigherOrderRewritingFullCaptureBoundaryReach

/-! ## Axiom footprints for the anchors above. -/

#print axioms ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLaw
#print axioms ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureAvoidanceLawUpstreamObligation
#print axioms ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.FullCaptureTargetInterface
#print axioms ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.HigherOrderFullCaptureBoundaryCatalog
