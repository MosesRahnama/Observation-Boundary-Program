import ObservationBoundary.Meta.HigherOrderRewriting_CaptureSubfamilies

namespace HigherOrderRewritingCaptureSubfamiliesReach

open ObservationBoundary

#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.IsLam
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeHOTerm
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeHOTerm
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeHOTerm
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.LinearHOTerm
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.DAGSharedHOTerm
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeContext
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.CaptureSafeSubstitutionObligation
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ContextSafeSubstitutionObligation
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaCounterexamplePackage
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeBoundaryEmbedding
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.FullCaptureSemanticsStatus
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.HigherOrderCaptureSubfamilyCatalog
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_not_lam
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_betaFree
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_binderFree
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.embedSharedTerm_dagShared
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_closedFragment_linear
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.binderFree_substitute
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_substitute
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeContext.plug_binderFree
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeContext.plug_betaFree
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_closedFragment_has_boundary_term
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_fragment_embeds_old_no_sharing_boundary
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.beta_compatible_counterexample_package
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_binder_aware
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_requires_freshness
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_argument_binder_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_argument_share_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_body_binder_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_body_share_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_under_binder
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_preserves_binder_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_preserves_share_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_binder_free_context
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_beta_free_context
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_term_binder_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_term_beta_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_plug_binder_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_plug_beta_free
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.full_capture_semantics_exact_boundary
#check ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.capture_subfamily_catalog

example : ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.HigherOrderCaptureSubfamilyCatalog :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.capture_subfamily_catalog

example : ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.FullCaptureSemanticsStatus :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.full_capture_semantics_exact_boundary

example : ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaCounterexamplePackage :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.beta_compatible_counterexample_package

example {t : ObservationBoundary.HigherOrderRewritingSyntax.HOTerm}
    (ht : ObservationBoundary.HigherOrderRewritingSyntax.ClosedFragment t) :
    ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeHOTerm t :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_betaFree ht

example {t : ObservationBoundary.HigherOrderRewritingSyntax.HOTerm}
    (ht : ObservationBoundary.HigherOrderRewritingSyntax.ClosedFragment t) :
    ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeHOTerm t :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_binderFree ht

example {t : ObservationBoundary.HigherOrderRewritingSyntax.HOTerm}
    (ht : ObservationBoundary.HigherOrderRewritingSyntax.ClosedFragment t)
    (hs : ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeHOTerm t) :
    ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeBoundaryEmbedding t :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_fragment_embeds_old_no_sharing_boundary ht hs

/-! ## Direct higher-order measure layer and the arbitrary variable-constant family -/

section VarConstantFamilyReach

open ObservationBoundary.HigherOrderRewritingSyntax
open ObservationBoundary.HigherOrderRewritingCaptureSubfamilies

#check @DirectHOMeasure
#check @DirectHOMeasure.eval
#check @DirectHOMeasure.eval_app
#check @DirectHOMeasure.eval_lam
#check @DirectHOMeasure.eval_var
#check @policyDirectMeasure
#check @policyDirectMeasure_nontrivial
#check @OrientsDuplicatingBeta
#check @no_directHOMeasure_orients_duplicating_beta
#check @FullCaptureUniversalBoundary
#check @full_capture_universal_boundary
#check @betaCompatible_policyCounter_not_orients_duplicating

#check @VarConstantDirectHOMeasure
#check @VarConstantDirectHOMeasure.eval
#check @VarConstantDirectHOMeasure.eval_app
#check @VarConstantDirectHOMeasure.eval_lam
#check @VarConstantDirectHOMeasure.eval_var
#check @VarConstantOrientsDuplicatingBeta
#check @UnboundedRange
#check @varOccurrenceCount
#check @varConstantEval
#check @varConstantEval_app
#check @varConstantEval_lam
#check @varConstantEval_var
#check @varConstantEval_succ
#check @varConstantEval_atom
#check @atomSuccPump
#check @varConstantEval_atomSuccPump
#check @varConstantWitness
#check @varConstantWitness_eval
#check @varConstantWitness_unboundedRange
#check @varConstant_family_has_unbounded_inhabitant
#check @varConstant_orientation_forces_threshold
#check @varConstant_orients_duplicating_beta_iff_below_threshold
#check @varConstant_threshold_is_attained
#check @no_varConstantDirectHOMeasure_orients_duplicating_beta
#check @no_unbounded_varConstantDirectHOMeasure_orients_duplicating_beta
#check @no_varConstantDirectHOMeasure_zero_orients_duplicating_beta
#check @DirectHOMeasure.toVarConstantZero
#check @directHOMeasure_toVarConstantZero_eval
#check @directHOMeasure_orients_iff_varConstantZero_orients
#check @VarConstantFamilyBoundary
#check @VarConstantFamilyBoundary.familyUnboundedInhabitant
#check @VarConstantFamilyBoundary.unconditionalArbitraryConstantNoGo
#check @VarConstantFamilyBoundary.conditionalArbitraryConstantNoGo
#check @VarConstantFamilyBoundary.unconditionalZeroConstantNoGo
#check @VarConstantFamilyBoundary.adapterRecoversLiveTheorem
#check @var_constant_family_boundary

#print axioms DirectHOMeasure
#print axioms policyDirectMeasure
#print axioms policyDirectMeasure_nontrivial
#print axioms OrientsDuplicatingBeta
#print axioms no_directHOMeasure_orients_duplicating_beta
#print axioms full_capture_universal_boundary
#print axioms betaCompatible_policyCounter_not_orients_duplicating
#print axioms full_capture_semantics_exact_boundary
#print axioms capture_subfamily_catalog
#print axioms VarConstantDirectHOMeasure
#print axioms VarConstantDirectHOMeasure.eval
#print axioms VarConstantDirectHOMeasure.eval_app
#print axioms VarConstantDirectHOMeasure.eval_lam
#print axioms VarConstantDirectHOMeasure.eval_var
#print axioms VarConstantOrientsDuplicatingBeta
#print axioms UnboundedRange
#print axioms varOccurrenceCount
#print axioms varConstantEval
#print axioms varConstantEval_app
#print axioms varConstantEval_lam
#print axioms varConstantEval_var
#print axioms varConstantEval_succ
#print axioms varConstantEval_atom
#print axioms atomSuccPump
#print axioms varConstantEval_atomSuccPump
#print axioms varConstantWitness
#print axioms varConstantWitness_eval
#print axioms varConstantWitness_unboundedRange
#print axioms varConstant_family_has_unbounded_inhabitant
#print axioms varConstant_orientation_forces_threshold
#print axioms varConstant_orients_duplicating_beta_iff_below_threshold
#print axioms varConstant_threshold_is_attained
#print axioms no_varConstantDirectHOMeasure_orients_duplicating_beta
#print axioms no_unbounded_varConstantDirectHOMeasure_orients_duplicating_beta
#print axioms no_varConstantDirectHOMeasure_zero_orients_duplicating_beta
#print axioms DirectHOMeasure.toVarConstantZero
#print axioms directHOMeasure_toVarConstantZero_eval
#print axioms directHOMeasure_orients_iff_varConstantZero_orients
#print axioms VarConstantFamilyBoundary
#print axioms VarConstantFamilyBoundary.familyUnboundedInhabitant
#print axioms VarConstantFamilyBoundary.unconditionalArbitraryConstantNoGo
#print axioms VarConstantFamilyBoundary.conditionalArbitraryConstantNoGo
#print axioms VarConstantFamilyBoundary.unconditionalZeroConstantNoGo
#print axioms VarConstantFamilyBoundary.adapterRecoversLiveTheorem
#print axioms var_constant_family_boundary

/-- Gate: an explicit unbounded inhabitant exists for every `c`, so the conditional no-go is not
vacuous at any constant. -/
example : ∀ c : Nat, ∃ M : VarConstantDirectHOMeasure c, UnboundedRange M :=
  varConstant_family_has_unbounded_inhabitant

/-- Gate: the concrete witness at an arbitrary `c` is the named one and it is unbounded. -/
example (c : Nat) : UnboundedRange (varConstantWitness c) :=
  varConstantWitness_unboundedRange c

/-- Gate: the arbitrary-`c` theorem is conditional. Its `UnboundedRange` premise is present in the
statement and is discharged only by supplying a pump. -/
example {c : Nat} (M : VarConstantDirectHOMeasure c) (hUnbounded : UnboundedRange M) :
    ¬ VarConstantOrientsDuplicatingBeta M :=
  no_unbounded_varConstantDirectHOMeasure_orients_duplicating_beta M hUnbounded

/-- Gate: the `c = 0` theorem is unconditional. No `UnboundedRange` premise appears. -/
example (M : VarConstantDirectHOMeasure 0) : ¬ VarConstantOrientsDuplicatingBeta M :=
  no_varConstantDirectHOMeasure_zero_orients_duplicating_beta M

/-- Gate: the exact threshold is `2 * c`. -/
example {c : Nat} (M : VarConstantDirectHOMeasure c)
    (hOrients : VarConstantOrientsDuplicatingBeta M) (t : HOTerm) :
    M.eval t < 2 * c :=
  varConstant_orientation_forces_threshold M hOrients t

/-- Gate: the pointwise threshold characterization is an equivalence. -/
example {c : Nat} (M : VarConstantDirectHOMeasure c) :
    VarConstantOrientsDuplicatingBeta M ↔ ∀ t : HOTerm, M.eval t < 2 * c :=
  varConstant_orients_duplicating_beta_iff_below_threshold M

/-- Gate: every member attains the threshold, so the arbitrary-`c` boundary is unconditional. -/
example {c : Nat} (M : VarConstantDirectHOMeasure c) :
    ¬ VarConstantOrientsDuplicatingBeta M :=
  no_varConstantDirectHOMeasure_orients_duplicating_beta M

/-- Gate: the adapter is explicit, evaluation-preserving, and recovers the live unconditional
theorem with its public type unchanged. -/
example (M : DirectHOMeasure) : ¬ OrientsDuplicatingBeta M :=
  no_directHOMeasure_orients_duplicating_beta M

/-- Gate: the adapter identifies the two orientation predicates exactly. -/
example (M : DirectHOMeasure) :
    OrientsDuplicatingBeta M ↔ VarConstantOrientsDuplicatingBeta M.toVarConstantZero :=
  directHOMeasure_orients_iff_varConstantZero_orients M

end VarConstantFamilyReach

end HigherOrderRewritingCaptureSubfamiliesReach

/-! ## Axiom footprints for the anchors above. -/

section LasotParityCompletion
open HigherOrderRewritingCaptureSubfamiliesReach
open ObservationBoundary
open ObservationBoundary.HigherOrderRewritingSyntax
open ObservationBoundary.HigherOrderRewritingCaptureSubfamilies

#print axioms FullCaptureUniversalBoundary
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.beta_compatible_counterexample_package
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaCounterexamplePackage
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeContext
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeContext.plug_betaFree
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeHOTerm
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.binderFree_substitute
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeContext.plug_binderFree
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeHOTerm
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.CaptureSafeSubstitutionObligation
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_preserves_binder_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_preserves_share_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_argument_binder_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_argument_share_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_binder_aware
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_body_binder_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_projects_body_share_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_requires_freshness
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_under_binder
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_betaFree
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_binderFree
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.closedFragment_not_lam
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ContextSafeSubstitutionObligation
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_plug_beta_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_plug_binder_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_beta_free_context
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_binder_free_context
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_term_beta_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.contextSafeSubstitutionObligation_projects_term_binder_free
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.DAGSharedHOTerm
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.embedSharedTerm_dagShared
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.FullCaptureSemanticsStatus
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.HigherOrderCaptureSubfamilyCatalog
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.IsLam
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.LinearHOTerm
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_closedFragment_has_boundary_term
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_closedFragment_linear
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_fragment_embeds_old_no_sharing_boundary
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.shareFree_substitute
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeBoundaryEmbedding
#print axioms ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeHOTerm
end LasotParityCompletion
