import ObservationBoundary.Meta.HigherOrderSharingBoundary_FinalCatalog
import ObservationBoundary.Meta.HigherOrderRewriting_FinalCatalog

/-!
# M2 Higher-Order Sharing Boundary API

This module exposes the already-validated M2 sharing-boundary catalog through
stable API names only. It does not add a new theorem program.
-/

namespace ObservationBoundary.HigherOrderSharingBoundaryAPI

open ObservationBoundary.SharingBarrierLift
open ObservationBoundary.HigherOrderSharingBoundary
open ObservationBoundary.HigherOrderNoSharingBoundary
open ObservationBoundary.HigherOrderSharingBoundaryFinalCatalog
open ObservationBoundary.HigherOrderRewritingCaptureSubfamilies
open ObservationBoundary.HigherOrderRewritingDecidableClassifiers
open ObservationBoundary.HigherOrderRewritingCaptureDecidable
open ObservationBoundary.HigherOrderRewritingPolicyAudit

/-- Stable API alias for the final M2 catalog. -/
abbrev FinalCatalog : Prop := HigherOrderSharingBoundaryCatalog

/-- Stable API alias for the explicit M2 scope marker. -/
abbrev FullHigherOrderOutsideCatalog : Prop := FullHigherOrderRewritingOutsideCatalog

/-- Stable API entrypoint for the final M2 catalog. -/
theorem final_catalog : FinalCatalog :=
  higher_order_sharing_boundary_final_catalog

/-- Stable API projection for the shared-policy counterexample. -/
theorem shared_policy_counterexample :
    HOPolicyOrientsStep .shared
      ∧ (∀ b s n : SharedTerm,
        HOPolicyCounter .shared
          (embedSharedTerm (SharedTerm.shareApp s (SharedTerm.recur b s n))) <
        HOPolicyCounter .shared
          (embedSharedTerm (SharedTerm.recur b s (SharedTerm.succ n)))) :=
  final_catalog_projects_shared_counterexample

/-- Stable API projection for the blocker against an unqualified lift. -/
theorem unqualified_lift_blocker :
    ¬ UnqualifiedHigherOrderLiftClaim :=
  final_catalog_projects_unqualified_lift_blocker

/-- Stable API projection for the theorem-visible no-sharing requirement. -/
theorem no_sharing_requirement :
    NoSharingBoundaryStatus :=
  final_catalog_projects_no_sharing_requirement

/-- Stable API projection marking full higher-order rewriting as outside the current
catalog. -/
theorem full_higher_order_outside_catalog :
    FullHigherOrderOutsideCatalog :=
  final_catalog_records_full_higher_order_not_claimed

/-- Stable API alias for the explicit higher-order rewriting policy carrier. -/
abbrev RewritingPolicyClass := ObservationBoundary.HigherOrderRewritingSyntax.PolicyClass

/-- Stable API alias for the explicit higher-order rewriting term syntax. -/
abbrev RewritingTerm := ObservationBoundary.HigherOrderRewritingSyntax.HOTerm

/-- Stable API alias for the explicit higher-order rewriting one-hole contexts. -/
abbrev RewritingContext := ObservationBoundary.HigherOrderRewritingSyntax.Context

/-- Stable API alias for the explicit closed fragment. -/
abbrev RewritingClosedFragment := ObservationBoundary.HigherOrderRewritingSyntax.ClosedFragment

/-- Stable API alias for the explicit higher-order rewriting step relation. -/
abbrev RewritingStep := ObservationBoundary.HigherOrderRewritingBoundary.RewriteStep

/-- Stable API alias for the explicit higher-order rewriting counter. -/
abbrev RewritingCounter := ObservationBoundary.HigherOrderRewritingBoundary.PolicyCounter

/-- Stable API alias for the explicit higher-order rewriting orientation predicate. -/
abbrev RewritingOrientsStep := ObservationBoundary.HigherOrderRewritingBoundary.PolicyOrientsStep

/-- Stable API alias for the explicit beta-step relation. -/
abbrev RewritingBetaStep := ObservationBoundary.HigherOrderRewritingBetaBinder.BetaStep

/-- Stable API alias for contextual beta closure over one-hole contexts. -/
abbrev RewritingContextualBetaStep :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.ContextualBetaStep

/-- Stable API alias for binder-free higher-order rewriting contexts. -/
abbrev RewritingBinderFreeContext :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.BinderFreeContext

/-- Stable API alias for beta-step orientation restricted to the policy counter. -/
abbrev RewritingBetaStepOrientsCounter (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.BetaStepOrientsPolicyCounter policy

/-- Stable API alias for the named binder-aware freshness predicate. -/
abbrev RewritingFreshFor (binderName : Nat) (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.FreshFor binderName t

/-- Stable API alias for the named binder-aware substitution obligation. -/
abbrev RewritingBinderAwareSubstitutionObligation
    (name binderName : Nat) (arg body : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.BinderAwareSubstitutionObligation
    name binderName arg body

/-- Stable API alias for the conservative linear higher-order fragment. -/
abbrev RewritingLinearTerm (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.LinearHOTerm t

/-- Stable API alias for the conservative beta-free term fragment. -/
abbrev RewritingBetaFreeTerm (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeHOTerm t

/-- Stable API alias for the conservative binder-free term fragment. -/
abbrev RewritingBinderFreeTerm (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BinderFreeHOTerm t

/-- Stable API alias for the conservative share-free term fragment. -/
abbrev RewritingShareFreeTerm (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeHOTerm t

/-- Stable API alias for the conservative DAG/shared fragment. -/
abbrev RewritingDAGSharedTerm (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.DAGSharedHOTerm t

/-- Stable API alias for beta-free plugging contexts. -/
abbrev RewritingBetaFreeContext (c : RewritingContext) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaFreeContext c

/-- Stable API alias for the exact capture-side substitution obligation. -/
abbrev RewritingCaptureSafeSubstitutionObligation
    (name binderName : Nat) (arg body : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.CaptureSafeSubstitutionObligation
    name binderName arg body

/-- Stable API alias for the exact context-side substitution obligation. -/
abbrev RewritingContextSafeSubstitutionObligation
    (c : RewritingContext) (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ContextSafeSubstitutionObligation c t

/-- Stable API alias for the old-boundary embedding witness on share-free fragments. -/
abbrev RewritingShareFreeBoundaryEmbedding (t : RewritingTerm) : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.ShareFreeBoundaryEmbedding t

/-- Stable API alias for the packaged beta counterexample. -/
abbrev RewritingBetaCounterexamplePackage : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.BetaCounterexamplePackage

/-- Stable API alias for the capture/subfamily catalog. -/
abbrev RewritingCaptureSubfamilyCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.HigherOrderCaptureSubfamilyCatalog

/-- Stable API alias for the decidable classifier catalog. -/
abbrev RewritingDecidableClassifierCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.HigherOrderDecidableClassifierCatalog

/-- Stable API alias for the executable capture-decision catalog. -/
abbrev RewritingCaptureDecidableCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureDecidable.HigherOrderCaptureDecidableCatalog

/-- Stable API alias for the finite higher-order policy audit catalog. -/
abbrev RewritingPolicyAuditCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingPolicyAudit.HigherOrderPolicyAuditCatalog

/-- Stable API alias for the typed full-capture boundary catalog. -/
abbrev RewritingFullCaptureBoundaryCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingFullCaptureBoundary.HigherOrderFullCaptureBoundaryCatalog

/-- Stable API alias for the finite M2 closeout catalog. -/
abbrev RewritingCloseoutCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingCloseout.HigherOrderRewritingCloseoutCatalog

/-- Stable API alias for the proved full-capture counterexample boundary. -/
abbrev RewritingFullCaptureSemanticsStatus : Prop :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.FullCaptureSemanticsStatus

/-- Stable API `isLam` classifier. -/
def is_lam_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.isLam

/-- Stable API binder-free classifier. -/
def binder_free_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.binderFree?

/-- Stable API share-free classifier. -/
def share_free_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.shareFree?

/-- Stable API beta-free classifier. -/
def beta_free_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.betaFree?

/-- Stable API conservative linear classifier. -/
def linear_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.linear?

/-- Stable API conservative DAG/shared classifier. -/
def dag_shared_classifier : RewritingTerm → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.dagShared?

/-- Stable API binder-free context classifier. -/
def binder_free_context_classifier : RewritingContext → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.binderFreeContext?

/-- Stable API beta-free context classifier. -/
def beta_free_context_classifier : RewritingContext → Bool :=
  ObservationBoundary.HigherOrderRewritingDecidableClassifiers.betaFreeContext?

/-- Stable API alias for the explicit higher-order rewriting final catalog. -/
abbrev RewritingFinalCatalog : Prop :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.HigherOrderRewritingCatalog

/-- Stable API alias for the exact higher-order rewriting policy-subfamily split. -/
abbrev RewritingPolicySubfamilies : Prop :=
  ObservationBoundary.HigherOrderRewritingBoundary.PolicySubfamilyStatus

/-- Stable API alias for the clean policy-branch split after the beta/binder extension. -/
abbrev RewritingPolicyBranchSplit : Prop :=
  ObservationBoundary.HigherOrderRewritingBetaBinder.PolicyBranchSplitStatus

/-- Stable API alias for the explicit higher-order rewriting tree subfamily. -/
abbrev TreeHigherOrder (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingSyntax.TreeHO policy

/-- Stable API alias for the explicit higher-order rewriting shared subfamily. -/
abbrev SharedHigherOrder (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingSyntax.SharedHO policy

/-- Stable API alias for the explicit higher-order rewriting explicit-sharing subfamily. -/
abbrev ExplicitSharingHigherOrder (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingSyntax.ExplicitSharingHO policy

/-- Stable API alias for sharing-aware higher-order rewriting status. -/
abbrev SharingAwareHigherOrder (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingBoundary.SharingAwareHO policy

/-- Stable API alias for typed substitution-closed status. -/
abbrev SubstitutionClosedStatus (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingBoundary.SubstitutionClosedHO policy

/-- Stable API alias for typed context-closed status. -/
abbrev ContextClosedStatus (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingBoundary.ContextClosedHO policy

/-- Stable API alias for the typed beta-compatible status. -/
abbrev BetaCompatibleHigherOrderStatus (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingSyntax.BetaCompatibleStatus policy

/-- Stable API alias for the typed binder-aware status. -/
abbrev BinderAwareStatus (policy : RewritingPolicyClass) : Prop :=
  ObservationBoundary.HigherOrderRewritingSyntax.BinderStatus policy

/-- Stable API alias for the blocker against an unqualified full higher-order rewriting lift. -/
abbrev UnqualifiedRewritingLiftClaim : Prop :=
  ObservationBoundary.HigherOrderRewritingBoundary.UnqualifiedHigherOrderRewritingLiftClaim

/-- Stable API tree/no-sharing policy. -/
def tree_policy : RewritingPolicyClass :=
  ObservationBoundary.HigherOrderRewritingSyntax.treePolicy

/-- Stable API shared-surrogate policy. -/
def shared_policy : RewritingPolicyClass :=
  ObservationBoundary.HigherOrderRewritingSyntax.sharedPolicy

/-- Stable API explicit-sharing policy. -/
def explicit_sharing_policy : RewritingPolicyClass :=
  ObservationBoundary.HigherOrderRewritingSyntax.explicitSharingPolicy

/-- Stable API beta-compatible status policy. -/
def beta_compatible_policy : RewritingPolicyClass :=
  ObservationBoundary.HigherOrderRewritingSyntax.betaCompatiblePolicy

/-- Stable API entrypoint for the explicit higher-order rewriting final catalog. -/
theorem rewriting_final_catalog : RewritingFinalCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.higher_order_rewriting_final_catalog

/-- Stable API projection for the transported restricted fragment. -/
theorem rewriting_restricted_fragment_transport
    (t : SharedTerm) :
    RewritingClosedFragment
      (ObservationBoundary.HigherOrderRewritingSyntax.embedBoundaryHOTerm
        (ObservationBoundary.HigherOrderSharingBoundary.embedSharedTerm t)) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_restricted_fragment_transport t

/-- Stable API projection for the transported no-sharing boundary. -/
theorem no_sharing_boundary_transport :
    NoSharingBoundaryStatus :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_no_sharing_boundary_transport

/-- Stable API projection for the shared-surrogate orienting counter. -/
theorem shared_policy_orients_step :
    RewritingOrientsStep shared_policy :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shared_policy_orients_step

/-- Stable API projection for the explicit-sharing orienting counter. -/
theorem explicit_sharing_policy_orients_step :
    RewritingOrientsStep explicit_sharing_policy :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_explicit_sharing_policy_orients_step

/-- Stable API transported shared-surrogate counterexample. -/
theorem shared_surrogate_counterexample
    (b s n : SharedTerm) :
    RewritingCounter shared_policy
      (ObservationBoundary.HigherOrderRewritingSyntax.embedBoundaryHOTerm
        (ObservationBoundary.HigherOrderSharingBoundary.embedSharedTerm
          (SharedTerm.shareApp s (SharedTerm.recur b s n)))) <
    RewritingCounter shared_policy
      (ObservationBoundary.HigherOrderRewritingSyntax.embedBoundaryHOTerm
        (ObservationBoundary.HigherOrderSharingBoundary.embedSharedTerm
          (SharedTerm.recur b s (SharedTerm.succ n)))) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shared_counterexample b s n

/-- Stable API explicit-sharing counterexample. -/
theorem explicit_sharing_counterexample
    (b s n : SharedTerm) :
    RewritingCounter explicit_sharing_policy
      (ObservationBoundary.HigherOrderRewritingSyntax.embedSharedTerm
        (SharedTerm.shareApp s (SharedTerm.recur b s n))) <
    RewritingCounter explicit_sharing_policy
      (ObservationBoundary.HigherOrderRewritingSyntax.embedSharedTerm
        (SharedTerm.recur b s (SharedTerm.succ n))) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_explicit_sharing_counterexample b s n

/-- Stable API projection for the capture/subfamily catalog. -/
theorem rewriting_capture_subfamily_catalog :
    RewritingCaptureSubfamilyCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_capture_subfamily_catalog

/-- Stable API projection for the executable classifier catalog. -/
theorem rewriting_decidable_classifier_catalog :
    RewritingDecidableClassifierCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_decidable_classifier_catalog

/-- Stable API projection for the executable capture-decision catalog. -/
theorem rewriting_capture_decidable_catalog :
    RewritingCaptureDecidableCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_capture_decidable_catalog

/-- Stable API projection for the finite higher-order policy audit catalog. -/
theorem rewriting_policy_audit_catalog :
    RewritingPolicyAuditCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_policy_audit_catalog

/-- Stable API projection for the typed full-capture boundary catalog. -/
theorem rewriting_full_capture_boundary_catalog :
    RewritingFullCaptureBoundaryCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_full_capture_boundary_catalog

/-- Stable API projection for the finite M2 closeout catalog. -/
theorem rewriting_closeout_catalog :
    RewritingCloseoutCatalog :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_closeout_catalog

/-- Stable API `isLam` classifier iff theorem. -/
theorem is_lam_classifier_eq_true_iff
    {t : RewritingTerm} :
    is_lam_classifier t = true ↔ ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.IsLam t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_isLam_classifier_eq_true_iff

/-- Stable API binder-free classifier iff theorem. -/
theorem binder_free_classifier_eq_true_iff
    {t : RewritingTerm} :
    binder_free_classifier t = true ↔ RewritingBinderFreeTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_binderFree_classifier_eq_true_iff

/-- Stable API share-free classifier iff theorem. -/
theorem share_free_classifier_eq_true_iff
    {t : RewritingTerm} :
    share_free_classifier t = true ↔ RewritingShareFreeTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shareFree_classifier_eq_true_iff

/-- Stable API beta-free classifier iff theorem. -/
theorem beta_free_classifier_eq_true_iff
    {t : RewritingTerm} :
    beta_free_classifier t = true ↔ RewritingBetaFreeTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_betaFree_classifier_eq_true_iff

/-- Stable API linear classifier iff theorem. -/
theorem linear_classifier_eq_true_iff
    {t : RewritingTerm} :
    linear_classifier t = true ↔ RewritingLinearTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_linear_classifier_eq_true_iff

/-- Stable API DAG/shared classifier iff theorem. -/
theorem dag_shared_classifier_eq_true_iff
    {t : RewritingTerm} :
    dag_shared_classifier t = true ↔ RewritingDAGSharedTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_dagShared_classifier_eq_true_iff

/-- Stable API binder-free context classifier iff theorem. -/
theorem binder_free_context_classifier_eq_true_iff
    {c : RewritingContext} :
    binder_free_context_classifier c = true ↔ RewritingBinderFreeContext c :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_binderFreeContext_classifier_eq_true_iff

/-- Stable API beta-free context classifier iff theorem. -/
theorem beta_free_context_classifier_eq_true_iff
    {c : RewritingContext} :
    beta_free_context_classifier c = true ↔ RewritingBetaFreeContext c :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_betaFreeContext_classifier_eq_true_iff

/-- Stable API beta-free classifier closure on the closed fragment. -/
theorem closed_fragment_implies_beta_free_classifier_true
    {t : RewritingTerm} :
    RewritingClosedFragment t → beta_free_classifier t = true :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_closedFragment_implies_betaFree_classifier_true

/-- Stable API binder-free classifier closure on the closed fragment. -/
theorem closed_fragment_implies_binder_free_classifier_true
    {t : RewritingTerm} :
    RewritingClosedFragment t → binder_free_classifier t = true :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_closedFragment_implies_binderFree_classifier_true

/-- Stable API linear classifier closure on share-free closed fragments. -/
theorem share_free_closed_fragment_implies_linear_classifier_true
    {t : RewritingTerm} :
    RewritingClosedFragment t → RewritingShareFreeTerm t → linear_classifier t = true :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shareFree_closedFragment_implies_linear_classifier_true

/-- Stable API DAG/shared classifier closure on embedded shared terms. -/
theorem embed_shared_term_implies_dag_shared_classifier_true
    (t : SharedTerm) :
    dag_shared_classifier (ObservationBoundary.HigherOrderRewritingSyntax.embedSharedTerm t) = true :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_embedSharedTerm_implies_dagShared_classifier_true t

/-- Stable API binder-free plug preservation from the context classifier. -/
theorem binder_free_context_classifier_true_implies_plug_preserves_binder_free
    {c : RewritingContext} {t : RewritingTerm} :
    binder_free_context_classifier c = true → RewritingBinderFreeTerm t →
      RewritingBinderFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_binderFreeContext_classifier_true_implies_plug_preserves_binderFree

/-- Stable API beta-free plug preservation from the context classifier. -/
theorem beta_free_context_classifier_true_implies_plug_preserves_beta_free
    {c : RewritingContext} {t : RewritingTerm} :
    beta_free_context_classifier c = true → RewritingBetaFreeTerm t →
      RewritingBetaFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_betaFreeContext_classifier_true_implies_plug_preserves_betaFree

/-- Stable API projection for beta-freeness of the old closed fragment. -/
theorem closed_fragment_beta_free
    {t : RewritingTerm} :
    RewritingClosedFragment t -> RewritingBetaFreeTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_closed_fragment_beta_free

/-- Stable API projection for binder-freeness of the old closed fragment. -/
theorem closed_fragment_binder_free
    {t : RewritingTerm} :
    RewritingClosedFragment t -> RewritingBinderFreeTerm t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_closed_fragment_binder_free

/-- Stable API projection for binder-free term closure under binder-free contexts. -/
theorem binder_free_context_term_closure
    {c : RewritingContext} {t : RewritingTerm} :
    RewritingBinderFreeContext c -> RewritingBinderFreeTerm t ->
      RewritingBinderFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_binder_free_term_context_closure

/-- Stable API projection for beta-free term closure under beta-free contexts. -/
theorem beta_free_context_term_closure
    {c : RewritingContext} {t : RewritingTerm} :
    RewritingBetaFreeContext c -> RewritingBetaFreeTerm t ->
      RewritingBetaFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_free_term_context_closure

/-- Stable API projection for the old-boundary embedding theorem on share-free fragments. -/
theorem share_free_fragment_old_boundary_embedding
    {t : RewritingTerm} :
    RewritingClosedFragment t -> RewritingShareFreeTerm t ->
      RewritingShareFreeBoundaryEmbedding t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_share_free_fragment_old_boundary_embedding

/-- Stable API projection for the packaged beta counterexample. -/
theorem beta_counterexample_package :
    RewritingBetaCounterexamplePackage :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_counterexample_package

/-- Stable API projection for the exact capture-side freshness obligation. -/
theorem capture_safe_freshness
    {name binderName : Nat} {arg body : RewritingTerm} :
    RewritingCaptureSafeSubstitutionObligation name binderName arg body ->
      RewritingFreshFor binderName arg :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_capture_safe_freshness

/-- Stable API projection for binder-free substitution closure under the exact capture obligation. -/
theorem capture_safe_binder_free_closure
    {name binderName : Nat} {arg body : RewritingTerm} :
    RewritingCaptureSafeSubstitutionObligation name binderName arg body ->
      RewritingBinderFreeTerm (ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute name arg body) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_capture_safe_binder_free_closure

/-- Stable API projection for share-free substitution closure under the exact capture obligation. -/
theorem capture_safe_share_free_closure
    {name binderName : Nat} {arg body : RewritingTerm} :
    RewritingCaptureSafeSubstitutionObligation name binderName arg body ->
      RewritingShareFreeTerm (ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute name arg body) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_capture_safe_share_free_closure

/-- Stable API theorem for descent under a binder from the exact capture obligation. -/
theorem capture_safe_under_binder
    {name binderName : Nat} {arg body : RewritingTerm} :
    RewritingCaptureSafeSubstitutionObligation name binderName arg body ->
      ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute name arg
        (ObservationBoundary.HigherOrderRewritingSyntax.HOTerm.lam binderName body) =
      ObservationBoundary.HigherOrderRewritingSyntax.HOTerm.lam binderName
        (ObservationBoundary.HigherOrderRewritingBetaBinder.binderAwareSubstitute name arg body) :=
  ObservationBoundary.HigherOrderRewritingCaptureSubfamilies.captureSafeSubstitutionObligation_under_binder

/-- Stable API projection for the tree/binder-free branch split. -/
theorem tree_binder_free_branch
    {t : RewritingTerm} :
    RewritingClosedFragment t -> RewritingShareFreeTerm t ->
      RewritingLinearTerm t /\ RewritingShareFreeBoundaryEmbedding t :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_tree_binder_free_branch

/-- Stable API projection for the shared/DAG branch split. -/
theorem shared_dag_branch
    (t : SharedTerm) :
    RewritingDAGSharedTerm (ObservationBoundary.HigherOrderRewritingSyntax.embedSharedTerm t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shared_dag_branch t

/-- Stable API projection for the explicit-sharing branch split. -/
theorem explicit_sharing_branch :
    ExplicitSharingHigherOrder explicit_sharing_policy :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_explicit_sharing_branch

/-- Stable API projection for the beta-compatible branch split. -/
theorem beta_compatible_branch :
    BetaCompatibleHigherOrderStatus beta_compatible_policy :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_compatible_branch

/-- Stable API projection for binder-free closure under the exact context-safe obligation. -/
theorem context_safe_binder_free_closure
    {c : RewritingContext} {t : RewritingTerm} :
    RewritingContextSafeSubstitutionObligation c t ->
      RewritingBinderFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_context_safe_binder_free_closure

/-- Stable API projection for beta-free closure under the exact context-safe obligation. -/
theorem context_safe_beta_free_closure
    {c : RewritingContext} {t : RewritingTerm} :
    RewritingContextSafeSubstitutionObligation c t ->
      RewritingBetaFreeTerm (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_context_safe_beta_free_closure

/-- Stable API projection for the proved full-capture counterexample boundary. -/
theorem full_capture_semantics_exact_boundary :
    RewritingFullCaptureSemanticsStatus :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_full_capture_semantics_exact_boundary

/-- Stable API projection for the exact policy-subfamily split. -/
theorem rewriting_policy_subfamilies :
    RewritingPolicySubfamilies :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_policy_subfamilies

/-- Stable API tree higher-order subfamily status. -/
theorem tree_subfamily : TreeHigherOrder tree_policy :=
  rewriting_policy_subfamilies.treeSubfamily

/-- Stable API shared higher-order subfamily status. -/
theorem shared_subfamily : SharedHigherOrder shared_policy :=
  rewriting_policy_subfamilies.sharedSubfamily

/-- Stable API explicit-sharing higher-order subfamily status. -/
theorem explicit_sharing_subfamily :
    ExplicitSharingHigherOrder explicit_sharing_policy :=
  rewriting_policy_subfamilies.explicitSharingSubfamily

/-- Stable API sharing-aware status for the shared-surrogate policy. -/
theorem shared_sharing_aware_status :
    SharingAwareHigherOrder shared_policy :=
  rewriting_policy_subfamilies.sharedSharingAware

/-- Stable API sharing-aware status for the explicit-sharing policy. -/
theorem explicit_sharing_aware_status :
    SharingAwareHigherOrder explicit_sharing_policy :=
  rewriting_policy_subfamilies.explicitSharingAware

/-- Stable API typed substitution-closed status for the tree policy. -/
theorem tree_substitution_closed_status :
    SubstitutionClosedStatus tree_policy :=
  rewriting_policy_subfamilies.treeSubstitutionClosed

/-- Stable API typed substitution-closed status for the shared policy. -/
theorem shared_substitution_closed_status :
    SubstitutionClosedStatus shared_policy :=
  rewriting_policy_subfamilies.sharedSubstitutionClosed

/-- Stable API typed substitution-closed status for the explicit-sharing policy. -/
theorem explicit_sharing_substitution_closed_status :
    SubstitutionClosedStatus explicit_sharing_policy :=
  rewriting_policy_subfamilies.explicitSubstitutionClosed

/-- Stable API beta-compatible higher-order status. -/
theorem beta_compatible_status :
    BetaCompatibleHigherOrderStatus beta_compatible_policy :=
  rewriting_policy_subfamilies.betaCompatibleStatus

/-- Stable API binder-aware higher-order status. -/
theorem binder_status : BinderAwareStatus beta_compatible_policy :=
  rewriting_policy_subfamilies.binderStatus

/-- Stable API typed context-closed status for the tree policy. -/
theorem tree_context_closed_status :
    ContextClosedStatus tree_policy :=
  rewriting_policy_subfamilies.treeContextClosed

/-- Stable API typed context-closed status for the shared policy. -/
theorem shared_context_closed_status :
    ContextClosedStatus shared_policy :=
  rewriting_policy_subfamilies.sharedContextClosed

/-- Stable API typed context-closed status for the explicit-sharing policy. -/
theorem explicit_sharing_context_closed_status :
    ContextClosedStatus explicit_sharing_policy :=
  rewriting_policy_subfamilies.explicitContextClosed

/-- Stable API typed context-closed status for the beta-compatible policy. -/
theorem beta_compatible_context_closed_status :
    ContextClosedStatus beta_compatible_policy :=
  rewriting_policy_subfamilies.betaCompatibleContextClosed

/-- Stable API blocker against an unqualified full higher-order rewriting lift. -/
theorem unqualified_rewriting_lift_blocker :
    ¬ UnqualifiedRewritingLiftClaim :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_unqualified_lift_blocker

/-- Stable API tree-policy binder-free substitution closure. -/
theorem tree_binder_free_substitution_closed
    {name : Nat} {replacement t : RewritingTerm} :
    RewritingClosedFragment t →
      RewritingClosedFragment
        (ObservationBoundary.HigherOrderRewritingBetaBinder.binderFreeSubstitute name replacement t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_tree_binder_free_substitution_closed

/-- Stable API shared-policy binder-free substitution closure. -/
theorem shared_binder_free_substitution_closed
    {name : Nat} {replacement t : RewritingTerm} :
    RewritingClosedFragment t →
      RewritingClosedFragment
        (ObservationBoundary.HigherOrderRewritingBetaBinder.binderFreeSubstitute name replacement t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shared_binder_free_substitution_closed

/-- Stable API explicit-sharing binder-free substitution closure. -/
theorem explicit_sharing_binder_free_substitution_closed
    {name : Nat} {replacement t : RewritingTerm} :
    RewritingClosedFragment t →
      RewritingClosedFragment
        (ObservationBoundary.HigherOrderRewritingBetaBinder.binderFreeSubstitute name replacement t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_explicit_sharing_binder_free_substitution_closed

/-- Stable API tree-policy binder-free context closure. -/
theorem tree_binder_free_context_closed
    {c : RewritingContext} : RewritingBinderFreeContext c → ∀ {t : RewritingTerm},
      RewritingClosedFragment t → RewritingClosedFragment (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_tree_binder_free_context_closed

/-- Stable API shared-policy binder-free context closure. -/
theorem shared_binder_free_context_closed
    {c : RewritingContext} : RewritingBinderFreeContext c → ∀ {t : RewritingTerm},
      RewritingClosedFragment t → RewritingClosedFragment (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_shared_binder_free_context_closed

/-- Stable API explicit-sharing binder-free context closure. -/
theorem explicit_sharing_binder_free_context_closed
    {c : RewritingContext} : RewritingBinderFreeContext c → ∀ {t : RewritingTerm},
      RewritingClosedFragment t → RewritingClosedFragment (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug c t) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_explicit_sharing_binder_free_context_closed

/-- Stable API beta-step transport into the beta-compatible rewrite branch. -/
theorem beta_step_transport
    {a b : RewritingTerm} :
    RewritingBetaStep a b → RewritingStep beta_compatible_policy a b :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_step_transport

/-- Stable API contextual beta-step closure. -/
theorem beta_step_contextual_closure
    {a b : RewritingTerm} :
    RewritingBetaStep a b → ∀ context : RewritingContext,
      RewritingContextualBetaStep (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug context a)
        (ObservationBoundary.HigherOrderRewritingSyntax.Context.plug context b) :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_contextual_closure

/-- Stable API named binder-aware freshness obligation. -/
theorem binder_aware_freshness_obligation
    {name binderName : Nat} {arg body : RewritingTerm} :
    RewritingBinderAwareSubstitutionObligation name binderName arg body →
      RewritingFreshFor binderName arg :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_binder_aware_freshness_obligation

/-- Stable API concrete beta counterexample. -/
theorem beta_compatible_counterexample :
    ∃ a b : RewritingTerm,
      RewritingBetaStep a b ∧
        ¬ RewritingCounter beta_compatible_policy b < RewritingCounter beta_compatible_policy a :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_compatible_counterexample

/-- Stable API blocker showing that the current policy counter does not orient every beta step. -/
theorem beta_compatible_beta_step_blocker :
    ¬ RewritingBetaStepOrientsCounter beta_compatible_policy :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_beta_compatible_not_oriented

/-- Stable API clean split of the current policy branches after the beta/binder extension. -/
theorem beta_binder_branch_split :
    RewritingPolicyBranchSplit :=
  ObservationBoundary.HigherOrderRewritingFinalCatalog.final_catalog_projects_policy_branch_split

end ObservationBoundary.HigherOrderSharingBoundaryAPI
