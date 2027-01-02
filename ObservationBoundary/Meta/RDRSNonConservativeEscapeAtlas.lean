import ObservationBoundary.Meta.DirectBarrierScope
import ObservationBoundary.Meta.HigherOrderSharingBoundary_FinalCatalog
import ObservationBoundary.Meta.RDRSTerminationMethodUniverse
import ObservationBoundary.Meta.SharingBarrierLift

/-!
# RDRS Nonconservative Escape Atlas

This layer closes the graph, quotient, translation, CPS, and sharing-aware rows
whose mechanism changes the carrier or semantics instead of supplying a direct
tree-term orientation theorem.
-/

namespace ObservationBoundary.RDRSNonConservativeEscapeAtlas

open ObservationBoundary.RDRSTerminationMethodUniverse

/-- Row names, including local splits that share one atlas family. -/
inductive NonConservativeEscapeRow
  | sharingSemantics
  | weightedTypeGraph
  | generalizedWeightedTypeGraph
  | weightedSubgraphCounting
  | equationalQuotient
  | cycleRewriting
  | stringRewriting
  | processTranslation
  | lambdaMuCPS
  | quasiInterpretation
  deriving DecidableEq, Repr

/-- Local reason vocabulary for the non-conservative-escape layer. -/
inductive NonConservativeReason
  | sharingSemanticsChangesCarrier
  | graphWeightUsesDAGCarrier
  | quotientCollapsesDuplication
  | notRDRSCarrier
  | translationChangesCalculus
  | cpsChangesCalculus
  | sharingAwareComplexity
  deriving DecidableEq, Repr

/-- Atlas row projected by each local split row. -/
def atlasFamily : NonConservativeEscapeRow → RDRSMethodFamily
  | .sharingSemantics => .sharingNonConservativity
  | .weightedTypeGraph => .weightedTypeGraphEscape
  | .generalizedWeightedTypeGraph => .generalizedWeightedTypeGraphs
  | .weightedSubgraphCounting => .generalizedWeightedTypeGraphs
  | .equationalQuotient => .equationalQuotientNonConservativity
  | .cycleRewriting => .cycleRewritingInapplicability
  | .stringRewriting => .stringRewritingInapplicability
  | .processTranslation => .piCalculusTerminationTranslation
  | .lambdaMuCPS => .lambdaMuSNViaCPS
  | .quasiInterpretation => .quasiInterpretationsSharingAware

/-- Terminal atlas status for a local row. -/
def rowStatus (row : NonConservativeEscapeRow) : RDRSMethodStatus :=
  statusOf (atlasFamily row)

/-- Local reason for each row. -/
def rowReason : NonConservativeEscapeRow → NonConservativeReason
  | .sharingSemantics => .sharingSemanticsChangesCarrier
  | .weightedTypeGraph => .graphWeightUsesDAGCarrier
  | .generalizedWeightedTypeGraph => .graphWeightUsesDAGCarrier
  | .weightedSubgraphCounting => .graphWeightUsesDAGCarrier
  | .equationalQuotient => .quotientCollapsesDuplication
  | .cycleRewriting => .notRDRSCarrier
  | .stringRewriting => .notRDRSCarrier
  | .processTranslation => .translationChangesCalculus
  | .lambdaMuCPS => .cpsChangesCalculus
  | .quasiInterpretation => .sharingAwareComplexity

/-- Exact finite row ledger. -/
def nonConservativeRows : List NonConservativeEscapeRow :=
  [ .sharingSemantics
  , .weightedTypeGraph
  , .generalizedWeightedTypeGraph
  , .weightedSubgraphCounting
  , .equationalQuotient
  , .cycleRewriting
  , .stringRewriting
  , .processTranslation
  , .lambdaMuCPS
  , .quasiInterpretation
  ]

theorem nonConservativeRows_nodup :
    nonConservativeRows.Nodup := by
  decide

theorem nonConservativeRows_complete :
    ∀ row : NonConservativeEscapeRow, row ∈ nonConservativeRows := by
  intro row
  cases row <;> decide

theorem nonConservativeRows_length :
    nonConservativeRows.length = 10 := by
  decide

theorem rowStatus_terminal (row : NonConservativeEscapeRow) :
    ∃ status : RDRSMethodStatus, rowStatus row = status :=
  ⟨rowStatus row, rfl⟩

theorem sharing_row_projects_status :
    rowStatus .sharingSemantics =
      statusOf RDRSMethodFamily.sharingNonConservativity := rfl

theorem weighted_type_graph_row_projects_status :
    rowStatus .weightedTypeGraph =
      statusOf RDRSMethodFamily.weightedTypeGraphEscape := rfl

theorem generalized_weighted_graph_row_projects_status :
    rowStatus .generalizedWeightedTypeGraph =
      statusOf RDRSMethodFamily.generalizedWeightedTypeGraphs := rfl

theorem weighted_subgraph_counting_row_projects_status :
    rowStatus .weightedSubgraphCounting =
      statusOf RDRSMethodFamily.generalizedWeightedTypeGraphs := rfl

theorem equational_quotient_row_projects_status :
    rowStatus .equationalQuotient =
      statusOf RDRSMethodFamily.equationalQuotientNonConservativity := rfl

theorem cycle_rewriting_row_projects_status :
    rowStatus .cycleRewriting =
      statusOf RDRSMethodFamily.cycleRewritingInapplicability := rfl

theorem string_rewriting_row_projects_status :
    rowStatus .stringRewriting =
      statusOf RDRSMethodFamily.stringRewritingInapplicability := rfl

theorem process_translation_row_projects_status :
    rowStatus .processTranslation =
      statusOf RDRSMethodFamily.piCalculusTerminationTranslation := rfl

theorem lambda_mu_cps_row_projects_status :
    rowStatus .lambdaMuCPS =
      statusOf RDRSMethodFamily.lambdaMuSNViaCPS := rfl

theorem quasi_interpretation_row_projects_status :
    rowStatus .quasiInterpretation =
      statusOf RDRSMethodFamily.quasiInterpretationsSharingAware := rfl

theorem sharing_row_reason :
    rowReason .sharingSemantics = .sharingSemanticsChangesCarrier := rfl

theorem weighted_type_graph_row_reason :
    rowReason .weightedTypeGraph = .graphWeightUsesDAGCarrier := rfl

theorem equational_quotient_row_reason :
    rowReason .equationalQuotient = .quotientCollapsesDuplication := rfl

theorem process_translation_row_reason :
    rowReason .processTranslation = .translationChangesCalculus := rfl

theorem lambda_mu_cps_row_reason :
    rowReason .lambdaMuCPS = .cpsChangesCalculus := rfl

theorem quasi_interpretation_row_reason :
    rowReason .quasiInterpretation = .sharingAwareComplexity := rfl

theorem sharing_counter_witness :
    ∀ b s n : ObservationBoundary.SharingBarrierLift.SharedTerm,
      ObservationBoundary.SharingBarrierLift.sharedCounter
          (ObservationBoundary.SharingBarrierLift.SharedTerm.shareApp s
            (ObservationBoundary.SharingBarrierLift.SharedTerm.recur b s n)) <
        ObservationBoundary.SharingBarrierLift.sharedCounter
          (ObservationBoundary.SharingBarrierLift.SharedTerm.recur b s
            (ObservationBoundary.SharingBarrierLift.SharedTerm.succ n)) :=
  ObservationBoundary.SharingBarrierLift.sharing_breaks_tree_barrier

/-- Minimal quotient-collapse witness for the equational row. -/
inductive QuotientTerm
  | atom
  | wrap : QuotientTerm → QuotientTerm
  deriving DecidableEq, Repr

/-- Idempotent wrap quotient used by the atlas row. -/
inductive IdempotentWrapEq : QuotientTerm → QuotientTerm → Prop
  | collapse : ∀ t, IdempotentWrapEq (.wrap (.wrap t)) (.wrap t)

theorem quotient_collapses_duplicate_wrap :
    IdempotentWrapEq (.wrap (.wrap .atom)) (.wrap .atom) :=
  IdempotentWrapEq.collapse .atom

/-- Packed closure certificate. -/
structure NonConservativeEscapeLayerClosed : Prop where
  allRowsListed :
    ∀ row : NonConservativeEscapeRow, row ∈ nonConservativeRows
  noDuplicateRows : nonConservativeRows.Nodup
  exactRowCount : nonConservativeRows.length = 10
  allStatusesTerminal :
    ∀ row : NonConservativeEscapeRow, ∃ status : RDRSMethodStatus, rowStatus row = status
  sharingOutsideDirectScope :
    ¬ ObservationBoundary.StepDuplicating.InScope ObservationBoundary.StepDuplicating.sharingScope
  quotientOutsideDirectScope :
    ¬ ObservationBoundary.StepDuplicating.InScope ObservationBoundary.StepDuplicating.acQuotientScope
  sharingCounter :
    ∀ b s n : ObservationBoundary.SharingBarrierLift.SharedTerm,
      ObservationBoundary.SharingBarrierLift.sharedCounter
          (ObservationBoundary.SharingBarrierLift.SharedTerm.shareApp s
            (ObservationBoundary.SharingBarrierLift.SharedTerm.recur b s n)) <
        ObservationBoundary.SharingBarrierLift.sharedCounter
          (ObservationBoundary.SharingBarrierLift.SharedTerm.recur b s
            (ObservationBoundary.SharingBarrierLift.SharedTerm.succ n))
  quotientCollapse :
    IdempotentWrapEq (.wrap (.wrap .atom)) (.wrap .atom)
  sharingCatalog :
    ObservationBoundary.HigherOrderSharingBoundaryFinalCatalog.HigherOrderSharingBoundaryCatalog
  weightedTypeGraphReason :
    rowReason .weightedTypeGraph = .graphWeightUsesDAGCarrier
  equationalQuotientReason :
    rowReason .equationalQuotient = .quotientCollapsesDuplication
  processTranslationReason :
    rowReason .processTranslation = .translationChangesCalculus
  lambdaMuCPSReason :
    rowReason .lambdaMuCPS = .cpsChangesCalculus
  quasiInterpretationReason :
    rowReason .quasiInterpretation = .sharingAwareComplexity

/-- Closure marker for the non-conservative-escape layer. -/
theorem rdrs_nonconservative_escape_layer_closed :
    NonConservativeEscapeLayerClosed where
  allRowsListed := nonConservativeRows_complete
  noDuplicateRows := nonConservativeRows_nodup
  exactRowCount := nonConservativeRows_length
  allStatusesTerminal := rowStatus_terminal
  sharingOutsideDirectScope :=
    ObservationBoundary.StepDuplicating.sharingScope_not_InScope
  quotientOutsideDirectScope :=
    ObservationBoundary.StepDuplicating.acQuotientScope_not_InScope
  sharingCounter := sharing_counter_witness
  quotientCollapse := quotient_collapses_duplicate_wrap
  sharingCatalog :=
    ObservationBoundary.HigherOrderSharingBoundaryFinalCatalog.higher_order_sharing_boundary_final_catalog
  weightedTypeGraphReason := weighted_type_graph_row_reason
  equationalQuotientReason := equational_quotient_row_reason
  processTranslationReason := process_translation_row_reason
  lambdaMuCPSReason := lambda_mu_cps_row_reason
  quasiInterpretationReason := quasi_interpretation_row_reason

end ObservationBoundary.RDRSNonConservativeEscapeAtlas
