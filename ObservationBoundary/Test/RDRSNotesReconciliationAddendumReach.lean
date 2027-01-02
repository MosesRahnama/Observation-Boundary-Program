import ObservationBoundary.Meta.RDRSNotesReconciliationAddendum

#check ObservationBoundary.RDRSNotesReconciliationAddendum.NotesReconciliationClosed
#check ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_length
#check ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_nodup
#check ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_complete
#check ObservationBoundary.RDRSNotesReconciliationAddendum.notesStatus_total
#check ObservationBoundary.RDRSNotesReconciliationAddendum.rdrs_notes_reconciliation_addendum_closed
#check ObservationBoundary.RDRSNotesReconciliationAddendum.rdrs_notes_reconciliation_addendum_closed_anchor

/-! ## Typed substrate carriers replacing the four `True` sentinels -/

section TypedSubstrateCarriers

open ObservationBoundary.RDRSNotesReconciliationAddendum

#check SignatureTransformationCarrier
#check uncurryingSignatureTransformation
#check signatureTransformationClosed
#check signatureTransformationClosed_intro
#check signatureTransformation_is_not_identity

#check ProbabilisticSubstrateCarrier
#check fairCoinProbabilisticSubstrate
#check probabilisticASTMethodsClosed
#check probabilisticASTMethodsClosed_intro
#check probabilisticSubstrate_has_two_positive_branches

#check UnionSubstrateCarrier
#check twoComponentUnionSubstrate
#check modularHierarchicalCommutativeUnionClosed
#check modularHierarchicalCommutativeUnionClosed_intro
#check unionSubstrate_has_second_component_rule

#check ComplexityOnlyCarrier
#check constantComplexityOnlyCarrier
#check complexityDependencyTupleClosed
#check complexityDependencyTupleClosed_intro
#check complexityOnly_has_no_strict_orientation

#print axioms uncurryingSignatureTransformation
#print axioms SignatureTransformationCarrier
#print axioms signatureTransformationClosed
#print axioms signatureTransformationClosed_intro
#print axioms signatureTransformation_is_not_identity
#print axioms fairCoinProbabilisticSubstrate
#print axioms ProbabilisticSubstrateCarrier
#print axioms probabilisticASTMethodsClosed
#print axioms probabilisticASTMethodsClosed_intro
#print axioms probabilisticSubstrate_has_two_positive_branches
#print axioms twoComponentUnionSubstrate
#print axioms UnionSubstrateCarrier
#print axioms modularHierarchicalCommutativeUnionClosed
#print axioms modularHierarchicalCommutativeUnionClosed_intro
#print axioms unionSubstrate_has_second_component_rule
#print axioms constantComplexityOnlyCarrier
#print axioms ComplexityOnlyCarrier
#print axioms complexityDependencyTupleClosed
#print axioms complexityDependencyTupleClosed_intro
#print axioms complexityOnly_has_no_strict_orientation

end TypedSubstrateCarriers

/-! ## Reachability and axiom parity completion:
every checked anchor above carries a paired axiom query. -/

#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.NotesReconciliationClosed
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_complete
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_length
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.notesReconciliationRows_nodup
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.notesStatus_total
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.rdrs_notes_reconciliation_addendum_closed
#print axioms ObservationBoundary.RDRSNotesReconciliationAddendum.rdrs_notes_reconciliation_addendum_closed_anchor
