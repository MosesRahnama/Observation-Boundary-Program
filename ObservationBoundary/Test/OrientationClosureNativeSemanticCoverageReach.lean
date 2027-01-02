import ObservationBoundary.Meta.RDRSCoverageEvidenceLedger

/-!
# ORIENTATION native-semantic closure check

Declaration and axiom check for the 60-row complement and the 76/0
native-semantic evidence layer.
-/

set_option autoImplicit false

#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.MissingNativeRowClaim
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.MissingNativeRowClaim
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeEvidence
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeEvidence
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacyNativeRows
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacyNativeRows
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_count
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_count
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacyNativeRows_count
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacyNativeRows_count
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_nodup
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_nodup
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_have_evidence
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_have_evidence
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacy_rows_not_in_missingNativeRows
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.legacy_rows_not_in_missingNativeRows
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.MissingNativeCoverageClosed
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.MissingNativeCoverageClosed
#check @ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missing_native_coverage_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missing_native_coverage_closed

#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI1Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI1Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori1_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori1_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI2Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI2Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori2_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori2_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI3Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI3Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori3_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori3_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI4Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI4Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori4_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori4_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI5Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI5Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori5_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori5_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI6Closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ORI6Closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori6_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.ori6_closed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.OrientationResearchPackagesClosed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.OrientationResearchPackagesClosed
#check @ObservationBoundary.Methods.OrientationClosure.ResearchPackages.orientation_research_packages_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.ResearchPackages.orientation_research_packages_closed

#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeRowClaim
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeRowClaim
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.legacyNativeRows_eq_theoremBackedRows
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.legacyNativeRows_eq_theoremBackedRows
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeRowClaim_closed
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeRowClaim_closed
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeMethodEvidence
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeMethodEvidence
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeMethodEvidence
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeMethodEvidence
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows_count
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows_count
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows_count
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows_count
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.native_split_total
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.native_split_total
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.every_native_row_has_evidence
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.every_native_row_has_evidence
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.native_rows_exactly_allMethodFamilies
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.native_rows_exactly_allMethodFamilies
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeCoverageEvidenceLedgerClosed
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeCoverageEvidenceLedgerClosed
#check @ObservationBoundary.RDRSCoverageLedger.Evidence.Native.rdrs_native_coverage_evidence_ledger_closed
#print axioms ObservationBoundary.RDRSCoverageLedger.Evidence.Native.rdrs_native_coverage_evidence_ledger_closed

#check @ObservationBoundary.Methods.OrderedMatrixInterpretationRows.rational_real_matrix_exact_row
#print axioms ObservationBoundary.Methods.OrderedMatrixInterpretationRows.rational_real_matrix_exact_row
#check @ObservationBoundary.Methods.OrderedMatrixInterpretationRows.fractionalMatrixMethod_entry_not_nat
#print axioms ObservationBoundary.Methods.OrderedMatrixInterpretationRows.fractionalMatrixMethod_entry_not_nat

example :
    ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows.length = 60 :=
  ObservationBoundary.Methods.OrientationClosure.NativeSemanticCoverage.missingNativeRows_count

example :
    ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows.length = 76 ∧
      ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows.length = 0 :=
  ⟨ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeTheoremBackedRows_count,
    ObservationBoundary.RDRSCoverageLedger.Evidence.Native.nativeCuratedRows_count⟩

example (f : ObservationBoundary.RDRSTerminationMethodUniverse.RDRSMethodFamily) :
    Nonempty (ObservationBoundary.RDRSCoverageLedger.Evidence.Native.NativeMethodEvidence f) :=
  ObservationBoundary.RDRSCoverageLedger.Evidence.Native.every_native_row_has_evidence f
