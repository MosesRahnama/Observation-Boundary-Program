import ObservationBoundary.Meta.LCELStructuralIdentity

namespace LCELDpInstanceReach

open ObservationBoundary
open ObservationBoundary.LCELDpInstance

example : True := by
  have := dpEmitterFormalExternalClassicalComparison_supported
  trivial

example : True := by
  have := dpEmitterFormalExternalClassicalComparison_semanticSupported
  trivial

example : True := by
  have := dpEmitterFormalExternalClassicalComparison_transferSupported
  trivial

example : True := by
  have := dpEmitterLCELInstance_realizesSchema
  trivial

example : True := by
  have := dpEmitter_semanticBaseLayerSupport
  trivial

example : True := by
  have := dpEmitter_semanticLicenseTransferSupport
  trivial

example : True := by
  have := dpEmitter_semanticReimportTransferSupport
  trivial

example : True := by
  have := dpEmitterLCELReversibilityAsymmetry
  trivial

example : True := by
  have := dpEmitterLCELBoundaryFactorization
  trivial

example :
    dpEmitterLCELInstance.externalLicenseObject.licensedSentence
        dpEmitterLCELInstance.externalLicenseObject.designated
      = dpEmitterLCELInstance.comparison.reflectionContent.blockedSentence :=
  dpEmitterLCELInstance.externalLicenseObject.designated_sentence_eq_blocked

example :
    dpEmitterLCELInstance.comparison.reimportContent.certifies
        (dpEmitterLCELInstance.reimportClassObject.admission
          dpEmitterLCELInstance.reimportClassObject.designated)
        (dpEmitterLCELInstance.reimportClassObject.importedSentence
          dpEmitterLCELInstance.reimportClassObject.designated) :=
  dpEmitterLCELInstance.reimportClassObject.designated_certifies

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelComparisonWitness
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelSemanticComparisonWitness
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelSupportComparisonWitness
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_to_dpEmitter_lcelReversibilityAsymmetryFromSupport_via_semanticComparison
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.dpEmitter_to_godel_lcelReversibilityAsymmetryFromSupport_via_semanticComparison
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_to_dpEmitter_lcelBoundaryFactorizationFromSupport_via_semanticComparison
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.dpEmitter_to_godel_lcelBoundaryFactorizationFromSupport_via_semanticComparison
  trivial

example : True := by
  have := ObservationBoundary.LCELStructuralIdentity.godel_dp_lcel_structural_identity
  trivial

end LCELDpInstanceReach

-- Axiom reports of the declarations exercised above
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterFormalExternalClassicalComparison_supported
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterFormalExternalClassicalComparison_semanticSupported
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterFormalExternalClassicalComparison_transferSupported
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterLCELInstance_realizesSchema
#print axioms ObservationBoundary.LCELDpInstance.dpEmitter_semanticBaseLayerSupport
#print axioms ObservationBoundary.LCELDpInstance.dpEmitter_semanticLicenseTransferSupport
#print axioms ObservationBoundary.LCELDpInstance.dpEmitter_semanticReimportTransferSupport
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterLCELReversibilityAsymmetry
#print axioms ObservationBoundary.LCELDpInstance.dpEmitterLCELBoundaryFactorization
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelComparisonWitness
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelSemanticComparisonWitness
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_dpEmitter_lcelSupportComparisonWitness
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_to_dpEmitter_lcelReversibilityAsymmetryFromSupport_via_semanticComparison
#print axioms ObservationBoundary.LCELStructuralIdentity.dpEmitter_to_godel_lcelReversibilityAsymmetryFromSupport_via_semanticComparison
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_to_dpEmitter_lcelBoundaryFactorizationFromSupport_via_semanticComparison
#print axioms ObservationBoundary.LCELStructuralIdentity.dpEmitter_to_godel_lcelBoundaryFactorizationFromSupport_via_semanticComparison
#print axioms ObservationBoundary.LCELStructuralIdentity.godel_dp_lcel_structural_identity
