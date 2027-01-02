import ObservationBoundary.Meta.FBI_GenericAdequacy
import ObservationBoundary.Meta.FBI_AdequacyBoundary

namespace FBIGenericAdequacyReach

open ObservationBoundary
open ObservationBoundary.FBIGenericAdequacy
open ObservationBoundary.FBIAdequacyBoundary

#check FBIAdmissibleComparisonWitness
#check fbi_admissible_comparison_witness
#check FBIGenericForwardAdequacyClass
#check FBIGenericBackwardAdequacyClass
#check fbi_no_outside_catalog_method
#check fbi_generic_forward_adequacy_universal_unconditional
#check fbi_generic_backward_adequacy_universal_unconditional
#check fbi_generic_adequacy_universal_unconditional
#check ObservationBoundary.FBIAdequacyBoundary.fbi_no_outside_catalog_method
#check ObservationBoundary.FBIAdequacyBoundary.fbi_generic_forward_adequacy_universal_unconditional
#check ObservationBoundary.FBIAdequacyBoundary.fbi_generic_backward_adequacy_universal_unconditional
#check ObservationBoundary.FBIAdequacyBoundary.fbi_generic_adequacy_universal_unconditional

example : FBIAdmissibleComparisonWitness directForwardFBIMethod.comparisonWitness := by
  exact fbi_admissible_comparison_witness _

example : ObservationBoundary.FBIGenericAdequacy.FBIGenericForwardAdequacyClass directForwardFBIMethod := by
  exact ⟨rfl, fbi_admissible_comparison_witness _⟩

example : ObservationBoundary.FBIGenericAdequacy.FBIGenericBackwardAdequacyClass importedWholeFBIMethod := by
  exact ⟨rfl, fbi_admissible_comparison_witness _⟩

example : ObservationBoundary.FBIGenericAdequacy.FBIFinalCoverage directForwardFBIMethod := by
  exact (ObservationBoundary.FBIGenericAdequacy.fbi_forward_directional_coverage
    directForwardFBIMethod rfl).2.2

example : ObservationBoundary.FBIGenericAdequacy.FBIFinalCoverage importedWholeFBIMethod := by
  exact (ObservationBoundary.FBIGenericAdequacy.fbi_backward_directional_coverage
    importedWholeFBIMethod rfl).2.2

example : directForwardFBIMethod.successSemantics.closureStatus ∈ ObservationBoundary.FBIClassification.fbiClosureStatuses := by
  exact (ObservationBoundary.FBIGenericAdequacy.fbi_no_outside_catalog_method directForwardFBIMethod).1

example : ObservationBoundary.FBIAdequacyBoundary.FBIFinalCoverage directForwardFBIMethod := by
  exact (ObservationBoundary.FBIGenericAdequacy.fbi_directional_coverage
    .forward directForwardFBIMethod
      (by
        simp [directForwardFBIMethod, FBIMethod.matchesDirection,
          FBIInstantiation.matchesDirection, FBIInstantiation.directions])).2

example : ObservationBoundary.FBIAdequacyBoundary.FBIFinalCoverage transformedCallFBIMethod := by
  exact (ObservationBoundary.FBIGenericAdequacy.fbi_directional_coverage
    .backward transformedCallFBIMethod
      (by
        simp [transformedCallFBIMethod, FBIMethod.matchesDirection,
          FBIInstantiation.matchesDirection, FBIInstantiation.directions])).2

/-! ## Direction-indexed coverage: new public anchors -/

#check fbi_forward_directional_coverage
#check fbi_backward_directional_coverage
#check fbi_directional_coverage
#check fbi_directional_row_classified

#print axioms fbi_forward_directional_coverage
#print axioms fbi_backward_directional_coverage
#print axioms fbi_directional_coverage
#print axioms fbi_directional_row_classified

/-- The direction-indexed forward theorem consumes its premise on the direct fixture. -/
example :
    (ObservationBoundary.FBIClassification.fbiDirectionalRow directForwardFBIMethod).1 =
        FBIInstantiation.forwardOnly ∧
      FBIDirection.forward ∈
        (ObservationBoundary.FBIClassification.fbiDirectionalRow directForwardFBIMethod).1.directions ∧
      ObservationBoundary.FBIGenericAdequacy.FBIFinalCoverage directForwardFBIMethod :=
  fbi_forward_directional_coverage directForwardFBIMethod rfl

end FBIGenericAdequacyReach

/-! ## Axiom footprints for the anchors above. -/

section LasotParityCompletion
open FBIGenericAdequacyReach
open ObservationBoundary
open ObservationBoundary.FBIGenericAdequacy
open ObservationBoundary.FBIAdequacyBoundary

#print axioms fbi_admissible_comparison_witness
#print axioms fbi_generic_adequacy_universal_unconditional
#print axioms fbi_generic_backward_adequacy_universal_unconditional
#print axioms fbi_generic_forward_adequacy_universal_unconditional
#print axioms fbi_no_outside_catalog_method
#print axioms FBIAdmissibleComparisonWitness
#print axioms FBIGenericBackwardAdequacyClass
#print axioms FBIGenericForwardAdequacyClass
#print axioms ObservationBoundary.FBIAdequacyBoundary.fbi_generic_adequacy_universal_unconditional
#print axioms ObservationBoundary.FBIAdequacyBoundary.fbi_generic_backward_adequacy_universal_unconditional
#print axioms ObservationBoundary.FBIAdequacyBoundary.fbi_generic_forward_adequacy_universal_unconditional
#print axioms ObservationBoundary.FBIAdequacyBoundary.fbi_no_outside_catalog_method
end LasotParityCompletion
