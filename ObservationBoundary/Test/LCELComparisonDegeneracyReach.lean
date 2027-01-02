import ObservationBoundary.Meta.LCELComparisonDegeneracy

/-!
# Reach gate: LCEL comparison degeneracy

Pins every public declaration of
`ObservationBoundary/Meta/LCELComparisonDegeneracy.lean`.
Import-and-check only.
-/

set_option autoImplicit false

namespace ObservationBoundary.Test.LCELComparisonDegeneracyReach

#check @ObservationBoundary.LCELComparisonDegeneracy.stagewiseLCEL_of_realizes
#print axioms ObservationBoundary.LCELComparisonDegeneracy.stagewiseLCEL_of_realizes
#check @ObservationBoundary.LCELComparisonDegeneracy.contentlessSlotProfile
#print axioms ObservationBoundary.LCELComparisonDegeneracy.contentlessSlotProfile
#check @ObservationBoundary.LCELComparisonDegeneracy.contentless_realizes
#print axioms ObservationBoundary.LCELComparisonDegeneracy.contentless_realizes
#check @ObservationBoundary.LCELComparisonDegeneracy.contentless_stagewise
#print axioms ObservationBoundary.LCELComparisonDegeneracy.contentless_stagewise
#check @ObservationBoundary.LCELComparisonDegeneracy.quasiFunctor_of_realizes
#print axioms ObservationBoundary.LCELComparisonDegeneracy.quasiFunctor_of_realizes
#check @ObservationBoundary.LCELComparisonDegeneracy.contentless_lcel_compares
#print axioms ObservationBoundary.LCELComparisonDegeneracy.contentless_lcel_compares
#check @ObservationBoundary.LCELComparisonDegeneracy.lcelQuasiFunctor_subsingleton
#print axioms ObservationBoundary.LCELComparisonDegeneracy.lcelQuasiFunctor_subsingleton
#check @ObservationBoundary.LCELComparisonDegeneracy.lcelComparison_subsingleton
#print axioms ObservationBoundary.LCELComparisonDegeneracy.lcelComparison_subsingleton
#check @ObservationBoundary.LCELComparisonDegeneracy.lcel_identity_is_classification
#print axioms ObservationBoundary.LCELComparisonDegeneracy.lcel_identity_is_classification

end ObservationBoundary.Test.LCELComparisonDegeneracyReach
