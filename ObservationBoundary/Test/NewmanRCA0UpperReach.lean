import ObservationBoundary.Meta.ReverseMath.NewmanRCA0Upper

/-! Paired reach and axiom gate for NewmanRCA0Upper. -/

set_option autoImplicit false

namespace ObservationBoundary.Test.NewmanRCA0UpperReach

open ObservationBoundary.ReverseMath

#check @stdModel_newmanSentence
#check @stdModel_models_rca0BasicAxioms_and_newman
#check @rca0Basic_consistent_with_newman
#check @stdModel_models_rca0SimpsonBasic
#check @stdModel_models_rca0SimpsonBasic_and_newman
#check @rca0SimpsonBasic_consistent_with_newman

#print axioms stdModel_newmanSentence
#print axioms stdModel_models_rca0BasicAxioms_and_newman
#print axioms rca0Basic_consistent_with_newman
#print axioms stdModel_models_rca0SimpsonBasic
#print axioms stdModel_models_rca0SimpsonBasic_and_newman
#print axioms rca0SimpsonBasic_consistent_with_newman

end ObservationBoundary.Test.NewmanRCA0UpperReach
