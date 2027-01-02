import ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

set_option autoImplicit false

namespace ObservationBoundary.Test.ThreeValueSeparationReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation

theorem all_depths (a b : T) (hv : Legal (rules a b)) (e : Uses a ↔ Uses b) :
    NonOmegaOverlapping (rules a b) ∧ UNconv (rules a b) ∧ UNred (rules a b) :=
  ⟨no_omega _ _,same_occurrence hv e⟩

theorem recursive_example : Uses (S (F X Z X)) :=
  ⟨_,.arg (List.mem_cons_self ..) (.refl _)⟩

theorem variable_free_of_F : ¬ Uses X := by
  rintro ⟨_,h⟩
  cases h

theorem free_example : ¬ Uses (S X) := by
  rintro ⟨xs,h⟩
  change Subterm _ (.app 2 [X]) at h
  cases h with
  | arg m h =>
    obtain rfl := List.mem_singleton.mp m
    cases h

theorem direct_application : UNconv (rules X (S X)) := by
  have ok : Legal (rules X (S X)) := by
    rw [← legal_iff]
    simp [legalB,rules,left,right,X,S,F,Z,GroundConstantReduction.atom,Term.varOccurrences]
  exact (by_model (interpolation ok variable_free_of_F free_example) ok).1

end ObservationBoundary.Test.ThreeValueSeparationReach

#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Uses
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Unary
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.unary
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.evaluate_unary
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.not_child
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.independent
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.flip3
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink_head
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.propagates
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.absorbing
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.both_certificate
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.base
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interp
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.omits
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interpolation
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.same_occurrence
#check @ObservationBoundary.Test.ThreeValueSeparationReach.all_depths
#check @ObservationBoundary.Test.ThreeValueSeparationReach.recursive_example
#check @ObservationBoundary.Test.ThreeValueSeparationReach.variable_free_of_F
#check @ObservationBoundary.Test.ThreeValueSeparationReach.free_example
#check @ObservationBoundary.Test.ThreeValueSeparationReach.direct_application

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Uses
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.Unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.evaluate_unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.not_child
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.independent
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.flip3
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.sink_head
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.propagates
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.absorbing
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.both_certificate
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.base
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interp
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.omits
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.interpolation
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation.same_occurrence
#print axioms ObservationBoundary.Test.ThreeValueSeparationReach.all_depths
#print axioms ObservationBoundary.Test.ThreeValueSeparationReach.recursive_example
#print axioms ObservationBoundary.Test.ThreeValueSeparationReach.variable_free_of_F
#print axioms ObservationBoundary.Test.ThreeValueSeparationReach.free_example
#print axioms ObservationBoundary.Test.ThreeValueSeparationReach.direct_application
