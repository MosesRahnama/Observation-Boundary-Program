import ObservationBoundary.Test.ThreeArgumentSeparationReach
import ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation

set_option autoImplicit false

namespace ObservationBoundary.Test.ShallowCallSeparationReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual
open ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation
open ObservationBoundary.Test.ThreeArgumentSeparationReach (I deep deep_unique)

theorem crossing (a b : T) (hv : DistinguishingExtension.Legal (rules a b))
    (ga : Grammar a) (gb : Grammar b) (bad : ¬ UNconv (rules a b)) :
    (a = Z ∧ Hard b) ∨ (b = Z ∧ Hard a) := narrow hv ga gb bad

theorem arbitrary_depth (q : T) (hv : DistinguishingExtension.Legal (rules (S (F q q q)) Z)) :
    UNconv (rules (S (F q q q)) Z) := delta_left _ hv

theorem deep_still_unique : Hard deep ∧ UNconv (rules deep Z) := by
  refine ⟨?_,deep_unique.2.1⟩
  let w := F (S (F X X Z)) (S (S I)) (S (F X I Z))
  refine ⟨I,I,w,rfl,.inr (.inr ⟨_,.refl _⟩),?_,?_⟩
  · rintro ⟨_,e⟩; unfold w at e; cases e
  · rintro ⟨e,_⟩; cases e

theorem no_inner : Single ForcedFixedPoint.out := by
  have x : ¬ ThreeValueSeparation.Uses X := by
    rintro ⟨_,h⟩;cases h
  have z : ¬ ThreeValueSeparation.Uses (S Z) := by
    intro h
    obtain ⟨xs,e⟩ := used_child h
    change Subterm _ (.app 0 []) at e
    cases e with | arg m _ => simp at m
  exact .next (.call x z x)

end ObservationBoundary.Test.ShallowCallSeparationReach

#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Six
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.ordered
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.lookup
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.algebra
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.value
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.diagonal
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.certified
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Single
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.constant_inputs
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_lookup
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_value
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.measure
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.upper
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.strict_progress
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.update
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.run
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.single_step
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.fixed
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.solve_single
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Hard
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.rows
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_delta
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_gamma
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_left
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_left
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_right
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_right
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.plain_zero
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.extract
#check @ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.narrow
#check @ObservationBoundary.Test.ShallowCallSeparationReach.crossing
#check @ObservationBoundary.Test.ShallowCallSeparationReach.arbitrary_depth
#check @ObservationBoundary.Test.ShallowCallSeparationReach.deep_still_unique
#check @ObservationBoundary.Test.ShallowCallSeparationReach.no_inner

#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Six
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.ordered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.lookup
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.algebra
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.certified
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Single
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.constant_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_lookup
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.monotone_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.measure
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.upper
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.strict_progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.update
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.run
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.single_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.solve_single
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.Hard
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_delta
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.at_gamma
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.delta_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.gamma_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.plain_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.extract
#print axioms ObservationBoundary.Meta.UniqueNormalization.ShallowCallSeparation.narrow
#print axioms ObservationBoundary.Test.ShallowCallSeparationReach.crossing
#print axioms ObservationBoundary.Test.ShallowCallSeparationReach.arbitrary_depth
#print axioms ObservationBoundary.Test.ShallowCallSeparationReach.deep_still_unique
#print axioms ObservationBoundary.Test.ShallowCallSeparationReach.no_inner
