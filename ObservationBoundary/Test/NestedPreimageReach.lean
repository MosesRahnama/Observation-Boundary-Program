import ObservationBoundary.Meta.UniqueNormalization.NestedPreimage

set_option autoImplicit false

namespace ObservationBoundary.Test.NestedPreimageReach
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.NestedPreimage
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation

theorem image_test {M : Type} (o : M) (g : M → M) :
    AdmitsTwo o g ↔ g o ≠ g (g o) ∧ ∃ v, g v ≠ g o ∧ g (g v) ≠ g v := image_iff o g

theorem swap_works : AdmitsTwo 0 ForcedFixedPoint.next :=
  (image_iff _ _).mpr ⟨by decide,1,by decide⟩

theorem distinction :
    (∀ x, cycle x ≠ 0) ∧ AdmitsTwo 0 cycle ∧
    (∀ x, tailFixed x ≠ 0) ∧ ¬ AdmitsTwo 0 tailFixed :=
  ⟨missed_zero.1,missed_zero.2,by decide,obstruction⟩

theorem two_suffice : AdmitsTwo false Bool.not ∧ UNconv (rules twice Z) ∧ UNred (rules twice Z) :=
  ⟨two_values,twice_unique⟩

end ObservationBoundary.Test.NestedPreimageReach

#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.A
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.readA
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.AdmitsTwo
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_diag
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_curve
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.necessary
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.channel
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.fillTwo
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.completeTwo
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.read_channel
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.complete_curve
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.image_iff
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.cycle
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.tailFixed
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.missed_zero
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.obstruction
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.two_values
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.legal_two
#check @ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice_unique
#check @ObservationBoundary.Test.NestedPreimageReach.image_test
#check @ObservationBoundary.Test.NestedPreimageReach.swap_works
#check @ObservationBoundary.Test.NestedPreimageReach.distinction
#check @ObservationBoundary.Test.NestedPreimageReach.two_suffice

#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.A
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.readA
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.AdmitsTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.at_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.necessary
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.fillTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.completeTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.read_channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.complete_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.image_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.tailFixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.missed_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.two_values
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.legal_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.NestedPreimage.twice_unique
#print axioms ObservationBoundary.Test.NestedPreimageReach.image_test
#print axioms ObservationBoundary.Test.NestedPreimageReach.swap_works
#print axioms ObservationBoundary.Test.NestedPreimageReach.distinction
#print axioms ObservationBoundary.Test.NestedPreimageReach.two_suffice
