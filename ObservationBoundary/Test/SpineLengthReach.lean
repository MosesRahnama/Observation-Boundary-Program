import ObservationBoundary.Meta.DistinctionBoundary.SpineLength

set_option autoImplicit false

namespace ObservationBoundary.Test.SpineLengthReach

open ObservationBoundary.Meta.DistinctionBoundary.SpineLength
open ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary
open ObservationBoundary.Meta.UniqueNormalization.Normalization

variable {ν : Type}

example (x y : FreeTerm ν) (k : Nat) (p : PathLen SpineStep k x y) (hy : NF SpineStep y) :
    Weight x = blocked x + k ∧ (k = Weight x ↔ NumeralSpine x) :=
  ⟨complete_length p hy,complete_iff_numerals p hy⟩

example (ν : Type) : ∃ x y z : FreeTerm ν, SpineStep x y ∧ SpineStep x z ∧ y ≠ z :=
  branching ν

example (ν : Type) (k : Nat) : ∃ x : FreeTerm ν, NF SpineStep x ∧ Weight x = k :=
  ⟨_,arbitrary_residue ν k⟩

theorem all_equal {x y z : FreeTerm ν} {k m : Nat} (p : PathLen SpineStep k x y)
    (q : PathLen SpineStep m x z) (hy : NF SpineStep y) (hz : NF SpineStep z) : k = m :=
  Nat.add_left_cancel ((complete_length p hy).symm.trans (complete_length q hz))

end ObservationBoundary.Test.SpineLengthReach

#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.allowed
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.mask_eq
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normalizer
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_step
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normal_residue
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.weight_unit
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_length
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.shortest
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.length_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.numeral
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed_zero_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.NumeralSpine
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_iff_numerals
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.branching
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.frozen
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.arbitrary_residue
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineLength.inner_counter_obstruction
#check @ObservationBoundary.Test.SpineLengthReach.all_equal

#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.allowed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.mask_eq
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normalizer
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_step
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.normal_residue
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.weight_unit
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_length
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.shortest
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.length_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.numeral
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.missed_zero_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.NumeralSpine
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.blocked_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.complete_iff_numerals
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.branching
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.frozen
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.arbitrary_residue
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineLength.inner_counter_obstruction
#print axioms ObservationBoundary.Test.SpineLengthReach.all_equal
