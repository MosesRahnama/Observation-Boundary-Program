import ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue

set_option autoImplicit false

namespace ObservationBoundary.Test.StrictThreeValueReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation
open ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue

def deepGround := S (F (S Z) (F Z Z Z) (S (S Z)))
def openRec := F (S X) (F Z X X) X

theorem asymmetric : UNconv (rules X deepGround) ∧ UNred (rules X deepGround) := by
  apply free_left
  · rw [← legal_iff]
    simp [legalB,deepGround,rules,left,right,X,Z,F,S,atom,Term.varOccurrences]
  · rintro ⟨_,h⟩;cases h
  · exact .here

theorem asymmetric_other : UNconv (rules openRec (S X)) ∧ UNred (rules openRec (S X)) := by
  apply free_right
  · rw [← legal_iff]
    simp [legalB,openRec,rules,left,right,X,Z,F,S,atom,Term.varOccurrences]
  · rintro ⟨xs,h⟩
    change Subterm _ (.app 2 [X]) at h
    cases h with
    | arg m h =>
      obtain rfl := List.mem_singleton.mp m
      cases h
  · exact .arg (List.mem_cons_self ..) .here

theorem imported (a b : T) (hv : Legal (rules a b)) (bad : ¬ UNconv (rules a b)) :
    (Ground a ∧ ¬ Uses a ∧ Uses b) ∨ (Ground b ∧ ¬ Uses b ∧ Uses a) :=
  remaining hv bad

end ObservationBoundary.Test.StrictThreeValueReach

#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.V
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Grid
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Refines
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.neg
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.atF
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.build
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.strict
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.propagates_none
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.op_same
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val_same
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.var_none
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.update
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.iterate
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.improves
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.score
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit_refines
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.progress
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fixed
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fits
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.by_fit
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_diag
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_curve
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.respects
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.no_var
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.closed_value
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_right
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_left
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.finish
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.both_use_variable
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_left
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_right
#check @ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.remaining
#check @ObservationBoundary.Test.StrictThreeValueReach.deepGround
#check @ObservationBoundary.Test.StrictThreeValueReach.openRec
#check @ObservationBoundary.Test.StrictThreeValueReach.asymmetric
#check @ObservationBoundary.Test.StrictThreeValueReach.asymmetric_other
#check @ObservationBoundary.Test.StrictThreeValueReach.imported

#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.V
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Grid
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.Refines
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.neg
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.atF
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.build
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.strict
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.propagates_none
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.op_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.val_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.var_none
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.update
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.iterate
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.improves
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.score
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.bit_refines
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fits
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.by_fit
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.at_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.respects
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.no_var
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.closed_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.fill_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.finish
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.both_use_variable
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.free_right
#print axioms ObservationBoundary.Meta.UniqueNormalization.StrictThreeValue.remaining
#print axioms ObservationBoundary.Test.StrictThreeValueReach.deepGround
#print axioms ObservationBoundary.Test.StrictThreeValueReach.openRec
#print axioms ObservationBoundary.Test.StrictThreeValueReach.asymmetric
#print axioms ObservationBoundary.Test.StrictThreeValueReach.asymmetric_other
#print axioms ObservationBoundary.Test.StrictThreeValueReach.imported
