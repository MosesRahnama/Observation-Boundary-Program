import ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap

set_option autoImplicit false

namespace ObservationBoundary.Test.BelowRootOverlapReach
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
universe u
example {σ : Type u} (R : TRS σ Nat)
    (vc : ∀ r ∈ R, ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs) :
    NoE R ↔ NoFeasibleOverlap (linHub R) (cconv (linHub R)) := hub_iff vc
theorem positive : NoE KlopSystem.trs :=
  (hub_iff KlopSystem.trs_varCondition).mpr
    (noFeasibleOverlap_of_nonOverlapping _ KlopSystem.linHub_trs_nonOverlapping)
theorem consequence : UNconv KlopSystem.trs ∧ UNred KlopSystem.trs :=
  unique_both KlopSystem.trs_varCondition positive
theorem empty_no_overlap : NoE ([] : TRS Nat Nat) := fun _ h => by cases h

def left : Rule Nat Nat := ⟨.app 0 [],.app 1 [],rfl⟩
def right : Rule Nat Nat := ⟨.app 0 [],.app 2 [],rfl⟩

theorem negative : ¬ NoE [left,right] := by
  intro h
  have eq := (h left (by simp) right (by simp) left.lhs (.refl _) rfl
    (fun x => .var x) (fun x => .var x) ⟨0,[],[],rfl,rfl,.nil⟩).1
  cases eq
end ObservationBoundary.Test.BelowRootOverlapReach

#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.NoE
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.up
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.renames
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.lift_sub
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.root_reflect
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.app_iff
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.rename_agree
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.original_determined
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_symm
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_trans
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.Inside
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_of_inside
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.path_args
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_iff_path
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.under_iff
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.collapse_below
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.conditions
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.source_iff
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.hub_iff
#check @ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.unique_both
#check @ObservationBoundary.Test.BelowRootOverlapReach.positive
#check @ObservationBoundary.Test.BelowRootOverlapReach.consequence
#check @ObservationBoundary.Test.BelowRootOverlapReach.empty_no_overlap
#check @ObservationBoundary.Test.BelowRootOverlapReach.left
#check @ObservationBoundary.Test.BelowRootOverlapReach.right
#check @ObservationBoundary.Test.BelowRootOverlapReach.negative

#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.NoE
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.up
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.renames
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.lift_sub
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.root_reflect
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.app_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.rename_agree
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.original_determined
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_symm
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_trans
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.Inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_of_inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.path_args
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_iff_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.under_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.collapse_below
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.conditions
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.source_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.hub_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.unique_both
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.positive
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.consequence
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.empty_no_overlap
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.left
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.right
#print axioms ObservationBoundary.Test.BelowRootOverlapReach.negative
