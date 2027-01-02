import ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual

set_option autoImplicit false

namespace ObservationBoundary.Test.ThreeArgumentResidualReach
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual

def deep := S (S (F X (F X Z X) Z))

theorem safe : Legal (rules Z deep) := by
  rw [← legal_iff]
  simp [legalB,rules,left,right,deep,F,S,Z,atom,X,Term.varOccurrences]

theorem works : UNconv (rules Z deep) := by
  by_contra bad
  have h : Grammar deep :=
    .next (.next (.call .var (.call .var .zero .var) .zero))
  rcases residual safe .zero h bad with ⟨_,x,y,z,eq⟩ | ⟨eq,_⟩
  · cases eq
  · cases eq

theorem both_directions (a b : T) (hv : Legal (rules a b)) (ga : Grammar a) (gb : Grammar b)
    (ex : ¬ ((a = Z ∧ Outer b) ∨ (b = Z ∧ Outer a))) : UNconv (rules a b) ∧ UNred (rules a b) := by
  have h : UNconv (rules a b) := Classical.byContradiction (fun bad => ex (residual hv ga gb bad))
  exact ⟨h,UNred_of_UNconv h⟩

theorem scope : Outer ForcedFixedPoint.out ∧ UNconv (rules ForcedFixedPoint.out Z) :=
  ⟨⟨X,S Z,X,rfl⟩,ForcedFixedPoint.result.2.1⟩

end ObservationBoundary.Test.ThreeArgumentResidualReach

#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.O
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Grammar
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Outer
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.suc
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.pick
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.tab
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.constant
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.curve_value
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.solve
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.fixed_free
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.used_child
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.output
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.residual
#check @ObservationBoundary.Test.ThreeArgumentResidualReach.deep
#check @ObservationBoundary.Test.ThreeArgumentResidualReach.safe
#check @ObservationBoundary.Test.ThreeArgumentResidualReach.works
#check @ObservationBoundary.Test.ThreeArgumentResidualReach.both_directions
#check @ObservationBoundary.Test.ThreeArgumentResidualReach.scope

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.O
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Grammar
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.Outer
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.suc
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.pick
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.tab
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.constant
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.curve_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.solve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.fixed_free
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.used_child
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.output
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentResidual.residual
#print axioms ObservationBoundary.Test.ThreeArgumentResidualReach.deep
#print axioms ObservationBoundary.Test.ThreeArgumentResidualReach.safe
#print axioms ObservationBoundary.Test.ThreeArgumentResidualReach.works
#print axioms ObservationBoundary.Test.ThreeArgumentResidualReach.both_directions
#print axioms ObservationBoundary.Test.ThreeArgumentResidualReach.scope
