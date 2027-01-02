import ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies

set_option autoImplicit false

namespace ObservationBoundary.Test.FinitePolicyFamiliesReach
open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.Policies
open ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies

theorem three_permissions :
    Fintype.card (Space (Fin 3)) = 32 ∧
    ∀ P, CR (Move (fun q => ¬ ∀ i, q i) P) ↔ ¬ ∀ i : Fin 3, P i := by
  refine ⟨?_,fun P => move_cr _ _⟩
  rw [space_card, Fintype.card_fin]
  rfl

end ObservationBoundary.Test.FinitePolicyFamiliesReach

#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Space
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.mask
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.exits
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Move
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_le
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_step
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_sn
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_controlled
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_cr
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.space_card
#check @ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.finite_realization
#check @ObservationBoundary.Test.FinitePolicyFamiliesReach.three_permissions

#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Space
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.mask
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.exits
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.Move
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_le
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.level_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_sn
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.move_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.space_card
#print axioms ObservationBoundary.Meta.UniqueNormalization.FinitePolicyFamilies.finite_realization
#print axioms ObservationBoundary.Test.FinitePolicyFamiliesReach.three_permissions
