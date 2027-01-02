import ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap

set_option autoImplicit false

namespace ObservationBoundary.Test.EnabledOverlapReach
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap

universe u v
variable {σ : Type u} {ν : Type v}

example (C : CTRS σ ν) (hl : CLeftLinear C) (hv : CVarCondition C) :
    Separated C ↔ NoFeasibleOverlap C (cconv C) := separated_iff hl hv

theorem positive : Separated InfeasibleOverlap.lin :=
  (separated_iff InfeasibleOverlap.lin_leftLinear InfeasibleOverlap.lin_varCondition).mpr
    InfeasibleOverlap.lin_noFeasibleOverlap

theorem negative : ¬ Separated Controls.linHuet :=
  fun h => Controls.linHuet_feasibleOverlap
    ((separated_iff Controls.linHuet_leftLinear Controls.linHuet_varCondition).mp h)

end ObservationBoundary.Test.EnabledOverlapReach

#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Below
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Enabled
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Matches
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Separated
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.inherits_linear
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists_one
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Advance
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_cons
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_join
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.below_refl
#check @ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.separated_iff
#check @ObservationBoundary.Test.EnabledOverlapReach.positive
#check @ObservationBoundary.Test.EnabledOverlapReach.negative

#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Below
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Enabled
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Matches
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Separated
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.inherits_linear
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.Advance
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.persists
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_cons
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.advance_join
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.below_refl
#print axioms ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap.separated_iff
#print axioms ObservationBoundary.Test.EnabledOverlapReach.positive
#print axioms ObservationBoundary.Test.EnabledOverlapReach.negative
