import ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw

/-!
# Reachability check: role-split law

Pins every public declaration of `ObservationBoundary/Meta/BoundaryGeneral/RoleSplitLaw.lean`.
Import-and-check only.
-/

set_option autoImplicit false

namespace ObservationBoundary.Test.RoleSplitLawReach

#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.ValueFactored
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.ValueFactored
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.separator_not_valueFactored
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.separator_not_valueFactored
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.diagonal_refuses_every_coordinate
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.diagonal_refuses_every_coordinate
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.value_blind_of_valueFactored
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.value_blind_of_valueFactored
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boundary_query_trichotomy
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boundary_query_trichotomy
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.RoleSplit
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.RoleSplit
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boolSeparator
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boolSeparator
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boolSeparator_separates
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boolSeparator_separates
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.refuses_valueFactored
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.refuses_valueFactored
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.lifts_separator
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.lifts_separator
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.separator_is_exogenous
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.TwoActionBoundary.separator_is_exogenous
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.roleSplit_iff
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.roleSplit_iff
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.roleSplit_iff_refuse_lift_exogenous
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.roleSplit_iff_refuse_lift_exogenous
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.valueProj
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.valueProj
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_roleSplit
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_roleSplit
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursorTwoActionBoundary
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursorTwoActionBoundary
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_two_actions_same_boundary
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_two_actions_same_boundary
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_separator_exogenous
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.recursor_separator_exogenous
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.eqW_diagonal_refuses
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.eqW_diagonal_refuses
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.eqW_refuse_face
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.eqW_refuse_face
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.lift_supplies_one_bit
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.lift_supplies_one_bit
#check @ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boundary_two_actions
#print axioms ObservationBoundary.Meta.BoundaryGeneral.RoleSplitLaw.boundary_two_actions

end ObservationBoundary.Test.RoleSplitLawReach
