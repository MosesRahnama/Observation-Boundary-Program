import ObservationBoundary.Meta.Methods.OrientationClosure.ContextLiftMetatheorem

/-! # ContextLiftMetatheorem reach and axiom check -/

set_option autoImplicit false

#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.OrientsFreeContext
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.OrientsFreeContext
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.free_context_orientation_implies_root
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.free_context_orientation_implies_root
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.barrier_cell_excludes_context_orientation
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.barrier_cell_excludes_context_orientation
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.treeSize_barrierCell_every_pair
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.treeSize_barrierCell_every_pair
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.treeSize_not_context_orienter
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.treeSize_not_context_orienter
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.interpretation_context_consumption
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.interpretation_context_consumption
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.interpretation_context_reverse_wellFounded
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.interpretation_context_reverse_wellFounded
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation_rootRuleOrients
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation_rootRuleOrients
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation_not_context_orienter
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.minWrapInterpretation_not_context_orienter
#check @ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.context_lift_controls
#print axioms ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem.context_lift_controls

/-! ## Non-vacuity control at the carrier `Nat` -/

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.ContextLiftMetatheorem

/-- The barrier form applies at the carrier `Nat`, at a pair carrying a variable. -/
example : ¬ OrientsFreeContext
    (ObservationBoundary.Methods.OrientationClosure.AblationComparisons.treeSize (ν := Nat)) (· < ·) :=
  barrier_cell_excludes_context_orientation _ (FreeTerm.var 0) (FreeTerm.succ (FreeTerm.var 1))
    (treeSize_barrierCell_every_pair Nat _ _).1 (treeSize_barrierCell_every_pair Nat _ _).2
