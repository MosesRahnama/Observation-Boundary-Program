import ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation

set_option autoImplicit false

namespace ObservationBoundary.Test.TransitionConservationReach

/-! Current public source surface, including structure projections and inductive constructors. -/

#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.dot
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.increment
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading_sub_eq_dot_increment
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ConstantFrom
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.AnnihilatesReachableIncrements
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.constantFrom_iff_annihilatesReachableIncrements
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.coeffDiff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading_sub_reading_eq_diff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ReadingsAgreeFrom
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.readingsAgreeFrom_iff_initial_and_increment_difference
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.enumerationEquiv
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexedRelation
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexedRelationDecidable
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reflTransGen_map
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexed_reflTransGen_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reachableFromB
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reachableFromB_eq_true_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.enumeratedPairs
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.pair_mem_enumeratedPairs
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.IsViolatingEdge
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.violatingEdgeB
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.violatingEdgeB_eq_true_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.isViolatingEdgeDecidable
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.conservedFromB
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?_sound
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?_eq_none_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.conservedFromB_eq_true_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_conservation_classification
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_full_affine_conservation_classification
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_equivalence_classification
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_equivalence_offset_shift
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.RaryConservedAlong
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate_step
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryConservedAlong_iff_zeroDepth_or_balance
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryFullAffineCoordinate
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.RaryTraceEquivalent
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryTraceEquivalent_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryTraceEquivalent_iff_offsetShift
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_payload_observation_is_affine
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate_eq_live_payload
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.zero_depth_reading_eq_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.zero_depth_duplicate_description
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_rSPow
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_rSPow
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_replicate_pay
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_replicate_pay
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_rGPow_pay
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_rGPow_pay
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_remaining_counter_observation
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_wrapper_observation
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryReading
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryReading_eq_affine
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ActualRaryConservedAlong
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryConservedAlong_iff_zeroDepth_or_balance
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryFullReading
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ActualRaryTraceEquivalent
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryTraceEquivalent_iff

#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.dot
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.increment
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading_sub_eq_dot_increment
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ConstantFrom
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.AnnihilatesReachableIncrements
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.constantFrom_iff_annihilatesReachableIncrements
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.coeffDiff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reading_sub_reading_eq_diff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ReadingsAgreeFrom
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.readingsAgreeFrom_iff_initial_and_increment_difference
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.enumerationEquiv
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexedRelation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexedRelationDecidable
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reflTransGen_map
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.indexed_reflTransGen_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reachableFromB
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.reachableFromB_eq_true_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.enumeratedPairs
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.pair_mem_enumeratedPairs
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.IsViolatingEdge
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.violatingEdgeB
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.violatingEdgeB_eq_true_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.isViolatingEdgeDecidable
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.conservedFromB
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?_sound
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.failingReachableEdge?_eq_none_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.conservedFromB_eq_true_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_conservation_classification
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_full_affine_conservation_classification
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_equivalence_classification
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.binary_trace_equivalence_offset_shift
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.RaryConservedAlong
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate_step
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryConservedAlong_iff_zeroDepth_or_balance
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryFullAffineCoordinate
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.RaryTraceEquivalent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryTraceEquivalent_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryTraceEquivalent_iff_offsetShift
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_payload_observation_is_affine
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.raryAffineCoordinate_eq_live_payload
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.zero_depth_reading_eq_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.zero_depth_duplicate_description
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_rSPow
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_rSPow
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_replicate_pay
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_replicate_pay
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countSuccR_rGPow_pay
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.countWrapR_rGPow_pay
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_remaining_counter_observation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_wrapper_observation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryReading
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryReading_eq_affine
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ActualRaryConservedAlong
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryConservedAlong_iff_zeroDepth_or_balance
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryFullReading
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.ActualRaryTraceEquivalent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryTraceEquivalent_iff
open ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel
open ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation

example :
    let E : Enumeration (Fin 3) :=
      { items := [0, 1, 2]
        nodup := by decide
        complete := by intro x; fin_cases x <;> simp }
    let R : Fin 3 → Fin 3 → Prop := fun i j => i.val + 1 = j.val
    let coeff : Fin 1 → Int := fun _ => 1
    let obs : Fin 3 → Fin 1 → Int := fun s _ => s.val
    failingReachableEdge? E R 0 coeff obs = some (0, 1) := by
  decide

example :
    let E : Enumeration (Fin 3) :=
      { items := [0, 1, 2]
        nodup := by decide
        complete := by intro x; fin_cases x <;> simp }
    let R : Fin 3 → Fin 3 → Prop := fun i j => i.val + 1 = j.val
    let coeff : Fin 2 → Int := fun i => if i = 0 then 1 else -1
    let obs : Fin 3 → Fin 2 → Int := fun s _ => s.val
    failingReachableEdge? E R 0 coeff obs = none := by
  decide

example :
    let E : Enumeration (Fin 3) :=
      { items := [0, 1, 2]
        nodup := by decide
        complete := by intro x; fin_cases x <;> simp }
    let R : Fin 3 → Fin 3 → Prop := fun i j => i.val + 1 = j.val
    let coeff : Fin 0 → Int := fun i => Fin.elim0 i
    let obs : Fin 3 → Fin 0 → Int := fun _ i => Fin.elim0 i
    failingReachableEdge? E R 0 coeff obs = none := by
  decide

example :
    let E : Enumeration (Fin 3) :=
      { items := [0, 1, 2]
        nodup := by decide
        complete := by intro x; fin_cases x <;> simp }
    let R : Fin 3 → Fin 3 → Prop := fun i j => i.val = 1 ∧ j.val = 2
    let coeff : Fin 1 → Int := fun _ => 1
    let obs : Fin 3 → Fin 1 → Int := fun s _ => s.val
    failingReachableEdge? E R 0 coeff obs = none := by
  decide

example :
    let E : Enumeration (ULift.{1} (Fin 2)) :=
      { items := [ULift.up 0, ULift.up 1]
        nodup := by decide
        complete := by intro x; rcases x with ⟨x⟩; fin_cases x <;> simp }
    let R : ULift.{1} (Fin 2) → ULift.{1} (Fin 2) → Prop :=
      fun i j => i.down = 0 ∧ j.down = 1
    reachableFromB E R (ULift.up 0) (ULift.up 1) = true := by
  decide

open ObservationBoundary.Meta.Recursor.RaryDuplicator

example :
    let t := rOrbit (.base 0) (.pay 0) 4 3 2
    (countSuccR t, countPayR t, countWrapR t) = (2, 7, 2) := by
  norm_num [rOrbit, rGPow, rSPow, countSuccR, countPayR, countWrapR]

example : actualRaryReading 5 1 2 0 0 4 3 2 = 21 := by
  norm_num [actualRaryReading, rOrbit, rGPow, rSPow, countSuccR, countPayR, countWrapR]

example :
    actualRaryReading 2 17 2 0 0 4 0 3 =
      actualRaryReading 2 17 2 0 0 4 0 0 := by
  norm_num [actualRaryReading, rOrbit, rGPow, rSPow, countSuccR, countPayR, countWrapR]

example : ActualRaryConservedAlong 99 7 0 0 0 0 3 := by
  exact (actualRaryConservedAlong_iff_zeroDepth_or_balance 99 7 0 0 0 0 3).2 (Or.inl rfl)

end ObservationBoundary.Test.TransitionConservationReach
