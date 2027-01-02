import ObservationBoundary.Meta.OperationalInexpressibility.FiniteCoordinateAlgorithms
import ObservationBoundary.Meta.OperationalInexpressibility.CostComparison
import ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation
import ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel
import ObservationBoundary.Meta.OperationalInexpressibility.NoisyRecovery
import ObservationBoundary.Meta.OperationalInexpressibility.RolePartitionInformation
import ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax
import ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery
import ObservationBoundary.Meta.OperationalInexpressibility.RelationalSideChannel
import ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport
import ObservationBoundary.Meta.OperationalInexpressibility.CostWorkloadSemantics
import ObservationBoundary.Meta.OperationalInexpressibility.BudgetedNoisyRecovery
import ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity
import ObservationBoundary.Meta.OperationalInexpressibility.SequentialMemoryRecovery

/-!
# Operational Inexpressibility boundary cases

This check file collects edge cases for the operational inexpressibility closure.
It introduces no new theorem.
-/

set_option autoImplicit false

namespace ObservationBoundary.Test.OIClosureBoundaryCases

open ObservationBoundary.Meta.OperationalInexpressibility.FiniteCoordinateAlgorithms
open ObservationBoundary.Meta.OperationalInexpressibility.CostComparison
open ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel
open ObservationBoundary.Meta.OperationalInexpressibility.NoisyRecovery
open ObservationBoundary.Meta.OperationalInexpressibility.RolePartitionInformation
open ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax
open ObservationBoundary.Meta.Decision.RecursorStopping

example : IsEmpty Empty := inferInstance

example : terminalMultiplicity singletonNormal () = 1 := by decide
example : terminalMultiplicity singletonLoop () = 0 := by decide
example : sourceConfluentB chain3 0 = true := by decide
example : sourceConfluentB fork3 0 = false := by decide
example : (path? chain3 0 2).isSome := by decide
example : (sourceNonjoinabilityPair? fork3 0).isSome := by decide

/-- One intervention covers two defects. -/
def sharedRepair : RepairInput (Fin 2) Unit where
  interventions := unitEnumeration
  bad := Finset.univ
  closes := fun _ => Finset.univ
  price := fun _ => 1

example : (minimumRepairCover? sharedRepair).isSome := by decide
example : (minimumPriceRepair? sharedRepair).isSome := by decide

/-- A nonempty defect set with no available intervention. -/
def uncoverableRepair : RepairInput Unit Empty where
  interventions := ObservationBoundary.Meta.OperationalInexpressibility.FiniteCoordinateAlgorithms.emptyEnumeration
  bad := {()}
  closes := fun j => nomatch j
  price := fun j => nomatch j

example : minimumRepairCover? uncoverableRepair = none := by decide
example : minimumPriceRepair? uncoverableRepair = none := by decide

example : boundedWitnessRank? 4 (fun n => decide (0 ≤ n)) = some 0 := by decide
example : boundedWitnessRank? 4 (fun n => decide (7 ≤ n)) = none := by decide

example : compareBurden 0 0 0 = .tie := by decide
example : compareBurden 0 1 0 = .carryCheaper := by decide
example : compareBurden 1 1 0 = .tie := by decide
example : compareBurden 1 0 0 = .confessCheaper := by decide
example : burdenRatio? 1 0 0 = none := by decide
example : carryResidualRatio? 1 0 = none := by decide
example : 3 * cumulativeCarryDoubled 1 2 = 3 * 4 * 5 := by
  simpa using cumulativeCarryDoubled_closed 1 2
example : cumulativeConfessDoubled 2 2 = 2 * 2 * 3 + 2 * 3 := by
  exact cumulativeConfessDoubled_closed 2 2

#check @zero_unitCost_control
#print axioms zero_unitCost_control
#check @zero_payload_control
#print axioms zero_payload_control
#check @zero_arity_marginalCost
#print axioms zero_arity_marginalCost
#check @zero_current_benefit_future_reward_continues
#print axioms zero_current_benefit_future_reward_continues

example :
    letI := threeValueEnumeration.toFintype
    alphabetSize threeValueEnumeration (fun _ : Fin 3 => ()) (fun x => x) = 3 := by
  decide

example :
    letI := threeValueEnumeration.toFintype
    Nat.clog 2
      (alphabetSize threeValueEnumeration (fun _ : Fin 3 => ()) (fun x => x)) = 2 := by
  exact three_values_require_two_bits

#check zeroMassCollision_support_pure
#print axioms zeroMassCollision_support_pure
#check zeroMassCollision_not_fullCarrier
#print axioms zeroMassCollision_not_fullCarrier
#check fullyNoisyBinary_risk_half
#print axioms fullyNoisyBinary_risk_half
#check @bayesRisk_le_randomizedPostProcessedRisk
#print axioms bayesRisk_le_randomizedPostProcessedRisk
#check @bestSideEncoder?_eq_none_iff
#check @bayesRisk_mem_unitInterval
#print axioms bayesRisk_mem_unitInterval

/-- A nonuniform frame law for the partial-role checks. -/
noncomputable def skewFrame (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4

example : ∑ i, skewFrame i = 1 := by
  norm_num [Fin.sum_univ_two, skewFrame]

example : ∀ i, 0 ≤ skewFrame i := by
  intro i
  fin_cases i <;> norm_num [skewFrame]

#check @activeFrame_partitionGap
#print axioms activeFrame_partitionGap
#check @uniform_dp_probability_map_agrees
#print axioms uniform_dp_probability_map_agrees
#check @arbitrary_binary_role_law_resolves_all
#print axioms arbitrary_binary_role_law_resolves_all
#check activeMass_zero_spent_zero
#print axioms activeMass_zero_spent_zero
#check @activeMass_one_residual_zero
#print axioms activeMass_one_residual_zero
#check zero_frames_zero_entropy
#print axioms zero_frames_zero_entropy

#check malformed_rule_rejected
#print axioms malformed_rule_rejected
#check out_of_range_path_rejected
#print axioms out_of_range_path_rejected
#check trailing_words_rejected
#print axioms trailing_words_rejected
#check @rootStep_has_checked_certificate
#print axioms rootStep_has_checked_certificate
#check @faithful_rootStep_has_checked_certificate
#print axioms faithful_rootStep_has_checked_certificate
#check @checkSerializedWithBound_fst
#print axioms checkSerializedWithBound_fst
#check @deserializeCosted_snd_le
#print axioms deserializeCosted_snd_le
#check @serializedBinaryBits_eq
#print axioms serializedBinaryBits_eq
#check @deserializeBitsPrefix_serializeBits_append
#print axioms deserializeBitsPrefix_serializeBits_append

#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_remaining_counter_observation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_remaining_counter_observation
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_wrapper_observation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.rary_wrapper_observation
#check @ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryConservedAlong_iff_zeroDepth_or_balance
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.TransitionConservation.actualRaryConservedAlong_iff_zeroDepth_or_balance


/-! ## Relational recovery and side-channel generalization controls -/

#check @ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.quotientRelationalRecovery_iff_fiberCommonWitness
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.quotientRelationalRecovery_iff_fiberCommonWitness
#check @ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.pairwiseFiberCompatible_not_sufficient
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.pairwiseFiberCompatible_not_sufficient
#check @ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.boolIdentity_falseOnlyLanguage_fails
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RelationalRecovery.boolIdentity_falseOnlyLanguage_fails
#check @ObservationBoundary.Meta.OperationalInexpressibility.RelationalSideChannel.partialRelationalSideChannel_iff_hypergraphColoring
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RelationalSideChannel.partialRelationalSideChannel_iff_hypergraphColoring
#check @ObservationBoundary.Meta.OperationalInexpressibility.RelationalSideChannel.threeWay_higherOrder_sideChannel_separation
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RelationalSideChannel.threeWay_higherOrder_sideChannel_separation
#check @ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.UNred_transfer
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.UNred_transfer
#check @ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.UNconv_transfer
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.UNconv_transfer
#check @ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.normalForm_injectivity_is_required
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.NormalFormFaithfulTransport.normalForm_injectivity_is_required
#check @ObservationBoundary.Meta.OperationalInexpressibility.CostWorkloadSemantics.workload_growth_pair
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.CostWorkloadSemantics.workload_growth_pair
#check @ObservationBoundary.Meta.OperationalInexpressibility.CostWorkloadSemantics.repeatedPrefixCarryDoubled_gt_cached_of_positive
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.CostWorkloadSemantics.repeatedPrefixCarryDoubled_gt_cached_of_positive
#check @ObservationBoundary.Meta.OperationalInexpressibility.BudgetedNoisyRecovery.bestBudgetedSideEncoder?_minimal
#check @ObservationBoundary.Meta.OperationalInexpressibility.BudgetedNoisyRecovery.bestBudgetedSideEncoder?_eq_none_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.licensed_pairedTarget_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.licensed_pairedTarget_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.pairedTarget_exact_side_capacity
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.pairedTarget_exact_side_capacity
#check @ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.duplicated_target_product_bound_not_tight
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.JointTargetCapacity.duplicated_target_product_bound_not_tight
#check @ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax.checkSerializedBitsStrict_rejects_trailing
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax.checkSerializedBitsStrict_rejects_trailing
#check @ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax.exists_strict_binary_certificate_iff_rootStep
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.RecursorCertificateSyntax.exists_strict_binary_certificate_iff_rootStep


#check @ObservationBoundary.Meta.OperationalInexpressibility.SequentialMemoryRecovery.current_observation_can_forget_while_history_retains
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SequentialMemoryRecovery.current_observation_can_forget_while_history_retains

end ObservationBoundary.Test.OIClosureBoundaryCases
