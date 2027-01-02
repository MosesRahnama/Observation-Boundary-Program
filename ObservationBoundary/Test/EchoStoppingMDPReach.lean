import ObservationBoundary.Meta.Decision.EchoStoppingMDP

set_option autoImplicit false

open ObservationBoundary.Meta.Decision.EchoStopping

#check @EchoStoppingMDP
#check @bestContinuation
#check @continuationAdvantage
#check @netComputeAdvantage
#check @dynamicPolicy
#check @bestContinuation_le_iff
#check @successor_observation_eq
#check @zero_current_gain_positive_cost_dominated_continuations_force_stop
#check @nonpositive_current_gain_positive_cost_dominated_continuations_force_stop
#check @futureGainFixture
#check futureGainFixture_currentGain_zero
#check futureGainFixture_cost_pos
#check futureGainFixture_computes
#check @staticEchoModel
#check @staticEchoModel_continuationAdvantage_zero
#check @static_optimalMetaPolicy_eq_dynamicPolicy
#check @static_zero_deficit_specialization_stops

#print axioms EchoStoppingMDP
#print axioms bestContinuation
#print axioms continuationAdvantage
#print axioms netComputeAdvantage
#print axioms dynamicPolicy
#print axioms bestContinuation_le_iff
#print axioms successor_observation_eq
#print axioms zero_current_gain_positive_cost_dominated_continuations_force_stop
#print axioms nonpositive_current_gain_positive_cost_dominated_continuations_force_stop
#print axioms futureGainFixture
#print axioms futureGainFixture_currentGain_zero
#print axioms futureGainFixture_cost_pos
#print axioms futureGainFixture_computes
#print axioms staticEchoModel
#print axioms staticEchoModel_continuationAdvantage_zero
#print axioms static_optimalMetaPolicy_eq_dynamicPolicy
#print axioms static_zero_deficit_specialization_stops

#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.mk
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.mk
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.observe
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.observe
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.successors
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.successors
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.successors_nonempty
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.successors_nonempty
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.echo_preserved
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.echo_preserved
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.stopValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.stopValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.currentGain
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.currentGain
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.futureValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.futureValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.computeCost
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.EchoStoppingMDP.computeCost
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn
#check @ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.stop
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.stop
#check @ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.compute
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.compute
#check @ObservationBoundary.Meta.Decision.EchoStopping.stopValue_le_horizonValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.stopValue_le_horizonValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.le_horizonValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.le_horizonValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_attained
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_attained
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_isGreatest
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_isGreatest
#check @ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.weaken
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.HorizonReturn.weaken
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_le_succ
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_le_succ
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_independent_futureValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_independent_futureValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stop_iff
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stop_iff
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stop_iff_value_eq_stop
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stop_iff_value_eq_stop
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_eq_dynamicPolicy
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_eq_dynamicPolicy
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_compute_realized
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_compute_realized
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_of_echo_license
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_of_echo_license
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stops_of_echo_license
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stops_of_echo_license
#check @ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture
#check @ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture_computes
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture_computes
#check @ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture_transition
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.realizedFutureGainFixture_transition

#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant_of_edge_bound
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant_of_edge_bound
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant_iff
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_on_invariant_iff
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_iff_edge_bound
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonValue_eq_stop_iff_edge_bound
#check @ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stops_iff_edge_bound
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.horizonPolicy_stops_iff_edge_bound
#check @ObservationBoundary.Meta.Decision.EchoStopping.compensatedGainFixture
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.compensatedGainFixture
#check @ObservationBoundary.Meta.Decision.EchoStopping.compensatedGainFixture_stops
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.compensatedGainFixture_stops

#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_mono
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_mono
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_congr
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_congr
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_congr_on_positive
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_congr_on_positive
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.positive_outcome_exists
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.positive_outcome_exists
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choices
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choices
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choices_nonempty
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choices_nonempty
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.mem_choices
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.mem_choices
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choiceValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.choiceValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.stop_le_bellman
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.stop_le_bellman
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_le_bellman
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_le_bellman
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.stop_le_value
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.stop_le_value
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.value
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.value
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.le_value
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.le_value
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_attained
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_attained
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_isGreatest
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_isGreatest
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman_mono
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman_mono
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_le_succ
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_le_succ
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman_eq_stop_iff
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.bellman_eq_stop_iff
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_of_no_actions
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_of_no_actions
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_on_invariant
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_on_invariant
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_on_invariant_iff
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_on_invariant_iff
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_iff
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_iff
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_le_of_pointwise
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.expected_le_of_pointwise
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_of_echo
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.value_eq_stop_of_echo
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_expected
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_expected
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_expected_formula
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_expected_formula
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_bellman_formula
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_bellman_formula
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_one_step
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_one_step
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_two_steps
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_two_steps
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_zero_mass_and_empty_actions
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_zero_mass_and_empty_actions
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_adaptive_policy
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.averagingFixture_adaptive_policy
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.mk
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.mk
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.actions
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.actions
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.support
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.support
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability_nonneg
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability_nonneg
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability_sum
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.probability_sum
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.stopValue
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.stopValue
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.reward
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Model.reward
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.stop
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.stop
#check @ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.compute
#print axioms ObservationBoundary.Meta.Decision.EchoStopping.Stochastic.Policy.compute

namespace ObservationBoundary.Test.StochasticStoppingReach
open ObservationBoundary.Meta.Decision.EchoStopping.Stochastic

example {S A : Type} [DecidableEq S] [DecidableEq A] (M : Model S A)
    (n : Nat) (s : S) : ∃ p : Policy M n s, p.value = value M n s :=
  value_attained M n s

example {S : Type} [DecidableEq S] (M : Model S Empty) (n : Nat) (s : S) :
    value M n s = M.stopValue s := by
  apply value_eq_stop_of_no_actions M
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a
  exact Empty.elim a

example : ∃ p : Policy averagingFixture 2 0, p.value = 3 / 2 :=
  averagingFixture_adaptive_policy

end ObservationBoundary.Test.StochasticStoppingReach
