import ObservationBoundary.Meta.Decision.ZeroDeficitStopping

/-!
Paired reachability and axiom check for ZeroDeficitStopping: one `#check @` and one `#print axioms`
for every public declaration of the module, structure constructors and projections included.
-/

set_option autoImplicit false

#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy.stop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy.stop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy.compute
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.MetaPolicy.compute
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.mk
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.mk
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.actions
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.actions
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.nonempty
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.nonempty
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.loss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.FiniteDecision.loss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.cellLoss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.cellLoss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.directCellLoss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.directCellLoss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.bestCellLoss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.bestCellLoss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.bestDirectLoss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.bestDirectLoss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedStop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedStop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedComputeNoCost
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedComputeNoCost
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedCompute
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.expectedCompute
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.valueOfComputation
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.valueOfComputation
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.optimalMetaPolicy
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.optimalMetaPolicy
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.circular_reference_is_zero_deficit
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.circular_reference_is_zero_deficit
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.zero_deficit_zero_VOC
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.zero_deficit_zero_VOC
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.positive_cost_zero_deficit_forces_stop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.positive_cost_zero_deficit_forces_stop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoLoss
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoLoss
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoDecision
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoDecision
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoCost
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoCost
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoPrior
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoPrior
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoChannelLaw
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoChannelLaw
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.echoChannel
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.echoChannel
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.revealingChannel
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.revealingChannel
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoHalfCost
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoHalfCost
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoChannelLaw_sum_one
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demoChannelLaw_sum_one
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_expectedStop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_expectedStop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_expectedComputeNoCost
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_expectedComputeNoCost
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_expectedStop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_expectedStop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_expectedComputeNoCost
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_expectedComputeNoCost
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_halfCost_policy_stop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_halfCost_policy_stop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_halfCost_policy_compute
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_halfCost_policy_compute
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_unitCost_tie
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_unitCost_tie
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_unitCost_policy_stop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_revealing_unitCost_policy_stop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_zero_deficit_and_stop
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_zero_deficit_and_stop
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.positive_deficit_stop_conclusion_fails
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.positive_deficit_stop_conclusion_fails
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_twoState_instance_halfCost_unitCostControl
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_twoState_instance_halfCost_unitCostControl
#check @ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_deficit_bracket
#print axioms ObservationBoundary.Meta.Decision.ZeroDeficitStopping.demo_echo_deficit_bracket
