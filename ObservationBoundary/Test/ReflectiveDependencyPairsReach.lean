import ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs

/-!
# Reachability check for reflective dependency pairs

Pins every public declaration of `Meta/Decision/ReflectiveDependencyPairs.lean`,
including constructors and projections. Each `#check` is paired with
`#print axioms`.
-/

set_option autoImplicit false

open ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs

-- Carrier
#check ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.Obligation
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.Obligation
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.mk
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.mk
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.metaState
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.metaState
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.activeQuery
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.activeQuery
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.obligations
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.obligations
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.budget
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.budget
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.instDecidableEqMetaQueryState
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.instDecidableEqMetaQueryState
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.rec
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.rec
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.casesOn
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.casesOn
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.noConfusion
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.MetaQueryState.noConfusion
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.rec
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.rec
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.casesOn
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.casesOn

-- Rank and licensed relation
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.rank
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.rank
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.RankLT
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.RankLT
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.wf_RankLT
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.wf_RankLT
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.budgetDrop
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.budgetDrop
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.obligationDrop
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveStep.obligationDrop
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflective_pair_strict_rank
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflective_pair_strict_rank
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveLt
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.ReflectiveLt
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflective_DP_wellFounded
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflective_DP_wellFounded
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.identity_reflective_pair_blocked
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.identity_reflective_pair_blocked
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.mutual_reflective_cycle_requires_descent
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.mutual_reflective_cycle_requires_descent
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflectiveStep_rankTie_blocked
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflectiveStep_rankTie_blocked
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflectiveStep_iff_rankLT
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.reflectiveStep_iff_rankLT

-- R5 three-state deliberation and unlicensed rank-tie
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.dm_empty_of_singleton
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.dm_empty_of_singleton
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS0
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS0
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS1
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS1
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS2
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS2
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_step01
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_step01
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_step12
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_step12
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS2_terminal
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demoS2_terminal
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_deliberation_terminates
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_deliberation_terminates
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tieA
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tieA
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tieB
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tieB
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.unlicensed_rank_tie_blocked
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.unlicensed_rank_tie_blocked
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tie_pair_labels_differ
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.tie_pair_labels_differ
#check @ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_identity_blocked
#print axioms ObservationBoundary.Meta.Decision.ReflectiveDependencyPairs.demo_identity_blocked
