import ObservationBoundary.Meta.Rewriting.RankOrderClassification

/-! Complete named-declaration and axiom checks for RankOrderClassification. -/

#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.NaturalRank
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.RankSameOrder
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderSetoid
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.RankOrderQuotient
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderClass
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderClass_eq_iff
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rank
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.FiberConstant
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.CounterRank
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.canonicalRank
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding_strictMono
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rank_factors
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.counterRank_same_order
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.fiberConstant_iff_same_order
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.StrictRecoding
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rankOfRecoding
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.ranksEquivStrictRecoding
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding_decreases_iff
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderSetoid
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.OrderQuotient
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.all_counterRanks_same_order
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderQuotient_subsingleton
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderQuotientEquivPUnit
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.counter_order_classification
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankWithInvariant
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.invariant_ranks_separate
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.invariant_rank_classes_injective
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderQuotient_infinite_of_independent_invariant
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderQuotient_infinite_of_axis_witnesses
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown_all_order_quotient_infinite
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown_counter_order_unique
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.emptyBoolRank
#check @ObservationBoundary.Meta.Rewriting.RankOrderClassification.empty_relation_has_distinct_orders

#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.NaturalRank
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.RankSameOrder
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderSetoid
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.RankOrderQuotient
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderClass
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderClass_eq_iff
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rank
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.FiberConstant
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.CounterRank
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.canonicalRank
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding_strictMono
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rank_factors
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.counterRank_same_order
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.fiberConstant_iff_same_order
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.StrictRecoding
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.rankOfRecoding
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.ranksEquivStrictRecoding
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.recoding_decreases_iff
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderSetoid
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.OrderQuotient
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.all_counterRanks_same_order
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderQuotient_subsingleton
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.orderQuotientEquivPUnit
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.CounterSystem.counter_order_classification
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankWithInvariant
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.invariant_ranks_separate
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.invariant_rank_classes_injective
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderQuotient_infinite_of_independent_invariant
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.rankOrderQuotient_infinite_of_axis_witnesses
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown_all_order_quotient_infinite
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.productCountdown_counter_order_unique
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.emptyBoolRank
#print axioms ObservationBoundary.Meta.Rewriting.RankOrderClassification.empty_relation_has_distinct_orders

open ObservationBoundary.Meta.Rewriting.RankOrderClassification

example : Infinite (RankOrderQuotient productCountdown.Step) :=
  productCountdown_all_order_quotient_infinite

example : Infinite (RankOrderQuotient productCountdown.Step) :=
  rankOrderQuotient_infinite_of_axis_witnesses productCountdown.rank
    Prod.snd (fun h => h.2) ⟨(17, 3), by decide⟩ (fun n => ⟨(n, 0), rfl, rfl⟩)

example : Nonempty (productCountdown.OrderQuotient ≃ PUnit) :=
  productCountdown_counter_order_unique

example : ¬ RankSameOrder (emptyBoolRank false) (emptyBoolRank true) :=
  empty_relation_has_distinct_orders

example : StrictMono (fun n : Nat => 2 * n + 3) := by
  intro a b hab
  change 2 * a + 3 < 2 * b + 3
  omega
