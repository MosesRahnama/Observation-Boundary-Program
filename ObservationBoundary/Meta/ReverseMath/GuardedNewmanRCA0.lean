import ObservationBoundary.Meta.ReverseMath.NewmanRCA0Upper
import ObservationBoundary.Meta.ReverseMath.ConfluenceOrderType
import ObservationBoundary.Meta.DistinctionBoundary.GlobalConfluence

set_option autoImplicit false

namespace ObservationBoundary.Meta.ReverseMath.GuardedNewmanRCA0

open ObservationBoundary Trace
open Ordinal

structure GuardedNewmanUpper where
  stronglyNormalizing : WellFounded MetaSN_KO7.SafeStepRev
  locallyJoinable : ∀ a : Trace, MetaSN_KO7.LocalJoinAt a
  globallyConfluent : MetaSN_KO7.ConfluentSafe
  contextualConfluent : MetaSN_KO7.ConfluentSafeCtx
  standardModelUpper :
    ObservationBoundary.ReverseMath.StdCarrier ⊨
      ObservationBoundary.ReverseMath.newmanSentence
  orderBound : ∀ t : Trace,
    ObservationBoundary.MetaDM.lex3cToOrd (ObservationBoundary.MetaCM.mu3c t) <
      ((ω : Ordinal) ^ (ω : Ordinal)) * (2 : Nat)

def safeStep_guardedNewmanUpper : GuardedNewmanUpper where
  stronglyNormalizing :=
    ObservationBoundary.Meta.DistinctionBoundary.GlobalConfluence.safeStep_strongly_normalizing
  locallyJoinable :=
    ObservationBoundary.Meta.DistinctionBoundary.GlobalConfluence.safeStep_locally_confluent
  globallyConfluent :=
    ObservationBoundary.Meta.DistinctionBoundary.GlobalConfluence.safeStep_globally_confluent
  contextualConfluent :=
    ObservationBoundary.Meta.DistinctionBoundary.GlobalConfluence.safeStepCtx_globally_confluent
  standardModelUpper :=
    ObservationBoundary.ReverseMath.stdModel_newmanSentence
  orderBound :=
    ObservationBoundary.ReverseMath.confluence_measure_trace_bound

theorem guarded_newman_upper_package :
    GuardedNewmanUpper :=
  safeStep_guardedNewmanUpper

theorem guarded_newman_order_below_epsilon0 (t : Trace) :
    ObservationBoundary.MetaDM.lex3cToOrd (ObservationBoundary.MetaCM.mu3c t) <
      ε₀ :=
  ObservationBoundary.ReverseMath.confluence_measure_below_epsilon0 t

#print axioms safeStep_guardedNewmanUpper
#print axioms guarded_newman_upper_package
#print axioms guarded_newman_order_below_epsilon0

end ObservationBoundary.Meta.ReverseMath.GuardedNewmanRCA0
