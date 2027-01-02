import ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork

set_option autoImplicit false

namespace ObservationBoundary.Test.ObservedGroundForkReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open GroundConstantReduction GroundWitnessCheck GroundTraceNesting GroundSupportShift
open ObservedGroundFork FiniteGroundStages SubtermCongruenceClosure

theorem consequence {R G : Rules} (h : acceptSupport R G = true) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ obs G a.lhs = obs G b.lhs ∧
    Local G a.rhs b.rhs ∧ obs G a.rhs ≠ obs G b.rhs := by
  obtain ⟨a,b,f⟩ := ObservedGroundFork.required h
  exact ⟨a,f.1,b,f.2.1,(inside f).2,f.2.2.1,(inside f).1,different f⟩

theorem rejects {R G : Rules}
    (h : ∀ a ∈ G, ∀ b ∈ G, obs G a.lhs = obs G b.lhs → obs G a.rhs = obs G b.rhs) :
    acceptSupport R G = false := by
  cases e : acceptSupport R G with
  | false => rfl
  | true =>
    obtain ⟨a,b,f⟩ := ObservedGroundFork.required e
    exact (different f (h _ f.1 _ f.2.1 f.2.2.1)).elim

theorem distinct_at_zero {R G : Rules} (sup : Support R G)
    (no : NonOmegaOverlapping R) (hv : DistinguishingExtension.Legal R)
    {x y : T} (hx : Terminal G id x) (hy : Terminal G id y) (ne : x ≠ y) :
    stage G 0 x ≠ stage G 0 y := fun e => ne (zero_unique sup no hv hx hy e)

end ObservationBoundary.Test.ObservedGroundForkReach

#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Edge
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Terminal
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Reaches
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.stop
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.prepend
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.split_exit
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.preserve
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.zero_unique
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.protected_sink
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.obs
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.app_eq
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.link_obs
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.atom_terminal
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Divides
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.different
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.fork
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.required
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.barrier
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.observed_equal
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.inside
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.pattern_output
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.same_rule
#check @ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.minimal_dependency
#check @ObservationBoundary.Test.ObservedGroundForkReach.consequence
#check @ObservationBoundary.Test.ObservedGroundForkReach.rejects
#check @ObservationBoundary.Test.ObservedGroundForkReach.distinct_at_zero

#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Reaches
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.stop
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.prepend
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.split_exit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.preserve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.zero_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.protected_sink
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.obs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.app_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.link_obs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.atom_terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Divides
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.different
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.fork
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.required
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.barrier
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.observed_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.pattern_output
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.same_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.minimal_dependency
#print axioms ObservationBoundary.Test.ObservedGroundForkReach.consequence
#print axioms ObservationBoundary.Test.ObservedGroundForkReach.rejects
#print axioms ObservationBoundary.Test.ObservedGroundForkReach.distinct_at_zero
