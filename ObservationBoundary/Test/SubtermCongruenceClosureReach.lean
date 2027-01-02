import ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure

set_option autoImplicit false

namespace ObservationBoundary.Test.SubtermCongruenceClosureReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

def g (t : T) : T := .app 3 [t]
def f (x y : T) : T := .app 4 [x,y]
def c : T := atom 2
def grow : GroundSupportShift.Entry := ⟨c,g c,rfl⟩
def upper : GroundSupportShift.Entry := ⟨f (g (g c)) (g (g c)),atom 0,rfl⟩
def lower : GroundSupportShift.Entry := ⟨f c (g c),atom 1,rfl⟩
def shifted : Rules := [grow,upper,lower]

theorem closed : ClosedRules shifted := by
  intro r hr
  simp only [shifted,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;>
    simp [grow,upper,lower,c,g,f,atom,Ground,varOccurs_iff_mem_varOccurrences,Term.varOccurrences]

def bridge : T := f (g c) (g (g c))

theorem outside : bridge ∉ bank shifted := by decide

theorem path : MinimalRootConversion.Path shifted (atom 0)
    [upper.lhs,bridge,f c (g (g c)),lower.lhs,atom 1] (atom 1) := by
  apply follow_iff.mp
  decide

theorem inside : Local shifted (atom 0) (atom 1) :=
  (exact_on_bank closed (first _) (second _)).mp
    (MinimalRootConversion.path_iff.mpr ⟨_,path⟩)

theorem any_support {R G : Rules} (h : Support R G) (x y : T)
    (hx : x ∈ bank G) (hy : y ∈ bank G) : Local G x y ↔ conv G x y :=
  (exact_on_bank (closed_of_support h) hx hy).symm

end ObservationBoundary.Test.SubtermCongruenceClosureReach

#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seeds
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ClosedRules
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.closed_of_support
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank_spec
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seed_mem
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.first
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.second
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sides
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.child
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ground_mem
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Admissible
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Local
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.local_closed
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sound
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.classes
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Q
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.fallback
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label_iff
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.list_rel
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Defined
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.unique_value
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.completion_value
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.evaluate
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.valid
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.exact_on_bank
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_bound
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_separation
#check @ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.endpoint_iff
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.g
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.f
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.c
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.grow
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.upper
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.lower
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.shifted
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.closed
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.bridge
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.outside
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.path
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.inside
#check @ObservationBoundary.Test.SubtermCongruenceClosureReach.any_support

#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seeds
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ClosedRules
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.closed_of_support
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seed_mem
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.first
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.second
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sides
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.child
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ground_mem
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Admissible
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Local
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.local_closed
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.classes
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Q
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.fallback
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.list_rel
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Defined
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.unique_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.completion_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.evaluate
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.valid
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.exact_on_bank
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_separation
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.endpoint_iff
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.g
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.f
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.c
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.grow
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.upper
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.lower
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.shifted
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.closed
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.bridge
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.outside
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.path
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.inside
#print axioms ObservationBoundary.Test.SubtermCongruenceClosureReach.any_support
