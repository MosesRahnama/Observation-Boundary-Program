import ObservationBoundary.Meta.UniqueNormalization.RigidPatternConverse

/-!
# Tests of the converse for patterns without a common infinite instance

The statements of `RigidPatternConverse` are used through the public import. The axioms are at most
`propext`, `Classical.choice` and `Quot.sound`.
-/

set_option autoImplicit false

namespace ObservationBoundary.Test.RigidPatternConverseReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open DistinguishingExtension GroundWitnessCheck GroundTraceNesting RigidObservations

/-- Under the positive answer a support has no convertible rigid terms with different head symbols. -/
theorem no_head_conflict (all : AllUnique Nat Nat) {R G : Rules}
    (no : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G)
    {f g : Nat} {xs ys : List T} (hx : Rigid R G (.app f xs)) (hy : Rigid R G (.app g ys))
    (c : conv G (.app f xs) (.app g ys)) : f = g := by
  obtain ⟨h, us, vs, e1, e2, _⟩ := RigidPatternConverse.rigid_same_head all no hv sup hx hy c
  exact (Term.app.inj e1).1.trans (Term.app.inj e2).1.symm

/-- A conversion between two patterns with different head symbols refutes the positive answer. -/
theorem refuted_by_two_heads {R : TRS Nat Nat} (no : NonOmegaOverlapping R) (hv : Legal R)
    {r s : Rule Nat Nat} (hr : r ∈ R) (hs : s ∈ R) {f g : Nat} (ne : f ≠ g)
    {ps qs : List (Term Nat Nat)} (hp : ProperSubterm (.app f ps) r.lhs)
    (hq : ProperSubterm (.app g qs) s.lhs) {a b : Subst Nat Nat}
    (c : conv R (Subst.apply a (.app f ps)) (Subst.apply b (.app g qs))) :
    ¬ AllUnique Nat Nat :=
  RigidPatternConverse.not_allUnique_of_apart no hv hr hs hp hq c
    (fun u => ne (RigidPatternConverse.same_head u).1)

#print axioms no_head_conflict
#print axioms refuted_by_two_heads
#print axioms RigidPatternConverse.distinct_of_apart
#print axioms RigidPatternConverse.not_allUnique_of_apart
#print axioms RigidPatternConverse.unifiable_of_conv
#print axioms RigidPatternConverse.rigid_same_head

end ObservationBoundary.Test.RigidPatternConverseReach
