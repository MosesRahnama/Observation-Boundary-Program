import ObservationBoundary.Meta.UniqueNormalization.RigidObservations

set_option autoImplicit false

namespace ObservationBoundary.Test.RigidObservationsReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open GroundWitnessCheck GroundTraceNesting GroundSupportShift
open RigidObservations FiniteGroundStages SubtermCongruenceClosure

theorem no_clash {R G : Rules}
    (ok : Consistent R G (stage G (bank G).length)) : ¬ Clash R G := by
  rintro ⟨x,y,m,n,_,eq,ne⟩
  exact ne (ok x y m n (eq _ (saturated G)))

theorem reject_applications {R G : Rules}
    (app : ∀ r ∈ R, r.rhs.isApp = true)
    (ok : Consistent R G (stage G (bank G).length)) : acceptSupport R G = false := by
  cases e : acceptSupport R G with
  | false => rfl
  | true => exact (no_clash ok (noncollapsing e app)).elim

theorem initial_separation {R G : Rules} (sup : Support R G)
    (hn : NonOmegaOverlapping R) (hv : DistinguishingExtension.Legal R)
    {a b p q : Entry} {σ τ : Subst Nat Nat}
    (hp : p ∈ R) (hq : q ∈ R) (ha : a ∈ G) (hb : b ∈ G)
    (l : a.lhs = Subst.apply σ p.lhs) (r : b.lhs = Subst.apply τ q.lhs)
    (ne : p ≠ q) : shape (stage G 0) a.lhs ≠ shape (stage G 0) b.lhs :=
  fun e => ne (recover (initial sup hn hv) hn hp hq ha hb l r e).1

end ObservationBoundary.Test.RigidObservationsReach

#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Rigid
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.shape
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Consistent
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.decoder
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expand
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Records
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.below
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.depth
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expands
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Children
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.component
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.exposed
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.overlap
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.known
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.read_variable
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.recover
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.initial
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.proper_exclusion
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Projection
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.projection
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Clash
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.obstruction
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.noncollapsing
#check @ObservationBoundary.Meta.UniqueNormalization.RigidObservations.needs_entry
#check @ObservationBoundary.Test.RigidObservationsReach.no_clash
#check @ObservationBoundary.Test.RigidObservationsReach.reject_applications
#check @ObservationBoundary.Test.RigidObservationsReach.initial_separation

#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Rigid
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.shape
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Consistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.decoder
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expand
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Records
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.below
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.depth
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expands
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Children
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.component
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.exposed
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.known
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.read_variable
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.recover
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.proper_exclusion
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Projection
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.projection
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.noncollapsing
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.needs_entry
#print axioms ObservationBoundary.Test.RigidObservationsReach.no_clash
#print axioms ObservationBoundary.Test.RigidObservationsReach.reject_applications
#print axioms ObservationBoundary.Test.RigidObservationsReach.initial_separation
