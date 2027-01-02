import ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport

set_option autoImplicit false

namespace ObservationBoundary.Test.LeastGroundSupportReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport

def single : Entry := ⟨atom 2,atom 0,rfl⟩
def original : Rules := [single]

theorem actual : Step original (atom 2) (atom 0) :=
  .root ⟨single,by simp [original],Term.var,rfl,rfl⟩

theorem stop : NormalForm original (atom 0) := (inert_iff _).mp (by decide)

theorem endpoint_drop : weight original (atom 0) < weight original (atom 2) := by
  rw [zero_iff.mpr stop]
  exact Nat.pos_of_ne_zero (fun h => (zero_iff.mp h) _ actual)

def tower : Nat → T
  | 0 => atom 0
  | n + 1 => .app 3 [tower n]

theorem towers (n : Nat) : NormalForm original (tower n) := by
  induction n with
  | zero => exact stop
  | succ n ih =>
    intro y st
    rw [tower] at st
    rcases Step.app_inv st with ⟨r,hr,s,eq,_⟩|⟨pre,post,u,v,eq,_,step⟩
    · obtain rfl := List.mem_singleton.mp hr
      cases eq
    · have h : u ∈ [tower n] := by rw [eq];simp
      obtain rfl := List.mem_singleton.mp h
      exact ih v step

theorem larger_is_cheaper (n : Nat) :
    weight original (.app 4 [tower (n+1)]) < weight original (.app 4 [atom 2]) := by
  refine cost_context [] [] 4 ?_
  rw [zero_iff.mpr (towers (n+1)),← zero_iff.mpr stop]
  exact endpoint_drop

theorem all_recordings {R G : Rules} {ts} (h : accepts R ts = true)
    (trace : Record R (atom 0) ts (atom 1) G) : 3 ≤ G.toFinset.card :=
  rule_bound h trace

theorem inner_excluded {R G : Rules} (o : Optimal R G)
    (hv : Legal R) (hn : NonOmegaOverlapping R)
    {a b : Entry} (ha : a ∈ G) (hb : b ∈ G) (sub : ProperSubterm b.lhs a.lhs)
    {z : T} (gz : Ground z) (nz : NormalForm R z) :
    ¬ conv (G.erase a) b.lhs z := no_normal_representative o hv hn ha hb sub gz nz

end ObservationBoundary.Test.LeastGroundSupportReach

#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.Optimal
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.optimum
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.zero_iff
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.cost_context
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.app_ground
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.drop_at_subterm
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.sum_drop
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subst_drop
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.local_minimum
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subterm_minimum
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.nested_minimum
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.no_normal_representative
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.active_target
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.endpoint
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.third_rule
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.minimum_three
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.different_rules
#check @ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.rule_bound
#check @ObservationBoundary.Test.LeastGroundSupportReach.single
#check @ObservationBoundary.Test.LeastGroundSupportReach.original
#check @ObservationBoundary.Test.LeastGroundSupportReach.actual
#check @ObservationBoundary.Test.LeastGroundSupportReach.stop
#check @ObservationBoundary.Test.LeastGroundSupportReach.endpoint_drop
#check @ObservationBoundary.Test.LeastGroundSupportReach.tower
#check @ObservationBoundary.Test.LeastGroundSupportReach.towers
#check @ObservationBoundary.Test.LeastGroundSupportReach.larger_is_cheaper
#check @ObservationBoundary.Test.LeastGroundSupportReach.all_recordings
#check @ObservationBoundary.Test.LeastGroundSupportReach.inner_excluded

#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.Optimal
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.optimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.zero_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.cost_context
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.app_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.drop_at_subterm
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.sum_drop
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subst_drop
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.local_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.subterm_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.nested_minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.no_normal_representative
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.active_target
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.endpoint
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.third_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.minimum_three
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.different_rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport.rule_bound
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.single
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.original
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.actual
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.stop
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.endpoint_drop
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.tower
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.towers
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.larger_is_cheaper
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.all_recordings
#print axioms ObservationBoundary.Test.LeastGroundSupportReach.inner_excluded
