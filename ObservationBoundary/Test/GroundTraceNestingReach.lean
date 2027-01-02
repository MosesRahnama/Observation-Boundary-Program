import ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

set_option autoImplicit false

namespace ObservationBoundary.Test.GroundTraceNestingReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting

def wrap (t : T) : T := .app 2 [t]
def erase : Rule Nat Nat := ⟨wrap (.var 0),.var 0,rfl⟩
def inst (t : T) : Rule Nat Nat := ⟨wrap t,t,rfl⟩

theorem pair : Nested [inst (wrap (atom 0)),inst (atom 0)] := by
  refine ⟨_,List.mem_cons_self ..,inst (atom 0),by simp,?_⟩
  exact ⟨2,[wrap (atom 0)],_,rfl,List.mem_cons_self ..,.refl _⟩

theorem used_inst {a : T} (h : Ground a) : Used [erase] (inst a) := by
  refine ⟨?_,h,erase,by simp,fun _ => a,rfl,rfl⟩
  intro v hx
  obtain ⟨b,m,n⟩ := VarOccurs.app_inv hx
  obtain rfl := List.mem_singleton.mp m
  exact h v n

theorem eligible : NonOmegaOverlapping [erase] := by
  intro r hr s hs q st ap _
  obtain rfl := List.mem_singleton.mp hr
  obtain rfl := List.mem_singleton.mp hs
  change Subterm q (.app 2 [.var 0]) at st
  cases st with
  | refl => exact ⟨rfl,rfl⟩
  | arg h sub =>
    obtain rfl := List.mem_singleton.mp h
    rw [sub.eq_of_var] at ap
    cases ap

theorem nesting_without_failure :
    Nested [inst (wrap (atom 0)),inst (atom 0)] ∧
    Support [erase] [inst (wrap (atom 0)),inst (atom 0)] ∧
    accepts [erase] [wrap (atom 0), atom 1] = false := by
  have hg : Ground (atom 0) := by
    intro x hx
    cases hx with | arg he _ => simp at he
  have h := used_inst hg
  refine ⟨pair,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact used_inst h.1
    · exact h
  · have absent : follow [erase] (atom 0) [wrap (atom 0),atom 1] (atom 1) = false := by decide
    simp [accepts,absent]

theorem bounds (R : Rules) (ts : List T) (h : accepts R ts = true) :
    3 ≤ ts.length ∧ ∃ G, Record R (atom 0) ts (atom 1) G ∧
      G.length = ts.length ∧ Nested G := ⟨length_bound h,supported h⟩

end ObservationBoundary.Test.GroundTraceNestingReach

#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Used
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Support
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Nested
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.fixed
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.instance_step
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Record
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.record
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.recorded
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.include_step
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.deterministic
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.hub_ground
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.antichain
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.locate
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.variable_origin
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.required
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.forced
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.supported
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.step_to_atom
#check @ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.length_bound
#check @ObservationBoundary.Test.GroundTraceNestingReach.wrap
#check @ObservationBoundary.Test.GroundTraceNestingReach.erase
#check @ObservationBoundary.Test.GroundTraceNestingReach.inst
#check @ObservationBoundary.Test.GroundTraceNestingReach.pair
#check @ObservationBoundary.Test.GroundTraceNestingReach.used_inst
#check @ObservationBoundary.Test.GroundTraceNestingReach.eligible
#check @ObservationBoundary.Test.GroundTraceNestingReach.nesting_without_failure
#check @ObservationBoundary.Test.GroundTraceNestingReach.bounds

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Used
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Support
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Nested
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.instance_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.Record
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.record
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.recorded
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.include_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.deterministic
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.hub_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.antichain
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.locate
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.variable_origin
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.required
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.forced
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.supported
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.step_to_atom
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting.length_bound
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.wrap
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.erase
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.inst
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.pair
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.used_inst
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.eligible
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.nesting_without_failure
#print axioms ObservationBoundary.Test.GroundTraceNestingReach.bounds
