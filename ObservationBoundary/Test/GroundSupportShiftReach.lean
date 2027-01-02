import ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift

set_option autoImplicit false

namespace ObservationBoundary.Test.GroundSupportShiftReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

def dup : Entry := ⟨.app 4 [.var 0,.var 0],.app 5 [.var 0,.var 0,.var 0],rfl⟩
def inner : Entry := ⟨atom 3,atom 2,rfl⟩
def before : Entry := instanceOf dup (fun _ => atom 3)
def after : Entry := instanceOf dup (fun _ => atom 2)
def base : Rules := [dup,inner]

theorem closed (i : Nat) : Ground (atom i) := by
  intro v h
  cases h with | arg m _ => simp at m

theorem var_ok : Legal base := by
  rw [← legal_iff]
  simp [legalB,base,dup,inner,atom,Term.varOccurrences]

theorem active (i : Nat) : Used base (instanceOf dup (fun _ => atom i)) :=
  supported_instance (by simp [base]) var_ok _ (fun _ _ => closed i)

theorem inner_ok : Used base inner :=
  ⟨closed _,closed _,inner,by simp [base],Term.var,rfl,rfl⟩

theorem equality (x y : T) :
    conv [before,inner] x y ↔ conv [after,inner] x y := by
  have e : conv [inner] (atom 3) (atom 2) :=
    mem_eq (a := inner) (by simp) (closed _) (closed _)
  have sub : Support base [inner] := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact inner_ok
  have l : conv [inner] before.lhs after.lhs :=
    conv_apply_pointwise (s := fun _ => atom 3) (s' := fun _ => atom 2) dup.lhs (fun _ _ => e)
  have u : conv [inner] before.rhs after.rhs :=
    conv_apply_pointwise (s := fun _ => atom 3) (s' := fun _ => atom 2) dup.rhs (fun _ _ => e)
  exact ⟨change_one (active 3) (active 2) sub l u,change_one (active 2) (active 3) sub l.symm u.symm⟩

theorem still_connects : conv [after,inner] before.lhs before.rhs :=
  (equality _ _).mp (mem_eq (a := before) (by simp) (active 3).1 (active 3).2.1)

theorem least_control {R G : Rules} (h : Least R G) (a : Entry) (ha : a ∈ G) :
    G.Nodup ∧ ¬ conv (G.erase a) a.lhs a.rhs := ⟨nodup h,irredundant h ha⟩

end ObservationBoundary.Test.GroundSupportShiftReach

#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Entry
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Presents
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Least
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.from_path
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.minimum
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.mem_eq
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate_step
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.transport
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.cut
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.survives
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.irredundant
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.nodup
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_loop
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_cycle
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.tail_up
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.change_one
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.same_conversion
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.exchange
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.new_source
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.instanceOf
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.ground_apply
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.supported_instance
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.shift
#check @ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.collision_free
#check @ObservationBoundary.Test.GroundSupportShiftReach.dup
#check @ObservationBoundary.Test.GroundSupportShiftReach.inner
#check @ObservationBoundary.Test.GroundSupportShiftReach.before
#check @ObservationBoundary.Test.GroundSupportShiftReach.after
#check @ObservationBoundary.Test.GroundSupportShiftReach.base
#check @ObservationBoundary.Test.GroundSupportShiftReach.closed
#check @ObservationBoundary.Test.GroundSupportShiftReach.var_ok
#check @ObservationBoundary.Test.GroundSupportShiftReach.active
#check @ObservationBoundary.Test.GroundSupportShiftReach.inner_ok
#check @ObservationBoundary.Test.GroundSupportShiftReach.equality
#check @ObservationBoundary.Test.GroundSupportShiftReach.still_connects
#check @ObservationBoundary.Test.GroundSupportShiftReach.least_control

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Presents
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.Least
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.from_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.minimum
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.mem_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.simulate
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.transport
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.cut
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.survives
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.irredundant
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.nodup
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_loop
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.no_cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.tail_up
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.change_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.same_conversion
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.exchange
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.new_source
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.instanceOf
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.ground_apply
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.supported_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.shift
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift.collision_free
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.dup
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.inner
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.before
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.after
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.base
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.closed
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.var_ok
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.active
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.inner_ok
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.equality
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.still_connects
#print axioms ObservationBoundary.Test.GroundSupportShiftReach.least_control
