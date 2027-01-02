import ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

set_option autoImplicit false

namespace ObservationBoundary.Test.GroundWitnessCheckReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

def send (a b : Nat) : Rule Nat Nat where
  lhs := atom a
  rhs := atom b
  lhs_isApp := rfl

def fork : Rules := [send 2 0,send 2 1]
def oneWay : Rules := [send 2 0]
def unbound : Rule Nat Nat where
  lhs := atom 2
  rhs := .var 0
  lhs_isApp := rfl

theorem two_directions : follow fork (atom 0) [atom 2,atom 1] (atom 1) = true := by
  decide

theorem context : step oneWay (.app 3 [atom 4,.app 3 [atom 2]])
    (.app 3 [atom 4,.app 3 [atom 0]]) = true := by decide

theorem two_slots : step oneWay (.app 3 [atom 2,atom 2]) (.app 3 [atom 0,atom 0]) = false := by
  decide

theorem reject_extra : legalB [unbound] = false := by
  simp [legalB,unbound,atom,Term.varOccurrences]
theorem reject_open : allGround [atom 0,.var 0] = false := by
  simp [allGround,atom,Term.varOccurrences]
theorem reject_endpoint : inert [send 0 1] 0 = false := by decide
theorem reject_gap : follow oneWay (atom 0) [atom 2,atom 1] (atom 1) = false := by decide

theorem failed_condition :
    FiniteRationalUnification.nonOmegaDecision fork = false ∧
    legalB fork = true ∧ inert fork 0 = true ∧ inert fork 1 = true ∧
    allGround [atom 2,atom 1] = true ∧ accepts fork [atom 2,atom 1] = false := by
  have no : FiniteRationalUnification.nonOmegaDecision fork = false := by decide
  have yes : legalB fork = true := by simp [legalB,fork,send,atom,Term.varOccurrences]
  have ground : allGround [atom 2,atom 1] = true := by simp [allGround,atom,Term.varOccurrences]
  exact ⟨no,yes,by decide,by decide,ground,by simp [accepts,no]⟩

theorem eligible_control :
    FiniteRationalUnification.nonOmegaDecision oneWay = true ∧ legalB oneWay = true ∧
    accepts oneWay [atom 2,atom 1] = false := by
  exact ⟨by decide,by simp [legalB,oneWay,send,atom,Term.varOccurrences],by simp [accepts,reject_gap]⟩

theorem iff_ground (R : Rules) (ts : List T) :
    accepts R ts = true ↔ NonOmegaOverlapping R ∧ DistinguishingExtension.Legal R ∧
    NormalForm R (atom 0) ∧ NormalForm R (atom 1) ∧
    MinimalRootConversion.Path R (atom 0) ts (atom 1) ∧ ∀ t ∈ ts, Ground t :=
  accepts_iff _ _

end ObservationBoundary.Test.GroundWitnessCheckReach

#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.T
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.Rules
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_sound
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_at
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.children
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.stepFuel
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.sound
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.complete
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_snoc
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legalB
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legal_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.allGround
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.ground_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.all_reject_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.family_failure
#check @ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepted_failure
#check @ObservationBoundary.Test.GroundWitnessCheckReach.send
#check @ObservationBoundary.Test.GroundWitnessCheckReach.fork
#check @ObservationBoundary.Test.GroundWitnessCheckReach.oneWay
#check @ObservationBoundary.Test.GroundWitnessCheckReach.unbound
#check @ObservationBoundary.Test.GroundWitnessCheckReach.two_directions
#check @ObservationBoundary.Test.GroundWitnessCheckReach.context
#check @ObservationBoundary.Test.GroundWitnessCheckReach.two_slots
#check @ObservationBoundary.Test.GroundWitnessCheckReach.reject_extra
#check @ObservationBoundary.Test.GroundWitnessCheckReach.reject_open
#check @ObservationBoundary.Test.GroundWitnessCheckReach.reject_endpoint
#check @ObservationBoundary.Test.GroundWitnessCheckReach.reject_gap
#check @ObservationBoundary.Test.GroundWitnessCheckReach.failed_condition
#check @ObservationBoundary.Test.GroundWitnessCheckReach.eligible_control
#check @ObservationBoundary.Test.GroundWitnessCheckReach.iff_ground

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.T
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.Rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.one_at
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.children
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.stepFuel
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.complete
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.step_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.adjacent_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_snoc
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.follow_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legalB
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.legal_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.inert_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.allGround
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.ground_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepts_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.all_reject_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.family_failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck.accepted_failure
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.send
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.fork
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.oneWay
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.unbound
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.two_directions
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.context
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.two_slots
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.reject_extra
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.reject_open
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.reject_endpoint
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.reject_gap
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.failed_condition
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.eligible_control
#print axioms ObservationBoundary.Test.GroundWitnessCheckReach.iff_ground
