import ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement

set_option autoImplicit false

namespace ObservationBoundary.Test.SpineReplacementReach
open ObservationBoundary.Meta.DistinctionBoundary
open ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap (Slot)
open ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement

def bit (f : Bool → Nat) := f false + f true

def count (f : (Slot → Bool) → Nat) : Nat :=
  bit fun d => bit fun i => bit fun ml => bit fun mr => bit fun al => bit fun ar =>
  bit fun b => bit fun t => bit fun n => bit fun el => bit fun er =>
    f (fun
      | .delta => d | .integrate => i | .mergeL => ml | .mergeR => mr
      | .appL => al | .appR => ar | .recB => b | .recS => t | .recN => n
      | .eqWL => el | .eqWR => er)

def enabled (p : Slot → Bool) (s : Slot) := p s = true

def decreases (p : Slot → Bool) : Decidable (Falls Empty (enabled p)) := by
  letI : Decidable (SpineOnly (enabled p)) := by unfold SpineOnly enabled; infer_instance
  exact decidable_of_iff _ (falls_iff Empty (enabled p)).symm

def freeDecision (p : Slot → Bool) : Decidable (FreeConfluent Empty (enabled p)) := by
  letI : Decidable (Propagates (enabled p)) := by unfold Propagates enabled; infer_instance
  exact decidable_of_iff _ (free_iff Empty (enabled p)).symm

def guardedDecision (p : Slot → Bool) : Decidable (FullReplacementMap.Confluent (enabled p)) := by
  letI := freeDecision p
  letI (i : Slot) : Decidable (enabled p i) := inferInstanceAs (Decidable (p i = true))
  exact decidable_of_iff _ (full_iff Empty (enabled p)).symm

def joint (p : Slot → Bool) :=
  letI := decreases p
  letI := guardedDecision p
  if FullReplacementMap.Confluent (enabled p) ∧ Falls Empty (enabled p) then 1 else 0

def freeJoint (p : Slot → Bool) :=
  letI := decreases p
  letI := freeDecision p
  if FreeConfluent Empty (enabled p) ∧ Falls Empty (enabled p) then 1 else 0

def freeOnly (p : Slot → Bool) :=
  letI := freeDecision p
  if FreeConfluent Empty (enabled p) then 1 else 0

def guarded (p : Slot → Bool) :=
  letI := guardedDecision p
  if FullReplacementMap.Confluent (enabled p) then 1 else 0

def dropOnly (p : Slot → Bool) :=
  letI := decreases p
  if Falls Empty (enabled p) then 1 else 0

set_option maxHeartbeats 1600000 in
theorem guarded_counts :
    count (fun _ => 1) = 2048 ∧ count guarded = 120 ∧ count dropOnly = 128 ∧ count joint = 12 :=
  ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
theorem projected_counts : count freeOnly = 960 ∧ count freeJoint = 96 := ⟨rfl,rfl⟩

theorem clock_only : FullReplacementMap.Confluent (fun s => s = .recN) ∧
    ¬ Falls Empty (fun s => s = .recN) := by
  constructor
  · apply FullReplacementMap.confluent_iff _ |>.mpr
    constructor <;> simp
  · rw [falls_iff]
    exact fun h => h.2.2.2 rfl

theorem base_only : ¬ FullReplacementMap.Confluent (fun s => s = .recB) ∧
    Falls Empty (fun s => s = .recB) := by
  rw [FullReplacementMap.confluent_iff, falls_iff]
  constructor
  · intro h
    cases h.base rfl
  · simp [SpineOnly]

end ObservationBoundary.Test.SpineReplacementReach

#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Red
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Many
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.FreeConfluent
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Weight
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Falls
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.SpineOnly
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Propagates
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_context
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.termination
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_spine
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner_stop
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.falls_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.unit_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.root_peak
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.symm
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.map
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.local_peak
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.reaches_wrap
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.forced
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.propagate_of_confluent
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.free_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.full_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.common_iff
#check @ObservationBoundary.Test.SpineReplacementReach.bit
#check @ObservationBoundary.Test.SpineReplacementReach.count
#check @ObservationBoundary.Test.SpineReplacementReach.enabled
#check @ObservationBoundary.Test.SpineReplacementReach.decreases
#check @ObservationBoundary.Test.SpineReplacementReach.freeDecision
#check @ObservationBoundary.Test.SpineReplacementReach.guardedDecision
#check @ObservationBoundary.Test.SpineReplacementReach.joint
#check @ObservationBoundary.Test.SpineReplacementReach.freeJoint
#check @ObservationBoundary.Test.SpineReplacementReach.freeOnly
#check @ObservationBoundary.Test.SpineReplacementReach.guarded
#check @ObservationBoundary.Test.SpineReplacementReach.dropOnly
#check @ObservationBoundary.Test.SpineReplacementReach.guarded_counts
#check @ObservationBoundary.Test.SpineReplacementReach.projected_counts
#check @ObservationBoundary.Test.SpineReplacementReach.clock_only
#check @ObservationBoundary.Test.SpineReplacementReach.base_only

#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Red
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Many
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.FreeConfluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Weight
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Falls
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.SpineOnly
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Propagates
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_context
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.termination
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_spine
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner_stop
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.falls_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.unit_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.root_peak
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.symm
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.map
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.local_peak
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.reaches_wrap
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.forced
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.propagate_of_confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.free_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.full_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.common_iff
#print axioms ObservationBoundary.Test.SpineReplacementReach.bit
#print axioms ObservationBoundary.Test.SpineReplacementReach.count
#print axioms ObservationBoundary.Test.SpineReplacementReach.enabled
#print axioms ObservationBoundary.Test.SpineReplacementReach.decreases
#print axioms ObservationBoundary.Test.SpineReplacementReach.freeDecision
#print axioms ObservationBoundary.Test.SpineReplacementReach.guardedDecision
#print axioms ObservationBoundary.Test.SpineReplacementReach.joint
#print axioms ObservationBoundary.Test.SpineReplacementReach.freeJoint
#print axioms ObservationBoundary.Test.SpineReplacementReach.freeOnly
#print axioms ObservationBoundary.Test.SpineReplacementReach.guarded
#print axioms ObservationBoundary.Test.SpineReplacementReach.dropOnly
#print axioms ObservationBoundary.Test.SpineReplacementReach.guarded_counts
#print axioms ObservationBoundary.Test.SpineReplacementReach.projected_counts
#print axioms ObservationBoundary.Test.SpineReplacementReach.clock_only
#print axioms ObservationBoundary.Test.SpineReplacementReach.base_only
