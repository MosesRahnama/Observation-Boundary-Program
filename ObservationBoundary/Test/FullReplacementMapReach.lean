import ObservationBoundary.Meta.DistinctionBoundary.DistinctionBoundaryCrown

set_option autoImplicit false

open ObservationBoundary Trace
open ObservationBoundary.EqGuardedConfluence
open ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap
open ObservationBoundary.Meta.DistinctionBoundary.FreezePositions

/-!
# Regression checks through the paper-facing import

The examples state the criterion and repair order independently of the
named structures. The two clock tests separate the new case from the old
grouping. The last test family checks the exact declarations and axioms.
-/

namespace ObservationBoundary.Test.FullReplacementMapReach
/-- The criterion as separate conditions for the eleven arguments. -/
theorem criterion (S : Slot → Prop) :
    Confluent S ↔
      ¬ S .eqWL ∧ ¬ S .eqWR ∧ (S .mergeL ↔ S .mergeR) ∧
      (S .recB → S .appR) ∧ (S .recS → S .appL) ∧
      (S .recS → S .appR) ∧ (S .recN → S .delta → S .appR) := by
  refine (confluent_iff S).trans ?_
  constructor
  · intro h
    exact ⟨h.freezeL, h.freezeR, h.paired, h.base, h.left, h.right, h.clock⟩
  · rintro ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, b, c, d, e, f, g⟩

/-- The decision concerns confluence itself. The proof supplies both directions. -/
def confluentDecision (s : Slot → Bool) : Decidable (Confluent (fun i => s i = true)) :=
  decidable_of_iff _ (criterion (fun i => s i = true)).symm

/-- Sum over the two choices at a single position. -/
def countBit (f : Bool → Nat) : Nat := f false + f true

/-- Sum over all assignments. Each argument receives one independent bit. -/
def total (f : (Slot → Bool) → Nat) : Nat :=
  countBit fun d => countBit fun i => countBit fun ml => countBit fun mr =>
  countBit fun al => countBit fun ar => countBit fun b => countBit fun t =>
  countBit fun n => countBit fun el => countBit fun er =>
  f (fun
    | .delta => d | .integrate => i | .mergeL => ml | .mergeR => mr
    | .appL => al | .appR => ar | .recB => b | .recS => t
    | .recN => n | .eqWL => el | .eqWR => er)

/-- A confluent assignment contributes one to the sum. -/
def accepted (s : Slot → Bool) : Nat :=
  letI := confluentDecision s
  if Confluent (fun i => s i = true) then 1 else 0

-- The local budget covers reduction of both sums over 2,048 assignments.
set_option maxHeartbeats 1200000 in
/-- The count in Section 10.1 follows by kernel reduction. -/
theorem map_counts : total (fun _ => 1) = 2048 ∧ total accepted = 120 := ⟨rfl, rfl⟩

#check @criterion
#print axioms criterion
#check @confluentDecision
#print axioms confluentDecision
#check @countBit
#print axioms countBit
#check @total
#print axioms total
#check @accepted
#print axioms accepted
#check @map_counts
#print axioms map_counts

end ObservationBoundary.Test.FullReplacementMapReach

example (S : Slot → Prop) :
    Confluent S ↔
      ¬ S .eqWL ∧ ¬ S .eqWR ∧ (S .mergeL ↔ S .mergeR) ∧
      (S .recB → S .appR) ∧ (S .recS → S .appL) ∧
      (S .recS → S .appR) ∧ (S .recN → S .delta → S .appR) :=
  ObservationBoundary.Test.FullReplacementMapReach.criterion S

example (S T : Slot → Prop) (hc : Confluent T)
    (keeps : ∀ i, i ≠ .eqWL → i ≠ .eqWR → S i → T i) :
    ∀ i, repair S i → T i := by
  apply repair_least hc
  intro i h
  cases i <;> first | exact False.elim h | exact keeps _ (by intro e; cases e) (by intro e; cases e) h

example : Confluent (fun i => i = .recN) := clock_alone_confluent
example : ¬ Confluent (fun i => i = .recN ∨ i = .delta) := clock_delta_not_confluent
example : ¬ Confluent (fun i => i = .mergeL) := by
  intro h
  have bad := (merge_paired h).mp rfl
  cases bad

example : ¬ Confluent (fun i => i = .mergeR) := by
  intro h
  have bad := (merge_paired h).mpr rfl
  cases bad

example : Confluent (fun i => i = .recB ∨ i = .appR) := by
  apply (confluent_iff _).mpr
  constructor
  · rintro (h | h) <;> cases h
  · rintro (h | h) <;> cases h
  · constructor <;> rintro (h | h) <;> cases h
  · exact fun _ => .inr rfl
  · rintro (h | h) <;> cases h
  · rintro (h | h) <;> cases h
  · rintro (h | h) <;> cases h

example (P : CtorPos → Prop) :
    ConfluentOnPos P EqGuardedStep ↔
      (¬ P .eqW ∧ (P .recD → P .appL) ∧ (P .recD → P .appR)) :=
  grouped_corollary P

#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Path
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Path
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Confluent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.move_sub_full
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.move_sub_full
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.terminating
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.terminating
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.root_join
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.root_join
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.local_join
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.local_join
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.confluent_of_admissible
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.confluent_of_admissible
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.equality_frozen
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.equality_frozen
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.merge_paired
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.merge_paired
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.base_requires_right
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.base_requires_right
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.step_requires_both
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.step_requires_both
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_requires_right
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_requires_right
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.confluent_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.confluent_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Submap
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Submap
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.freeze
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.freeze
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Closed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Closed
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_extends
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_extends
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_closed
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_closed
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_least
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_least
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_monotone
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_monotone
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_idempotent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.saturate_idempotent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_confluent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_extends
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_extends
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_least
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_least
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_monotone
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_monotone
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repaired_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repaired_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_idempotent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.repair_idempotent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_alone_confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_alone_confluent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_delta_not_confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.clock_delta_not_confluent
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.step_only_changes
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.step_only_changes
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.no_left_inverse
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.no_left_inverse
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expand
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expand
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_step_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_step_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_path_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_path_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_confluence_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.expanded_confluence_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.split_corollary
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.split_corollary
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.grouped_corollary
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.grouped_corollary
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.constructor_corollary
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.constructor_corollary
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.split_repair_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.split_repair_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.grouped_repair_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.grouped_repair_iff
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.delta
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.delta
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.integrate
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.integrate
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.mergeL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.mergeL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.mergeR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.mergeR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.appL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.appL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.appR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.appR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recB
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recB
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recS
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recS
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recN
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.recN
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.eqWL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.eqWL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.eqWR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Slot.eqWR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.root
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.root
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.delta
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.delta
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.integrate
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.integrate
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.mergeL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.mergeL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.mergeR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.mergeR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.appL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.appL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.appR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.appR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recB
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recB
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recS
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recS
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recN
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.recN
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.eqWL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.eqWL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.eqWR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Move.eqWR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.mk
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.mk
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.freezeL
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.freezeL
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.freezeR
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.freezeR
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.paired
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.paired
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.base
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.base
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.left
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.left
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.right
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.right
#check @ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.clock
#print axioms ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap.Admissible.clock
#check @ObservationBoundary.Meta.DistinctionBoundary.DistinctionBoundaryCrown.full_replacement_map_crown
#print axioms ObservationBoundary.Meta.DistinctionBoundary.DistinctionBoundaryCrown.full_replacement_map_crown
