import ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap

set_option autoImplicit false

/-!
# The least repair of every replacement map

The order is inclusion. Equality inputs must stay frozen. After their
removal one pass adds exactly the required merge and application inputs.
All laws are pointwise. Only the final function-level statement needs
extensionality.
-/

namespace ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap

/-- Pointwise inclusion of permissions. -/
def Submap (S T : Slot → Prop) : Prop := ∀ p, S p → T p

/-- Both equality inputs are excluded. -/
def freeze (S : Slot → Prop) : Slot → Prop
  | .eqWL | .eqWR => False
  | p => S p

/-- One pass adds the other merge input and the forced application inputs. -/
def saturate (S : Slot → Prop) : Slot → Prop
  | .mergeL | .mergeR => S .mergeL ∨ S .mergeR
  | .appL => S .appL ∨ S .recS
  | .appR => S .appR ∨ S .recB ∨ S .recS ∨ (S .recN ∧ S .delta)
  | p => S p

/-- Closure under the positive implications, independently of equality. -/
def Closed (S : Slot → Prop) : Prop := Admissible (freeze S)

/-- Remove exactly the two forbidden inputs before extending the other permissions. -/
def repair (S : Slot → Prop) := saturate (freeze S)

variable {S T : Slot → Prop}

theorem saturate_extends (S : Slot → Prop) : Submap S (saturate S) := by
  intro p h
  cases p
  · exact h
  · exact h
  · exact .inl h
  · exact .inr h
  · exact .inl h
  · exact .inl h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h

theorem saturate_closed (S : Slot → Prop) : Closed (saturate S) :=
  ⟨id, id, Iff.rfl, fun b => .inr (.inl b), fun s => .inr s,
    fun s => .inr (.inr (.inl s)), fun n d => .inr (.inr (.inr ⟨n, d⟩))⟩

/-- Least extension satisfying every positive dependency. -/
theorem saturate_least (sub : Submap S T) (ok : Closed T) : Submap (saturate S) T := by
  intro p h
  cases p
  · exact sub _ h
  · exact sub _ h
  · exact h.elim (sub .mergeL) (fun r => ok.paired.mpr (sub .mergeR r))
  · exact h.elim (fun l => ok.paired.mp (sub .mergeL l)) (sub .mergeR)
  · exact h.elim (sub .appL) (fun s => ok.left (sub .recS s))
  · rcases h with h | h | h | ⟨n, d⟩
    · exact sub .appR h
    · exact ok.base (sub .recB h)
    · exact ok.right (sub .recS h)
    · exact ok.clock (sub .recN n) (sub .delta d)
  · exact sub _ h
  · exact sub _ h
  · exact sub _ h
  · exact sub _ h
  · exact sub _ h

theorem saturate_monotone (sub : Submap S T) : Submap (saturate S) (saturate T) :=
  saturate_least (fun p h => saturate_extends T p (sub p h)) (saturate_closed T)

theorem saturate_idempotent (S : Slot → Prop) (p : Slot) :
    saturate (saturate S) p ↔ saturate S p :=
  ⟨saturate_least (fun _ h => h) (saturate_closed S) p, saturate_extends _ p⟩

/-- Relation: Move. Property: confluence of the repair for all requests. -/
theorem repair_confluent (S : Slot → Prop) : Confluent (repair S) :=
  (confluent_iff _).mpr
    ⟨id, id, Iff.rfl, fun b => .inr (.inl b), fun s => .inr s,
      fun s => .inr (.inr (.inl s)), fun n d => .inr (.inr (.inr ⟨n, d⟩))⟩

theorem repair_extends (S : Slot → Prop) : Submap (freeze S) (repair S) :=
  saturate_extends _

/-- Relation: Move. Property: leastness among confluent maps containing
all requested positions outside the two equality inputs. -/
theorem repair_least (hc : Confluent T) (sub : Submap (freeze S) T) :
    Submap (repair S) T := by
  have ok := (confluent_iff T).mp hc
  exact saturate_least sub ⟨id, id, ok.paired, ok.base, ok.left, ok.right, ok.clock⟩

theorem repair_monotone (sub : Submap S T) : Submap (repair S) (repair T) := by
  apply saturate_monotone
  intro p h
  cases p <;> first | exact sub _ h | exact h

/-- A policy is fixed by repair precisely if its full relation is confluent. -/
theorem repaired_iff (S : Slot → Prop) : (∀ p, repair S p ↔ S p) ↔ Confluent S := by
  constructor
  · intro e
    have ok := (confluent_iff _).mp (repair_confluent S)
    exact (confluent_iff S).mpr
      ⟨fun h => ok.freezeL ((e _).mpr h), fun h => ok.freezeR ((e _).mpr h),
       (e .mergeL).symm.trans (ok.paired.trans (e .mergeR)),
       fun h => (e _).mp (ok.base ((e _).mpr h)),
       fun h => (e _).mp (ok.left ((e _).mpr h)),
       fun h => (e _).mp (ok.right ((e _).mpr h)),
       fun n d => (e _).mp (ok.clock ((e _).mpr n) ((e _).mpr d))⟩
  · intro hc p
    have ok := (confluent_iff S).mp hc
    constructor
    · apply repair_least hc _ p
      intro i h
      cases i <;> first | exact h | exact h.elim
    · intro h
      apply repair_extends S p
      cases p <;> first | exact h | exact ok.freezeL h | exact ok.freezeR h

theorem repair_idempotent (S : Slot → Prop) (p : Slot) :
    repair (repair S) p ↔ repair S p :=
  (repaired_iff _).mpr (repair_confluent S) p

/-- An open clock with a frozen successor places no demand on application. -/
theorem clock_alone_confluent : Confluent (fun i => i = .recN) := by
  apply (confluent_iff _).mpr
  constructor
  · intro h; cases h
  · intro h; cases h
  · constructor <;> intro h <;> cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro _ h; cases h

/-- Adding the successor position alone to the clock destroys confluence. -/
theorem clock_delta_not_confluent : ¬ Confluent (fun i => i = .recN ∨ i = .delta) := by
  intro h
  rcases clock_requires_right h (.inl rfl) (.inr rfl) with e | e <;> cases e

/-- The step input alone loses confluence and its repair contains both copies. -/
theorem step_only_changes :
    ¬ Confluent (fun i => i = .recS) ∧
    repair (fun i => i = .recS) .appL ∧ repair (fun i => i = .recS) .appR := by
  refine ⟨?_, .inr rfl, .inr (.inr (.inl rfl))⟩
  intro h
  have bad := (step_requires_both h rfl).1
  cases bad

/-- An inverse would identify a step-only request with its larger repair. -/
theorem no_left_inverse :
    ¬ ∃ undo : (Slot → Prop) → (Slot → Prop), ∀ S, undo (repair S) = S := by
  rintro ⟨undo, inv⟩
  let seed : Slot → Prop := fun i => i = .recS
  have idem : repair (repair seed) = repair seed :=
    funext fun p => propext (repair_idempotent seed p)
  have eq : repair seed = seed :=
    (inv (repair seed)).symm.trans ((congrArg undo idem).trans (inv seed))
  have h : repair seed .appL := step_only_changes.2.1
  rw [eq] at h
  cases h

end ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap
