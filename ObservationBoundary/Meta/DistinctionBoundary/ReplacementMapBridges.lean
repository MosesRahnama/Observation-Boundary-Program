import ObservationBoundary.Meta.DistinctionBoundary.FullReplacementRepair
import ObservationBoundary.Meta.DistinctionBoundary.MergePositionSplit

set_option autoImplicit false

open ObservationBoundary Trace
open ObservationBoundary.EqGuardedConfluence
open ObservationBoundary.Meta.DistinctionBoundary.FreezePositions
open Relation (ReflTransGen)

/-!
# Earlier policies as instances of arbitrary replacement maps

The grouped selections share the three recursor inputs and both equality
inputs. The intermediate selection has a separate right merge permission.
The nullary symbol has no slot. The statements compare actual steps and
repairs on all arguments, including inactive ones.
-/

namespace ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap

/-- Expand the intermediate policy into eleven independent slots. -/
def expand (P : CtorPos → Prop) (right : Prop) : Slot → Prop
  | .delta => P .delta
  | .integrate => P .integrate
  | .mergeL => P .merge
  | .mergeR => right
  | .appL => P .appL
  | .appR => P .appR
  | .recB | .recS | .recN => P .recD
  | .eqWL | .eqWR => P .eqW

/-- The earlier one-step relation is exactly the corresponding instance. -/
theorem expanded_step_iff (P : CtorPos → Prop) (right : Prop) (a b : Trace) :
    Move (expand P right) a b ↔ MergePositionSplit.SplitStep P right a b := by
  constructor
  · intro h
    induction h with
    | root e => exact .root e
    | delta h _ ih => exact .delta h ih
    | integrate h _ ih => exact .integrate h ih
    | mergeL h _ ih => exact .mergeL h ih
    | mergeR h _ ih => exact .mergeR h ih
    | appL h _ ih => exact .appL h ih
    | appR h _ ih => exact .appR h ih
    | recB h _ ih => exact .recB h ih
    | recS h _ ih => exact .recS h ih
    | recN h _ ih => exact .recN h ih
    | eqWL h _ ih => exact .eqWL h ih
    | eqWR h _ ih => exact .eqWR h ih
  · intro h
    induction h with
    | root e => exact .root e
    | delta h _ ih => exact .delta h ih
    | integrate h _ ih => exact .integrate h ih
    | mergeL h _ ih => exact .mergeL h ih
    | mergeR h _ ih => exact .mergeR h ih
    | appL h _ ih => exact .appL h ih
    | appR h _ ih => exact .appR h ih
    | recB h _ ih => exact .recB h ih
    | recS h _ ih => exact .recS h ih
    | recN h _ ih => exact .recN h ih
    | eqWL h _ ih => exact .eqWL h ih
    | eqWR h _ ih => exact .eqWR h ih

theorem expanded_path_iff (P : CtorPos → Prop) (right : Prop) (a b : Trace) :
    Path (expand P right) a b ↔ ReflTransGen (MergePositionSplit.SplitStep P right) a b :=
  ⟨ReflTransGen.lift id (fun x y => (expanded_step_iff P right x y).mp),
   ReflTransGen.lift id (fun x y => (expanded_step_iff P right x y).mpr)⟩

theorem expanded_confluence_iff (P : CtorPos → Prop) (right : Prop) :
    Confluent (expand P right) ↔ MergePositionSplit.SplitConfluent P right := by
  have path := expanded_path_iff P right
  constructor
  · intro hc a b c h g
    obtain ⟨z, hb, hc'⟩ := hc a b c ((path _ _).mpr h) ((path _ _).mpr g)
    exact ⟨z, (path _ _).mp hb, (path _ _).mp hc'⟩
  · intro hc a b c h g
    obtain ⟨z, hb, hc'⟩ := hc a b c ((path _ _).mp h) ((path _ _).mp g)
    exact ⟨z, (path _ _).mpr hb, (path _ _).mpr hc'⟩

/-- Recover the intermediate classification from the universal theorem. -/
theorem split_corollary (P : CtorPos → Prop) (right : Prop) :
    MergePositionSplit.SplitConfluent P right ↔
      ((P .merge ↔ right) ∧ ¬ P .eqW ∧ (P .recD → P .appL) ∧ (P .recD → P .appR)) := by
  refine (expanded_confluence_iff P right).symm.trans ((confluent_iff _).trans ?_)
  constructor
  · intro h
    exact ⟨h.paired, h.freezeL, h.left, h.right⟩
  · rintro ⟨m, e, l, r⟩
    exact ⟨e, e, m, r, l, r, fun n _ => r n⟩

/-- Recover the original positional theorem by identifying the merge inputs. -/
theorem grouped_corollary (P : CtorPos → Prop) :
    ConfluentOnPos P EqGuardedStep ↔
      (¬ P .eqW ∧ (P .recD → P .appL) ∧ (P .recD → P .appR)) := by
  refine (MergePositionSplit.split_iff_original (S := P) Iff.rfl).symm.trans
    ((split_corollary P (P .merge)).trans ?_)
  exact ⟨And.right, fun h => ⟨Iff.rfl, h⟩⟩

/-- Recover the constructor selection by tying the two application inputs. -/
theorem constructor_corollary (P : FreezeSetForced.Ctor → Prop) :
    FreezeSetForced.ConfluentOn P EqGuardedStep ↔
      (¬ P .eqW ∧ (P .recD → P .app)) := by
  refine (conf_bridge_pos P).symm.trans ((grouped_corollary (ofCtor P)).trans ?_)
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2⟩⟩

/-- The new repair and the intermediate repair agree on each real slot. -/
theorem split_repair_iff (P : CtorPos → Prop) (right : Prop) (p : Slot) :
    repair (expand P right) p ↔
      expand (MergePositionSplit.repair P right) (MergePositionSplit.repair P right .merge) p := by
  cases p <;> simp [repair, expand, saturate, freeze, MergePositionSplit.repair,
    WriteClosure.confluenceRepair, WriteClosure.writeClosure, WriteClosure.freezeEqW]
  constructor
  · rintro (a | b | ⟨c, _⟩)
    · exact .inl a
    · exact .inr b
    · exact .inr c
  · rintro (a | b)
    · exact .inl a
    · exact .inr (.inl b)

/-- The original grouped repair is the restriction of the new repair. -/
theorem grouped_repair_iff (P : CtorPos → Prop) (p : Slot) :
    repair (expand P (P .merge)) p ↔
      expand (WriteClosure.confluenceRepair P) (WriteClosure.confluenceRepair P .merge) p := by
  cases p <;> simp [repair, expand, saturate, freeze,
    WriteClosure.confluenceRepair, WriteClosure.writeClosure, WriteClosure.freezeEqW]
  constructor
  · rintro (a | b | ⟨c, _⟩)
    · exact .inl a
    · exact .inr b
    · exact .inr c
  · rintro (a | b)
    · exact .inl a
    · exact .inr (.inl b)

end ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap
