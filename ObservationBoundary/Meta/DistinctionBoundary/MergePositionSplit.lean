import ObservationBoundary.Meta.DistinctionBoundary.WriteClosure

set_option autoImplicit false

open ObservationBoundary Trace
open ObservationBoundary.EqGuardedConfluence
open ObservationBoundary.Meta.DistinctionBoundary.FreezePositions
open ObservationBoundary.Meta.DistinctionBoundary.WriteClosure
open Relation (ReflTransGen)

/-!
# Separate merge permissions and the guarded rules

Unique Normal Forms, Theorems 10.7 and 10.8, page 20. The existing positional
relation separates the two application arguments. Both merge arguments use
the same permission. This extension keeps that permission for the left
argument and supplies a second proposition for the right one.

All results use the original finite Trace terms and the eight EqGuardedStep
root rules. Paths include zero steps. The negative cases use the explicit
terms v, t and source below. No restriction applies to the other flags.
Trust: Lean kernel, with the existing theorem used for the shared case.
-/

namespace ObservationBoundary.Meta.DistinctionBoundary.MergePositionSplit

/-- Each rule below the root uses its selected argument. Only mergeR changes
relative to CtxOnPos S EqGuardedStep. -/
inductive SplitStep (S : CtorPos → Prop) (right : Prop) : Trace → Trace → Prop
  | root {a b} : EqGuardedStep a b → SplitStep S right a b
  | delta {a b} : S .delta → SplitStep S right a b →
      SplitStep S right (.delta a) (.delta b)
  | integrate {a b} : S .integrate → SplitStep S right a b →
      SplitStep S right (.integrate a) (.integrate b)
  | mergeL {a a' b} : S .merge → SplitStep S right a a' →
      SplitStep S right (.merge a b) (.merge a' b)
  | mergeR {a b b'} : right → SplitStep S right b b' →
      SplitStep S right (.merge a b) (.merge a b')
  | appL {a a' b} : S .appL → SplitStep S right a a' →
      SplitStep S right (.app a b) (.app a' b)
  | appR {a b b'} : S .appR → SplitStep S right b b' →
      SplitStep S right (.app a b) (.app a b')
  | recB {b b' s n} : S .recD → SplitStep S right b b' →
      SplitStep S right (.recΔ b s n) (.recΔ b' s n)
  | recS {b s s' n} : S .recD → SplitStep S right s s' →
      SplitStep S right (.recΔ b s n) (.recΔ b s' n)
  | recN {b s n n'} : S .recD → SplitStep S right n n' →
      SplitStep S right (.recΔ b s n) (.recΔ b s n')
  | eqWL {a a' b} : S .eqW → SplitStep S right a a' →
      SplitStep S right (.eqW a b) (.eqW a' b)
  | eqWR {a b b'} : S .eqW → SplitStep S right b b' →
      SplitStep S right (.eqW a b) (.eqW a b')

/-- The same confluence formula as ConfluentOnPos, with the split steps. -/
def SplitConfluent (S : CtorPos → Prop) (right : Prop) : Prop :=
  ∀ a b c : Trace,
    ReflTransGen (SplitStep S right) a b →
    ReflTransGen (SplitStep S right) a c →
    ∃ d : Trace, ReflTransGen (SplitStep S right) b d ∧
      ReflTransGen (SplitStep S right) c d

def v : Trace := .delta .void
def t : Trace := .merge .void v
def source : Trace := .merge t t

/-- Relation: SplitStep. Property: normal_form. Even inside δ, void has no step. -/
theorem v_normal {S : CtorPos → Prop} {right : Prop} (z : Trace) :
    ¬ SplitStep S right v z := by
  intro h
  cases h with
  | root h => cases h
  | delta _ inner => cases inner with
    | root h => cases h

/-- Relation: SplitStep. Property: normal_form.
The right input t would reduce, but the policy excludes that step. -/
theorem left_endpoint_normal {S : CtorPos → Prop} {right : Prop}
    (off : ¬ right) (z : Trace) : ¬ SplitStep S right (.merge v t) z := by
  intro h
  cases h with
  | root h => cases h
  | mergeL _ h => exact v_normal _ h
  | mergeR enabled _ => exact off enabled

/-- Relation: SplitStep. Property: normal_form. The left input t is fixed. -/
theorem right_endpoint_normal {S : CtorPos → Prop} {right : Prop}
    (off : ¬ S .merge) (z : Trace) : ¬ SplitStep S right (.merge t v) z := by
  intro h
  cases h with
  | root h => cases h
  | mergeL enabled _ => exact off enabled
  | mergeR _ h => exact v_normal _ h

/-- Relation: SplitStep. Property: reachability. Both contractions occur at the root. -/
theorem root_path (S : CtorPos → Prop) (right : Prop) :
    ReflTransGen (SplitStep S right) source v :=
  (ReflTransGen.single (SplitStep.root (EqGuardedStep.R_merge_cancel t))).tail
    (.root (.R_merge_void_left v))

/-- Relation: SplitStep. Property: one_step. The left move keeps the right copy. -/
theorem left_path {S : CtorPos → Prop} {right : Prop} (enabled : S .merge) :
    SplitStep S right source (.merge v t) :=
  .mergeL enabled (.root (.R_merge_void_left v))

/-- Relation: SplitStep. Property: one_step. The right move keeps the left copy. -/
theorem right_path {S : CtorPos → Prop} {right : Prop} (enabled : right) :
    SplitStep S right source (.merge t v) :=
  .mergeR enabled (.root (.R_merge_void_left v))

private theorem fixed_path {R : Trace → Trace → Prop} {a b : Trace}
    (stuck : ∀ z, ¬ R a z) (path : ReflTransGen R a b) : a = b := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    cases ih
    exact (stuck _ step).elim

private theorem no_common_endpoint {S : CtorPos → Prop} {right : Prop} {b : Trace}
    (tail : SplitStep S right source b) (normal : ∀ z, ¬ SplitStep S right b z)
    (different : v ≠ b) : ¬ SplitConfluent S right := by
  intro join
  obtain ⟨z, hv, hb⟩ := join source v b (root_path S right) (.single tail)
  exact different ((fixed_path v_normal hv).trans (fixed_path normal hb).symm)

/-- Relation: SplitStep. Property: confluence fails with left permission alone.
Closure: reflexive and transitive. Both endpoints are normal in the entire relation. -/
theorem left_only_not_confluent {S : CtorPos → Prop} {right : Prop}
    (enabled : S .merge) (off : ¬ right) : ¬ SplitConfluent S right :=
  no_common_endpoint (left_path enabled) (left_endpoint_normal off) (by intro h; cases h)

/-- Relation: SplitStep. Property: confluence fails with right permission alone. -/
theorem right_only_not_confluent {S : CtorPos → Prop} {right : Prop}
    (off : ¬ S .merge) (enabled : right) : ¬ SplitConfluent S right :=
  no_common_endpoint (right_path enabled) (right_endpoint_normal off) (by intro h; cases h)


/-- Relation: CtxOnPos. Property: joinability under the original shared permission.
After the left move the same permission reduces the right copy. -/
theorem original_join {S : CtorPos → Prop} (onMerge : S .merge) :
    CtxStarPos S EqGuardedStep source v ∧
    CtxOnPos S EqGuardedStep source (.merge v t) ∧
    CtxStarPos S EqGuardedStep (.merge v t) v := by
  refine ⟨?_, .mergeL onMerge (.root (.R_merge_void_left v)), ?_⟩
  · exact (ReflTransGen.single (CtxOnPos.root (EqGuardedStep.R_merge_cancel t))).tail
      (.root (.R_merge_void_left v))
  · exact (ReflTransGen.single (CtxOnPos.mergeR onMerge
      (CtxOnPos.root (EqGuardedStep.R_merge_void_left v)))).tail (.root (.R_merge_cancel v))

/-- Relation: SplitStep. Property: equality of the one-step relations at every depth.
Both inclusions preserve all root rules and all other position choices. -/
theorem splitStep_eq_original {S : CtorPos → Prop} {right : Prop}
    (tie : S .merge ↔ right) : SplitStep S right = CtxOnPos S EqGuardedStep := by
  funext a b
  apply propext
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | delta ok _ ih => exact .delta ok ih
    | integrate ok _ ih => exact .integrate ok ih
    | mergeL ok _ ih => exact .mergeL ok ih
    | mergeR ok _ ih => exact .mergeR (tie.mpr ok) ih
    | appL ok _ ih => exact .appL ok ih
    | appR ok _ ih => exact .appR ok ih
    | recB ok _ ih => exact .recB ok ih
    | recS ok _ ih => exact .recS ok ih
    | recN ok _ ih => exact .recN ok ih
    | eqWL ok _ ih => exact .eqWL ok ih
    | eqWR ok _ ih => exact .eqWR ok ih
  · intro h
    induction h with
    | root h => exact .root h
    | delta ok _ ih => exact .delta ok ih
    | integrate ok _ ih => exact .integrate ok ih
    | mergeL ok _ ih => exact .mergeL ok ih
    | mergeR ok _ ih => exact .mergeR (tie.mp ok) ih
    | appL ok _ ih => exact .appL ok ih
    | appR ok _ ih => exact .appR ok ih
    | recB ok _ ih => exact .recB ok ih
    | recS ok _ ih => exact .recS ok ih
    | recN ok _ ih => exact .recN ok ih
    | eqWL ok _ ih => exact .eqWL ok ih
    | eqWR ok _ ih => exact .eqWR ok ih

/-- Relation: SplitStep. Property: confluence agrees with the original relation
under the shared permission. -/
theorem split_iff_original {S : CtorPos → Prop} {right : Prop}
    (tie : S .merge ↔ right) :
    SplitConfluent S right ↔ ConfluentOnPos S EqGuardedStep := by
  unfold SplitConfluent
  rw [splitStep_eq_original tie]
  exact Iff.rfl

/-- Relation: SplitStep. Property: necessary and sufficient conditions for confluence.
Theorem 10.7 covers the case of equal permissions. The two forks force agreement. -/
theorem split_confluent_iff (S : CtorPos → Prop) (right : Prop) :
    SplitConfluent S right ↔
      ((S .merge ↔ right) ∧ ¬ S .eqW ∧ (S .recD → S .appL) ∧ (S .recD → S .appR)) := by
  constructor
  · intro hc
    have tie : S .merge ↔ right :=
      ⟨fun hl => Classical.byContradiction (fun hn => left_only_not_confluent hl hn hc),
       fun hr => Classical.byContradiction (fun hn => right_only_not_confluent hn hr hc)⟩
    exact ⟨tie, (confluentOnPos_eqGuarded_iff S).mp ((split_iff_original tie).mp hc)⟩
  · rintro ⟨tie, conditions⟩
    exact (split_iff_original tie).mpr ((confluentOnPos_eqGuarded_iff S).mpr conditions)

/-- The old merge flag alone selects the left input in the extension. -/
def mergeOnly (p : CtorPos) : Prop := p = .merge

/-- Relation: SplitStep. Property: distinct reachable normal forms under a closed policy. -/
theorem left_fork :
    ReflTransGen (SplitStep mergeOnly False) source v ∧
    SplitStep mergeOnly False source (.merge v t) ∧
    (∀ z, ¬ SplitStep mergeOnly False v z) ∧
    (∀ z, ¬ SplitStep mergeOnly False (.merge v t) z) ∧
    v ≠ .merge v t :=
  ⟨root_path _ _, left_path rfl, v_normal, left_endpoint_normal (fun h => h),
    by intro h; cases h⟩

/-- Relation: SplitStep. Property: counterexample to carrying the old test over
unchanged. Applying the old repair while leaving the new right flag off also fails. -/
theorem left_only_counterexample :
    (¬ mergeOnly .eqW ∧ (mergeOnly .recD → mergeOnly .appL) ∧
      (mergeOnly .recD → mergeOnly .appR)) ∧
    ¬ SplitConfluent mergeOnly False ∧
    ¬ SplitConfluent (confluenceRepair mergeOnly) False := by
  refine ⟨⟨?_, ?_, ?_⟩, left_only_not_confluent rfl (fun h => h),
    left_only_not_confluent ?_ (fun h => h)⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h
  · exact confluenceRepair_extends_nonEqW mergeOnly .merge rfl (by intro h; cases h)

/-- Either request selects the shared merge flag before the existing repair.
The repaired right flag is the resulting merge flag. -/
def repair (S : CtorPos → Prop) (right : Prop) : CtorPos → Prop :=
  confluenceRepair (fun c => S c ∨ (c = .merge ∧ right))

/-- Relation: SplitStep. Property: the repaired policy is confluent. -/
theorem repair_confluent (S : CtorPos → Prop) (right : Prop) :
    SplitConfluent (repair S right) (repair S right .merge) :=
  (split_iff_original Iff.rfl).mpr (confluenceRepair_confluent _)

/-- Both requests are preserved except for the forced freeze of equality. -/
theorem repair_extends (S : CtorPos → Prop) (right : Prop) :
    (∀ c, S c → c ≠ .eqW → repair S right c) ∧ (right → repair S right .merge) := by
  have ext := confluenceRepair_extends_nonEqW (fun c => S c ∨ (c = .merge ∧ right))
  exact ⟨fun c h hn => ext c (.inl h) hn,
    fun hr => ext .merge (.inr ⟨rfl, hr⟩) (by intro h; cases h)⟩

/-- Relation: SplitStep. Property: least confluent repair under inclusion of
the requested permissions other than equality, including the new right input. -/
theorem repair_least {S T : CtorPos → Prop} {right other : Prop}
    (hc : SplitConfluent T other)
    (hOld : ∀ c, S c → c ≠ .eqW → T c) (hNew : right → other) :
    SelectionLE (repair S right) T ∧ (repair S right .merge → other) := by
  have tie := ((split_confluent_iff T other).mp hc).1
  have hT := (split_iff_original tie).mp hc
  have le : SelectionLE (repair S right) T := by
    unfold repair
    apply confluenceRepair_least hT
    intro c h hne
    rcases h with h | ⟨rfl, h⟩
    · exact hOld c h hne
    · exact tie.mpr (hNew h)
  exact ⟨le, fun h => tie.mp (le .merge h)⟩

end ObservationBoundary.Meta.DistinctionBoundary.MergePositionSplit
