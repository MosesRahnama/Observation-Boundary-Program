/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.EqGuardedConfluence
import ObservationBoundary.Meta.BoundaryObserver.ContextRuleDerivedSN

set_option autoImplicit false

open ObservationBoundary Trace
open ObservationBoundary.EqGuardedConfluence
open ObservationBoundary.Meta.BoundaryObserver.ContextRuleDerivedSN
open MetaSN_KO7
open Relation (ReflTransGen)

/-!
# Confluence for arbitrary replacement maps

Each of the eleven arguments in the signature has its own permission.
The root always admits exactly the eight equality-guarded rules. The
proof refines the local peak analysis of FreezePositions and derives
termination by restriction from the direct rule proof. The witnesses
force the permissions constructively, even for predicates on slots.

Relation: Move. Closure: reflexive and transitive. Carrier: finite Trace.
-/

namespace ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap

/-- All argument positions. The nullary symbol has none. -/
inductive Slot where
  | delta | integrate | mergeL | mergeR | appL | appR
  | recB | recS | recN | eqWL | eqWR
  deriving DecidableEq

/-- One guarded contraction at the root or below selected arguments. -/
inductive Move (S : Slot → Prop) :
    Trace → Trace → Prop
  | root {a b : Trace} : EqGuardedStep a b → Move S a b
  | delta {t u : Trace} (enabled : S .delta) :
      Move S t u → Move S (.delta t) (.delta u)
  | integrate {t u : Trace} (enabled : S .integrate) :
      Move S t u → Move S (.integrate t) (.integrate u)
  | mergeL {a a' b : Trace} (enabled : S .mergeL) :
      Move S a a' → Move S (.merge a b) (.merge a' b)
  | mergeR {a b b' : Trace} (enabled : S .mergeR) :
      Move S b b' → Move S (.merge a b) (.merge a b')
  | appL {a a' b : Trace} (enabled : S .appL) :
      Move S a a' → Move S (.app a b) (.app a' b)
  | appR {a b b' : Trace} (enabled : S .appR) :
      Move S b b' → Move S (.app a b) (.app a b')
  | recB {b b' s n : Trace} (enabled : S .recB) :
      Move S b b' → Move S (.recΔ b s n) (.recΔ b' s n)
  | recS {b s s' n : Trace} (enabled : S .recS) :
      Move S s s' → Move S (.recΔ b s n) (.recΔ b s' n)
  | recN {b s n n' : Trace} (enabled : S .recN) :
      Move S n n' → Move S (.recΔ b s n) (.recΔ b s n')
  | eqWL {a a' b : Trace} (enabled : S .eqWL) :
      Move S a a' → Move S (.eqW a b) (.eqW a' b)
  | eqWR {a b b' : Trace} (enabled : S .eqWR) :
      Move S b b' → Move S (.eqW a b) (.eqW a b')


/-- A finite path, including the empty one. -/
abbrev Path (S : Slot → Prop) := ReflTransGen (Move S)

/-- Two paths from any common source have a common descendant. -/
def Confluent (S : Slot → Prop) : Prop :=
  ∀ a b c : Trace, Path S a b → Path S a c →
    ∃ d : Trace, Path S b d ∧ Path S c d

/-- Required permissions. A step inside the predecessor crosses both recN and delta. -/
structure Admissible (S : Slot → Prop) : Prop where
  freezeL : ¬ S .eqWL
  freezeR : ¬ S .eqWR
  paired : S .mergeL ↔ S .mergeR
  base : S .recB → S .appR
  left : S .recS → S .appL
  right : S .recS → S .appR
  clock : S .recN → S .delta → S .appR

variable {S : Slot → Prop}

/-- Inclusion into the unrestricted context relation. -/
theorem move_sub_full (S : Slot → Prop) :
    ∀ {a b : Trace}, Move S a b → StepCtxFull a b
  | _, _, .root h => StepCtxFull.root (eqGuarded_sub_step h)
  | _, _, .delta _ h => StepCtxFull.delta (move_sub_full S h)
  | _, _, .integrate _ h =>
      StepCtxFull.integrate (move_sub_full S h)
  | _, _, .mergeL _ h => StepCtxFull.mergeL (move_sub_full S h)
  | _, _, .mergeR _ h => StepCtxFull.mergeR (move_sub_full S h)
  | _, _, .appL _ h => StepCtxFull.appL (move_sub_full S h)
  | _, _, .appR _ h => StepCtxFull.appR (move_sub_full S h)
  | _, _, .recB _ h => StepCtxFull.recB (move_sub_full S h)
  | _, _, .recS _ h => StepCtxFull.recS (move_sub_full S h)
  | _, _, .recN _ h => StepCtxFull.recN (move_sub_full S h)
  | _, _, .eqWL _ h => StepCtxFull.eqWL (move_sub_full S h)
  | _, _, .eqWR _ h => StepCtxFull.eqWR (move_sub_full S h)

/-- Relation: Move. Property: termination for every replacement map. -/
theorem terminating (S : Slot → Prop) : WellFounded (fun x y => Move S y x) := by
  have sub : Subrelation (fun x y => Move S y x) StepCtxFullRev :=
    fun h => move_sub_full S h
  exact Subrelation.wf sub wf_StepCtxFullRev_rule_derived

private theorem no_void {u : Trace} (h : Move S .void u) : False := by
  cases h with
  | root e => cases e

private theorem root_deterministic {x y z : Trace} (h : EqGuardedStep x y)
    (g : EqGuardedStep x z) : y = z := by
  cases h <;> cases g <;> first | rfl | contradiction

private theorem first_move {a b : Trace} (h : Path S a b) :
    a = b ∨ ∃ z, Move S a z ∧ Path S z b := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    rcases ih with e | ⟨z, h₁, h₂⟩
    · cases e
      exact .inr ⟨_, h, .refl⟩
    · exact .inr ⟨z, h₁, h₂.tail h⟩

private theorem lift_delta {S : Slot → Prop}
    (enabled : S .delta) {t u : Trace} (h : Path S t u) :
    Path S (.delta t) (.delta u) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.delta enabled hstep)

private theorem lift_integrate {S : Slot → Prop}
    (enabled : S .integrate) {t u : Trace} (h : Path S t u) :
    Path S (.integrate t) (.integrate u) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.integrate enabled hstep)

private theorem lift_mergeL {S : Slot → Prop}
    (enabled : S .mergeL) {a a' b : Trace} (h : Path S a a') :
    Path S (.merge a b) (.merge a' b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.mergeL enabled hstep)

private theorem lift_mergeR {S : Slot → Prop}
    (enabled : S .mergeR) {a b b' : Trace} (h : Path S b b') :
    Path S (.merge a b) (.merge a b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.mergeR enabled hstep)

private theorem lift_appL {S : Slot → Prop}
    (enabled : S .appL) {a a' b : Trace} (h : Path S a a') :
    Path S (.app a b) (.app a' b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.appL enabled hstep)

private theorem lift_appR {S : Slot → Prop}
    (enabled : S .appR) {a b b' : Trace} (h : Path S b b') :
    Path S (.app a b) (.app a b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.appR enabled hstep)

private theorem lift_recB {S : Slot → Prop}
    (enabled : S .recB) {b b' s n : Trace} (h : Path S b b') :
    Path S (.recΔ b s n) (.recΔ b' s n) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.recB enabled hstep)

private theorem lift_recS {S : Slot → Prop}
    (enabled : S .recS) {b s s' n : Trace} (h : Path S s s') :
    Path S (.recΔ b s n) (.recΔ b s' n) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.recS enabled hstep)

private theorem lift_recN {S : Slot → Prop}
    (enabled : S .recN) {b s n n' : Trace} (h : Path S n n') :
    Path S (.recΔ b s n) (.recΔ b s n') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
      exact ReflTransGen.tail ih (Move.recN enabled hstep)

/-- Relation: Move. Property: joinability of every peak involving a root step. -/
theorem root_join {S : Slot → Prop}
    (ok : Admissible S)
    {a b c : Trace} (hr : EqGuardedStep a b)
    (hac : Move S a c) :
    ∃ d : Trace, Path S b d ∧ Path S c d := by
  cases hac with
  | root hr' =>
      obtain rfl := root_deterministic hr hr'
      exact ⟨b, ReflTransGen.refl, ReflTransGen.refl⟩
  | delta enabled h' => cases hr
  | integrate enabled h' =>
      cases hr with
      | R_int_delta =>
          cases h' with
          | root hs => cases hs
          | delta _ h'' =>
              exact ⟨.void, ReflTransGen.refl,
                ReflTransGen.single
                  (Move.root (EqGuardedStep.R_int_delta _))⟩
  | mergeL enabled h' =>
      cases hr with
      | R_merge_void_left => exact absurd h' no_void
      | R_merge_void_right =>
          exact ⟨_, ReflTransGen.single h',
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_merge_void_right _))⟩
      | R_merge_cancel =>
          refine ⟨_, ReflTransGen.single h', ?_⟩
          exact (ReflTransGen.single (Move.mergeR (ok.paired.mp enabled) h')).tail
            (Move.root (EqGuardedStep.R_merge_cancel _))
  | mergeR enabled h' =>
      cases hr with
      | R_merge_void_left =>
          exact ⟨_, ReflTransGen.single h',
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_merge_void_left _))⟩
      | R_merge_void_right => exact absurd h' no_void
      | R_merge_cancel =>
          refine ⟨_, ReflTransGen.single h', ?_⟩
          exact (ReflTransGen.single (Move.mergeL (ok.paired.mpr enabled) h')).tail
            (Move.root (EqGuardedStep.R_merge_cancel _))
  | appL enabled h' => cases hr
  | appR enabled h' => cases hr
  | recB enabled h' =>
      cases hr with
      | R_rec_zero =>
          exact ⟨_, ReflTransGen.single h',
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_rec_zero _ _))⟩
      | R_rec_succ =>
          exact ⟨_,
            ReflTransGen.single
              (Move.appR (ok.base enabled) (Move.recB enabled h')),
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_rec_succ _ _ _))⟩
  | recS enabled h' =>
      cases hr with
      | R_rec_zero =>
          exact ⟨_, ReflTransGen.refl,
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_rec_zero _ _))⟩
      | R_rec_succ =>
          exact ⟨_,
            (ReflTransGen.single
              (Move.appL (ok.left enabled) h')).tail
              (Move.appR (ok.right enabled) (Move.recS enabled h')),
            ReflTransGen.single
              (Move.root (EqGuardedStep.R_rec_succ _ _ _))⟩
  | recN enabled h' =>
      cases hr with
      | R_rec_zero => exact absurd h' no_void
      | R_rec_succ =>
          cases h' with
          | root hs => cases hs
          | delta inner h'' =>
              exact ⟨_,
                ReflTransGen.single
                  (Move.appR (ok.clock enabled inner) (Move.recN enabled h'')),
                ReflTransGen.single
                  (Move.root (EqGuardedStep.R_rec_succ _ _ _))⟩
  | eqWL enabled h' => exact absurd enabled ok.freezeL
  | eqWR enabled h' => exact absurd enabled ok.freezeR

/-- Relation: Move. Property: local confluence for admissible maps. -/
theorem local_join {S : Slot → Prop}
    (ok : Admissible S) :
    ∀ {a b : Trace}, Move S a b →
      ∀ c : Trace, Move S a c →
        ∃ d : Trace, Path S b d ∧
          Path S c d := by
  intro a b hab
  induction hab with
  | root hr =>
      intro c hac
      exact root_join ok hr hac
  | delta enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr => cases hr
      | delta enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_delta enabled hd₁, lift_delta enabled hd₂⟩
  | integrate enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.integrate enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | integrate enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_integrate enabled hd₁,
            lift_integrate enabled hd₂⟩
  | mergeL enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.mergeL enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | mergeL enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_mergeL enabled hd₁, lift_mergeL enabled hd₂⟩
      | mergeR enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.mergeR enabled₂ h₂),
            ReflTransGen.single (Move.mergeL enabled h₁)⟩
  | mergeR enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.mergeR enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | mergeL enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.mergeL enabled₂ h₂),
            ReflTransGen.single (Move.mergeR enabled h₁)⟩
      | mergeR enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_mergeR enabled hd₁, lift_mergeR enabled hd₂⟩
  | appL enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr => cases hr
      | appL enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_appL enabled hd₁, lift_appL enabled hd₂⟩
      | appR enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.appR enabled₂ h₂),
            ReflTransGen.single (Move.appL enabled h₁)⟩
  | appR enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr => cases hr
      | appL enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.appL enabled₂ h₂),
            ReflTransGen.single (Move.appR enabled h₁)⟩
      | appR enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_appR enabled hd₁, lift_appR enabled hd₂⟩
  | recB enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.recB enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | recB enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_recB enabled hd₁, lift_recB enabled hd₂⟩
      | recS enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recS enabled₂ h₂),
            ReflTransGen.single (Move.recB enabled h₁)⟩
      | recN enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recN enabled₂ h₂),
            ReflTransGen.single (Move.recB enabled h₁)⟩
  | recS enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.recS enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | recB enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recB enabled₂ h₂),
            ReflTransGen.single (Move.recS enabled h₁)⟩
      | recS enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_recS enabled hd₁, lift_recS enabled hd₂⟩
      | recN enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recN enabled₂ h₂),
            ReflTransGen.single (Move.recS enabled h₁)⟩
  | recN enabled h₁ ih =>
      intro c hac
      cases hac with
      | root hr =>
          obtain ⟨d, hd₁, hd₂⟩ :=
            root_join ok hr
              (Move.recN enabled h₁)
          exact ⟨d, hd₂, hd₁⟩
      | recB enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recB enabled₂ h₂),
            ReflTransGen.single (Move.recN enabled h₁)⟩
      | recS enabled₂ h₂ =>
          exact ⟨_, ReflTransGen.single (Move.recS enabled₂ h₂),
            ReflTransGen.single (Move.recN enabled h₁)⟩
      | recN enabled₂ h₂ =>
          obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂
          exact ⟨_, lift_recN enabled hd₁, lift_recN enabled hd₂⟩
  | eqWL enabled h₁ ih => exact absurd enabled ok.freezeL
  | eqWR enabled h₁ ih => exact absurd enabled ok.freezeR

private theorem join_paths {S : Slot → Prop}
    (loc : ∀ {a b : Trace}, Move S a b →
      ∀ c : Trace, Move S a c →
        ∃ d : Trace, Path S b d ∧
          Path S c d) :
    ∀ x : Trace, Acc (fun x y => Move S y x) x →
      ∀ {y z : Trace}, Path S x y →
        Path S x z →
        ∃ d : Trace, Path S y d ∧
          Path S z d := by
  intro x hx
  induction hx with
  | intro x _ ih =>
      intro y z hxy hxz
      rcases first_move hxy with rfl | ⟨b₁, hxb₁, hb₁y⟩
      · exact ⟨z, hxz, ReflTransGen.refl⟩
      · rcases first_move hxz with rfl | ⟨c₁, hxc₁, hc₁z⟩
        · exact ⟨y, ReflTransGen.refl,
            ReflTransGen.head hxb₁ hb₁y⟩
        · obtain ⟨e, hb₁e, hc₁e⟩ := loc hxb₁ _ hxc₁
          obtain ⟨d₁, hed₁, hzd₁⟩ := ih c₁ hxc₁ hc₁e hc₁z
          obtain ⟨d, hyd, hd₁d⟩ := ih b₁ hxb₁ hb₁y (hb₁e.trans hed₁)
          exact ⟨d, hyd, hzd₁.trans hd₁d⟩

/-- Relation: Move. Property: sufficiency over arbitrary finite paths. -/
theorem confluent_of_admissible (ok : Admissible S) : Confluent S := by
  intro a b c hab hac
  exact join_paths (local_join ok) a ((terminating S).apply a) hab hac

/-! ## Necessity from finite forks -/

private theorem fixed {a b : Trace} (h : Path S a b)
    (normal : ∀ {z}, Move S a z → False) : a = b := by
  rcases first_move h with e | ⟨_, hx, _⟩
  · exact e
  · exact (normal hx).elim

private def plain : Trace → Prop
  | .void => True
  | .merge a b => plain a ∧ plain b
  | _ => False

private theorem plain_step {a b : Trace} (h : Move S a b) (hp : plain a) :
    plain b := by
  induction h with
  | root e =>
    cases e <;> first | exact hp.1 | exact hp.2 | exact False.elim hp
  | mergeL _ _ ih => exact ⟨ih hp.1, hp.2⟩
  | mergeR _ _ ih => exact ⟨hp.1, ih hp.2⟩
  | _ => exact False.elim hp

private theorem keeps_integral {a b : Trace} (h : Path S (.integrate a) b)
    (hp : plain a) : ∃ x, b = .integrate x ∧ plain x := by
  induction h with
  | refl => exact ⟨a, rfl, hp⟩
  | tail _ step ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    cases step with
    | root r => cases r; exact False.elim hx
    | integrate _ move => exact ⟨_, rfl, plain_step move hx⟩

private abbrev red : Trace := .merge .void .void

private theorem collapse : Move S red .void := .root (.R_merge_void_left _)

private theorem guard_conflict (hc : Confluent S) {a b : Trace}
    (ne : a ≠ b) (ha : plain a) (hb : plain b)
    (step : Move S (.eqW a b) (.eqW .void .void)) : False := by
  obtain ⟨z, hi, hv⟩ := hc (.eqW a b) (.integrate (.merge a b)) .void
    (.single (.root (.R_eq_diff _ _ ne))) ((ReflTransGen.single step).tail (.root (.R_eq_refl _)))
  obtain rfl := fixed hv no_void
  obtain ⟨_, bad, _⟩ := keeps_integral hi ⟨ha, hb⟩
  cases bad

/-- Either independently active equality input can change the guard. -/
theorem equality_frozen (hc : Confluent S) : ¬ S .eqWL ∧ ¬ S .eqWR :=
  ⟨fun h => guard_conflict hc (a := red) (b := .void) (by intro e; cases e)
    ⟨True.intro, True.intro⟩ True.intro (.eqWL h collapse),
   fun h => guard_conflict hc (a := .void) (b := red) (by intro e; cases e)
    True.intro ⟨True.intro, True.intro⟩ (.eqWR h collapse)⟩

private abbrev val : Trace := .delta .void
private abbrev copy : Trace := .merge .void val

private theorem stable {z : Trace} (h : Move S val z) : False := by
  cases h with
  | root e => cases e
  | delta _ hi => exact no_void hi

private theorem other_copy (hc : Confluent S) {b : Trace}
    (branch : Move S (.merge copy copy) b) (ne : b ≠ val) : ∃ z, Move S b z := by
  have direct : Path S (.merge copy copy) val :=
    (ReflTransGen.single (Move.root (EqGuardedStep.R_merge_cancel copy))).tail
      (.root (.R_merge_void_left _))
  obtain ⟨z, hz, hb⟩ := hc _ _ _ direct (.single branch)
  obtain rfl := fixed hz stable
  rcases first_move hb with bad | ⟨w, h, _⟩
  · exact (ne bad).elim
  · exact ⟨w, h⟩

/-- A change on one copy forces permission to change the other. -/
theorem merge_paired (hc : Confluent S) : S .mergeL ↔ S .mergeR := by
  constructor
  · intro hl
    obtain ⟨z, h⟩ := other_copy hc (b := .merge val copy)
      (.mergeL hl (.root (.R_merge_void_left _))) (by intro e; cases e)
    cases h with
    | root e => cases e
    | mergeL _ inner => exact (stable inner).elim
    | mergeR hr _ => exact hr
  · intro hr
    obtain ⟨z, h⟩ := other_copy hc (b := .merge copy val)
      (.mergeR hr (.root (.R_merge_void_left _))) (by intro e; cases e)
    cases h with
    | root e => cases e
    | mergeR _ inner => exact (stable inner).elim
    | mergeL hl _ => exact hl

private theorem app_path {a b z : Trace} (h : Path S (.app a b) z) :
    ∃ x y, z = .app x y ∧ (S .appL ∨ a = x) ∧ (S .appR ∨ b = y) := by
  induction h with
  | refl => exact ⟨_, _, rfl, .inr rfl, .inr rfl⟩
  | tail _ step ih =>
    obtain ⟨x, y, rfl, hx, hy⟩ := ih
    cases step with
    | root e => cases e
    | appL h _ => exact ⟨_, _, rfl, .inl h, hy⟩
    | appR h _ => exact ⟨_, _, rfl, hx, .inl h⟩

private theorem forced {p : Prop} {a b x : Trace}
    (ha : p ∨ a = x) (hb : p ∨ b = x) (ne : a ≠ b) : p :=
  ha.elim id (fun h => hb.elim id (fun g => (ne (h.trans g.symm)).elim))

private theorem rec_fork (hc : Confluent S) {b s n b' s' n' : Trace}
    (inner : Move S (.recΔ b s (.delta n)) (.recΔ b' s' (.delta n'))) :
    (s ≠ s' → S .appL) ∧ (Trace.recΔ b s n ≠ .recΔ b' s' n' → S .appR) := by
  obtain ⟨z, p, q⟩ := hc (.recΔ b s (.delta n)) (.app s (.recΔ b s n))
    (.app s' (.recΔ b' s' n')) (.single (.root (.R_rec_succ _ _ _)))
    ((ReflTransGen.single inner).tail (.root (.R_rec_succ _ _ _)))
  obtain ⟨x, y, rfl, hl, hr⟩ := app_path p
  obtain ⟨x', y', e, hl', hr'⟩ := app_path q
  cases e
  exact ⟨forced hl hl', forced hr hr'⟩

/-- A change to the base survives only in the recursive call. -/
theorem base_requires_right (hc : Confluent S) (b : S .recB) : S .appR :=
  (rec_fork hc (s := .void) (n := .void) (.recB b collapse)).2 (by intro h; cases h)

/-- A change to the step argument survives in both application inputs. -/
theorem step_requires_both (hc : Confluent S) (s : S .recS) : S .appL ∧ S .appR := by
  have h := rec_fork hc (b := .void) (n := .void) (.recS s collapse)
  exact ⟨h.1 (by intro e; cases e), h.2 (by intro e; cases e)⟩

/-- The predecessor can change before unfolding only through both positions. -/
theorem clock_requires_right (hc : Confluent S) (n : S .recN) (d : S .delta) :
    S .appR :=
  (rec_fork hc (b := .void) (s := .void) (.recN n (.delta d collapse))).2
    (by intro h; cases h)

/-- Relation: Move. Property: confluence on all terms for an arbitrary
replacement map. No pair or triple of slots is grouped in the domain. -/
theorem confluent_iff (S : Slot → Prop) : Confluent S ↔ Admissible S := by
  constructor
  · intro h
    exact ⟨(equality_frozen h).1, (equality_frozen h).2, merge_paired h,
      base_requires_right h, fun s => (step_requires_both h s).1,
      fun s => (step_requires_both h s).2, clock_requires_right h⟩
  · exact confluent_of_admissible

end ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap
