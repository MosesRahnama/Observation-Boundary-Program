import ObservationBoundary.Meta.DistinctionBoundary.MergePositionSplit

set_option autoImplicit false

open ObservationBoundary Trace
open ObservationBoundary.EqGuardedConfluence
open ObservationBoundary.Meta.DistinctionBoundary.FreezePositions
open ObservationBoundary.Meta.DistinctionBoundary.WriteClosure
open ObservationBoundary.Meta.DistinctionBoundary.MergePositionSplit
open Relation (ReflTransGen)

/-!
# Regression tests for the merge permissions

The first example states the fork with concrete terms and an explicit policy.
The second reverses the policy. The third uses the old relation directly.
The next two check the old repair and the exact criterion for the extension.
The final checks cover all public definitions, constructors and theorems.
-/

example :
    let a := Trace.delta .void
    let b := Trace.merge .void a
    let x := Trace.merge b b
    let R := SplitStep (fun c => c = .merge) False
    ReflTransGen R x a ∧ R x (.merge a b) ∧ (∀ z, ¬ R a z) ∧
      (∀ z, ¬ R (.merge a b) z) ∧ a ≠ .merge a b :=
  left_fork

example : ¬ SplitConfluent (fun _ => False) True :=
  right_only_not_confluent (fun h => h) True.intro

example :
    let a := Trace.delta .void
    let b := Trace.merge .void a
    let x := Trace.merge b b
    let R := CtxOnPos (fun c => c = .merge) EqGuardedStep
    ReflTransGen R x a ∧ R x (.merge a b) ∧ ReflTransGen R (.merge a b) a :=
  original_join (S := fun c => c = .merge) rfl

example :
    ConfluentOnPos (confluenceRepair mergeOnly) EqGuardedStep ∧
    ¬ SplitConfluent (confluenceRepair mergeOnly) False :=
  ⟨confluenceRepair_confluent _, left_only_counterexample.2.2⟩

example (S : CtorPos → Prop) (right : Prop) :
    SplitConfluent S right ↔
      ((S .merge ↔ right) ∧ ¬ S .eqW ∧ (S .recD → S .appL) ∧ (S .recD → S .appR)) :=
  split_confluent_iff S right

#check SplitStep
#check @SplitStep
#print axioms SplitStep
#check SplitConfluent
#check @SplitConfluent
#print axioms SplitConfluent
#check v
#check @v
#print axioms v
#check t
#check @t
#print axioms t
#check source
#check @source
#print axioms source
#check v_normal
#check @v_normal
#print axioms v_normal
#check left_endpoint_normal
#check @left_endpoint_normal
#print axioms left_endpoint_normal
#check right_endpoint_normal
#check @right_endpoint_normal
#print axioms right_endpoint_normal
#check root_path
#check @root_path
#print axioms root_path
#check left_path
#check @left_path
#print axioms left_path
#check right_path
#check @right_path
#print axioms right_path
#check left_only_not_confluent
#check @left_only_not_confluent
#print axioms left_only_not_confluent
#check right_only_not_confluent
#check @right_only_not_confluent
#print axioms right_only_not_confluent
#check original_join
#check @original_join
#print axioms original_join
#check splitStep_eq_original
#check @splitStep_eq_original
#print axioms splitStep_eq_original
#check split_iff_original
#check @split_iff_original
#print axioms split_iff_original
#check split_confluent_iff
#check @split_confluent_iff
#print axioms split_confluent_iff
#check mergeOnly
#check @mergeOnly
#print axioms mergeOnly
#check left_fork
#check @left_fork
#print axioms left_fork
#check left_only_counterexample
#check @left_only_counterexample
#print axioms left_only_counterexample
#check repair
#check @repair
#print axioms repair
#check repair_confluent
#check @repair_confluent
#print axioms repair_confluent
#check repair_extends
#check @repair_extends
#print axioms repair_extends
#check repair_least
#check @repair_least
#print axioms repair_least
#check SplitStep.root
#check @SplitStep.root
#print axioms SplitStep.root
#check SplitStep.delta
#check @SplitStep.delta
#print axioms SplitStep.delta
#check SplitStep.integrate
#check @SplitStep.integrate
#print axioms SplitStep.integrate
#check SplitStep.mergeL
#check @SplitStep.mergeL
#print axioms SplitStep.mergeL
#check SplitStep.mergeR
#check @SplitStep.mergeR
#print axioms SplitStep.mergeR
#check SplitStep.appL
#check @SplitStep.appL
#print axioms SplitStep.appL
#check SplitStep.appR
#check @SplitStep.appR
#print axioms SplitStep.appR
#check SplitStep.recB
#check @SplitStep.recB
#print axioms SplitStep.recB
#check SplitStep.recS
#check @SplitStep.recS
#print axioms SplitStep.recS
#check SplitStep.recN
#check @SplitStep.recN
#print axioms SplitStep.recN
#check SplitStep.eqWL
#check @SplitStep.eqWL
#print axioms SplitStep.eqWL
#check SplitStep.eqWR
#check @SplitStep.eqWR
#print axioms SplitStep.eqWR
