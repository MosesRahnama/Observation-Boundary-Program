import ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

set_option autoImplicit false

namespace ObservationBoundary.Test.UniformOverlapDepthReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

abbrev T := Term Nat Nat
def f (a b : T) : T := .app 2 [a,b]
def g (a : T) : T := .app 3 [a]
def zero : T := .app 0 []
def one : T := .app 1 []

def tower : Nat → T
  | 0 => zero
  | n+1 => g (tower n)

theorem adjacent_towers (n : Nat) : view n (tower n) = view n (tower (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change view (n+1) (g (tower n)) = view (n+1) (g (tower (n+1)))
    simp only [g,view,List.map_cons,List.map_nil,ih]

theorem huet_agrees (n : Nat) :
    view (n+1) (f (tower n) (tower n)) = view (n+1) (f (tower n) (g (tower n))) := by
  have e : view n (tower n) = view n (g (tower n)) := adjacent_towers n
  simp only [f,view,List.map_cons,List.map_nil,e]

def diag : T := f (.var 0) (.var 0)
def loop : T := f (.var 0) (g (.var 0))

theorem huet_overlaps : OmegaUnifiable diag loop := by
  let n := bound diag loop
  apply unifies_of_agreement _ _ (fun _ => tower n) (fun _ => tower n)
  exact forget (show n ≤ n + 1 from Nat.le_succ _) (huet_agrees n)

theorem different_at_three :
    view 2 (f (g zero) (g zero)) = view 2 (f (g zero) (g one)) ∧
    view 3 (f (g zero) (g zero)) ≠ view 3 (f (g zero) (g one)) := by
  constructor
  · rfl
  · simp [view,f,g,zero,one]

theorem arbitrary_signature {σ ν : Type*} (p q : Term σ ν)
    (h : ¬ OmegaUnifiable p q) (a b : Subst σ ν) :
    view (bound p q) (Subst.apply a p) ≠ view (bound p q) (Subst.apply b q) :=
  fun e => h (unifies_of_agreement _ _ a b e)

end ObservationBoundary.Test.UniformOverlapDepthReach

#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.view
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim_view
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.forget
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.plateau
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize_rename
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.restricted
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.arg_relation
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.agree_unifies
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.bound
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.unifies_of_agreement
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.systemBound
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.dominated
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.uniform
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.changed_edge
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.shallow_change
#check @ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.no_hidden_path
#check @ObservationBoundary.Test.UniformOverlapDepthReach.T
#check @ObservationBoundary.Test.UniformOverlapDepthReach.f
#check @ObservationBoundary.Test.UniformOverlapDepthReach.g
#check @ObservationBoundary.Test.UniformOverlapDepthReach.zero
#check @ObservationBoundary.Test.UniformOverlapDepthReach.one
#check @ObservationBoundary.Test.UniformOverlapDepthReach.tower
#check @ObservationBoundary.Test.UniformOverlapDepthReach.adjacent_towers
#check @ObservationBoundary.Test.UniformOverlapDepthReach.huet_agrees
#check @ObservationBoundary.Test.UniformOverlapDepthReach.diag
#check @ObservationBoundary.Test.UniformOverlapDepthReach.loop
#check @ObservationBoundary.Test.UniformOverlapDepthReach.huet_overlaps
#check @ObservationBoundary.Test.UniformOverlapDepthReach.different_at_three
#check @ObservationBoundary.Test.UniformOverlapDepthReach.arbitrary_signature

#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.view
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim_view
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.forget
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.plateau
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize_rename
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.restricted
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.arg_relation
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.agree_unifies
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.unifies_of_agreement
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.systemBound
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.dominated
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.uniform
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.changed_edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.shallow_change
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.no_hidden_path
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.T
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.f
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.g
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.zero
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.one
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.tower
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.adjacent_towers
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.huet_agrees
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.diag
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.loop
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.huet_overlaps
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.different_at_three
#print axioms ObservationBoundary.Test.UniformOverlapDepthReach.arbitrary_signature
