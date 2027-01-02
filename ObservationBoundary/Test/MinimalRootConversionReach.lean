import ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

set_option autoImplicit false

namespace ObservationBoundary.Test.MinimalRootConversionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GlobalFailure
open ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

def emit (b : Bool) : Rule Nat Nat where
  lhs := .app 2 []
  rhs := .app (if b then 1 else 0) []
  lhs_isApp := rfl

def rules : TRS Nat Nat := [emit false,emit true]
def pt (n : Nat) : Term Nat Nat := .app n []
theorem root0 : rootStep rules (pt 2) (pt 0) :=
  ⟨emit false,by simp [rules],Term.var,rfl,rfl⟩
theorem root1 : rootStep rules (pt 2) (pt 1) :=
  ⟨emit true,by simp [rules],Term.var,rfl,rfl⟩

theorem normal {n : Nat} (h : n ≠ 2) : NormalForm rules (pt n) := by
  intro u st
  rcases Step.app_inv st with ⟨r,hr,s,e,_⟩|⟨pre,post,a,b,e,_⟩
  · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> exact h (Term.app.inj e).1
  · simp at e

theorem fork : Path rules (pt 0) [pt 2,pt 1] (pt 1) :=
  Path.snoc (Path.snoc Path.nil (.inr (.root root0))) (.inl (.root root1))

theorem failure : ¬ UNconv rules := by
  intro u
  have eq := u _ _ (normal (n := 0) (by decide)) (normal (n := 1) (by decide))
    (path_iff.mpr ⟨_,fork⟩)
  cases eq

theorem event : VisitsRoot rules (pt 0) [pt 2,pt 1] :=
  ⟨[],pt 0,pt 2,[pt 1],rfl,.inr root0⟩

theorem no_such_claim_for_every_pair :
    ∃ x y : Term Nat Nat, x ≠ y ∧ NormalForm rules x ∧ NormalForm rules y ∧
      conv rules x y ∧ EnabledOverlap.Below (conv rules) x y := by
  have a : conv rules (pt 0) (pt 1) := path_iff.mpr ⟨_,fork⟩
  have n {k : Nat} (hk : k ≠ 2) : NormalForm rules (.app 3 [pt k]) := by
    intro u st
    rcases Step.app_inv st with ⟨r,hr,s,e,_⟩|⟨pre,post,b,c,e,_,st⟩
    · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> cases e
    · have hb : b ∈ [pt k] := by rw [e];simp
      have : b = pt k := List.mem_singleton.mp hb
      subst b
      exact normal hk _ st
  refine ⟨.app 3 [pt 0],.app 3 [pt 1],?_,n (by decide), n (by decide),
    conv.args _ (.cons a .nil),⟨_,_,_,rfl,rfl,.cons a .nil⟩⟩
  intro eq
  cases eq

end ObservationBoundary.Test.MinimalRootConversionReach

#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.cost
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Least
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.choose_least
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.child_normal
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.smaller_equal
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.pointwise_eq
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.no_below
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Path
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Root
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.VisitsRoot
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.path_iff
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.last_split
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.alternatives
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.split
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.below_or_same
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.every_path
#check @ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.failure_iff
#check @ObservationBoundary.Test.MinimalRootConversionReach.emit
#check @ObservationBoundary.Test.MinimalRootConversionReach.rules
#check @ObservationBoundary.Test.MinimalRootConversionReach.pt
#check @ObservationBoundary.Test.MinimalRootConversionReach.root0
#check @ObservationBoundary.Test.MinimalRootConversionReach.root1
#check @ObservationBoundary.Test.MinimalRootConversionReach.normal
#check @ObservationBoundary.Test.MinimalRootConversionReach.fork
#check @ObservationBoundary.Test.MinimalRootConversionReach.failure
#check @ObservationBoundary.Test.MinimalRootConversionReach.event
#check @ObservationBoundary.Test.MinimalRootConversionReach.no_such_claim_for_every_pair

#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.cost
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Least
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.choose_least
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.child_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.smaller_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.pointwise_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.no_below
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Path
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Root
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.VisitsRoot
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.path_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.last_split
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.alternatives
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.split
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.below_or_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.every_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.failure_iff
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.emit
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.rules
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.pt
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.root0
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.root1
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.normal
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.fork
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.failure
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.event
#print axioms ObservationBoundary.Test.MinimalRootConversionReach.no_such_claim_for_every_pair
