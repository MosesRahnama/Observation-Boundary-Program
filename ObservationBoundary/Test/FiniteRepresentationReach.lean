import ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation

set_option autoImplicit false

namespace ObservationBoundary.Test.FiniteRepresentationReach
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation

universe u v
variable {σ : Type u} {ν : Type v}

example (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) :
    (∃ g : PGraph A R, g.Tight ∧ g.Universal) ↔
      ∀ x y z, DownOn A R x y → DownOn A R y z → DownOn A R x z :=
  tight_iff A R

example {A : List (Term (σ ⊕ σ) ν)} {R : TRS (σ ⊕ σ) ν}
    (ha : Coalgebra A) (hr : ConstructorRules R) :
    (∃ g : TermTargetedPGraph A R, g.graph.Complete ∧ RootStepsRepresented A R g.graph) ↔
      ∀ x y z, DownOn A R x y → DownOn A R y z → DownOn A R x z :=
  targeted_iff ha hr

example : Section7FiniteTargetedModels σ ν ↔ Section7TranslationDownOnTrans σ ν :=
  class_iff σ ν

abbrev T := Term (Bool ⊕ Bool) Unit
def d : T := .app (.inr false) []
def a : T := .app (.inl false) []
def b : T := .app (.inl true) []
def rule (t : T) : Rule (Bool ⊕ Bool) Unit := ⟨d,t,rfl⟩
def carrier := [a,d,b]

theorem coal : Coalgebra carrier := by
  change Coalgebra (coalgebraOf [a,d,b])
  exact coalgebra_coalgebraOf _

theorem ctor (rhs : List T) : ConstructorRules (rhs.map rule) := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨false,[],rfl,by simp⟩

theorem positive : failure carrier [rule a] = none := by decide
theorem negative : failure carrier [rule a,rule b] = some (a,d,b) := by decide

theorem positive_model : Model carrier [rule a] :=
  (failure_none_iff_model coal (ctor [a])).mp positive

theorem negative_model : ¬ Model carrier [rule a,rule b] :=
  (failure_some_iff_no_model coal (ctor [a,b])).mp ⟨_,negative,failure_sound negative⟩
end ObservationBoundary.Test.FiniteRepresentationReach

#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Composes
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Route
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_down
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_tight
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.join_path
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.common_destination
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.finite_fan
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Destination
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.destinations
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_representation
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.universal_composes
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.graph_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.maximal_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Model
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.targeted_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.class_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Broken
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_sound
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_none_iff_model
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_some_iff_no_model
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.decideModel
#check @ObservationBoundary.Test.FiniteRepresentationReach.T
#check @ObservationBoundary.Test.FiniteRepresentationReach.d
#check @ObservationBoundary.Test.FiniteRepresentationReach.a
#check @ObservationBoundary.Test.FiniteRepresentationReach.b
#check @ObservationBoundary.Test.FiniteRepresentationReach.rule
#check @ObservationBoundary.Test.FiniteRepresentationReach.carrier
#check @ObservationBoundary.Test.FiniteRepresentationReach.coal
#check @ObservationBoundary.Test.FiniteRepresentationReach.ctor
#check @ObservationBoundary.Test.FiniteRepresentationReach.positive
#check @ObservationBoundary.Test.FiniteRepresentationReach.negative
#check @ObservationBoundary.Test.FiniteRepresentationReach.positive_model
#check @ObservationBoundary.Test.FiniteRepresentationReach.negative_model

#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Composes
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Route
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_down
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_tight
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.join_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.common_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.finite_fan
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.destinations
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_representation
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.universal_composes
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.graph_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.maximal_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.targeted_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.class_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Broken
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_none_iff_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_some_iff_no_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.decideModel
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.T
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.d
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.a
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.b
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.rule
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.carrier
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.coal
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.ctor
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.positive
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.negative
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.positive_model
#print axioms ObservationBoundary.Test.FiniteRepresentationReach.negative_model
