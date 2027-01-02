import ObservationBoundary.Meta.UniqueNormalization.ConversionForests

set_option autoImplicit false

namespace ObservationBoundary.Test.ConversionForestsReach

open ObservationBoundary.Meta.UniqueNormalization.Normalization
open ObservationBoundary.Meta.UniqueNormalization.ConversionForests

universe u
variable {X : Type u}

example (L E : X → X → Prop) :
    (∃ S, Subrel S L ∧ FunctionalRel S ∧ SN S ∧ ∀ x y, Conv S x y ↔ E x y) ↔
    Equivalence E ∧
    (∀ ⦃x y⦄, E x y → ∃ z, Star (Inside L E) x z ∧ Star (Inside L E) y z) ∧
    (∀ x, ∃ t, Star (Inside L E) x t ∧ SinkSCC (Inside L E) t) :=
  forest_iff L E

example (R : X → X → Prop) :
    (∃ S, Subrel S R ∧ FunctionalRel S ∧ SN S ∧ ∀ x y, Conv S x y ↔ Conv R x y) ↔
    CR R ∧ ∀ x, ∃ t, Star R x t ∧ SinkSCC R t :=
  conversion_iff R

example [Fintype X] (R : X → X → Prop) :
    HasForest R (Conv R) ↔ CR R := finite_confluence R

example {R : X → X → Prop} {n : X → X} (h : Realizes R n) (w : X → Nat) :
    (∀ ⦃x y⦄, R x y → w x = w y + 1) ↔ ShortestRel R n = R ∧
      ∃ offset : X → Nat, ∀ x, w x = offset (n x) + RootDistance R n x :=
  ranks_iff h w

/-- Every point has a loop and a step to every other point. There are no normal forms.
The finite criterion still supplies a terminating functional restriction. -/
theorem total_boolean : HasForest (fun _ _ : Bool => True) (Conv (fun _ _ : Bool => True)) := by
  apply (finite_confluence _).mpr
  intro _ y z _ _
  exact ⟨z,.single True.intro,.refl⟩

theorem infinite_exception : ¬ HasForest Next (Conv Next) := successor_chain.2

example (R : X → X → Prop) :
    UNR R ↔ ∃ S, Subrel S (NormalizingCore R) ∧ FunctionalRel S ∧
      ∀ x y, Conv S x y ↔ Conv (NormalizingCore R) x y := reduction_iff R

example (R : X → X → Prop) :
    UNC R ↔ ∃ S : NormalizingCarrier R → NormalizingCarrier R → Prop,
      Subrel S (NormalizingCore R) ∧ FunctionalRel S ∧
      ∀ x y, Conv S x y ↔ Conv R x.val y.val := ambient_iff R

example (R : X → X → Prop) :
    NFP R ↔ ∃ S : ConvertibleCarrier R → ConvertibleCarrier R → Prop,
      Subrel S (ConvertibleRestriction R R) ∧ FunctionalRel S ∧
      ∀ x y, Conv S x y ↔ Conv R x.val y.val := property_iff R

end ObservationBoundary.Test.ConversionForestsReach

#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Inside
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasForest
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Terminal
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Directed
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.functional_cr
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.within_class
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_necessary
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.trim
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Destination
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_destination
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_of_destinations
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_forest_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.conversion_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_confluence
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Next
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.successor_chain
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.UnitRank
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.EqualLengths
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.path_sum
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_formula
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.fixed_of_unit
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.lengths_iff_fixed
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_iff_fixed
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ranks_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.least_unit
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Selector
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasSelector
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_selector
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forced_normalization
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.selector_iff_forest
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_of_wn
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.reduction_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.OnDomain
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ambient_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.property_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ConversionForests.domain_termination
#check @ObservationBoundary.Test.ConversionForestsReach.total_boolean
#check @ObservationBoundary.Test.ConversionForestsReach.infinite_exception

#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasForest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Directed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.functional_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.within_class
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_necessary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.trim
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_of_destinations
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_forest_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.conversion_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.finite_confluence
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Next
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.successor_chain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.UnitRank
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.EqualLengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.path_sum
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_formula
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.fixed_of_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.lengths_iff_fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.unit_iff_fixed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ranks_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.least_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.Selector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.HasSelector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forest_selector
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.forced_normalization
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.selector_iff_forest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.terminal_of_wn
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.reduction_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.OnDomain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.ambient_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.property_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ConversionForests.domain_termination
#print axioms ObservationBoundary.Test.ConversionForestsReach.total_boolean
#print axioms ObservationBoundary.Test.ConversionForestsReach.infinite_exception
