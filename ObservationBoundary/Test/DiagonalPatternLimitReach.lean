import ObservationBoundary.Meta.UniqueNormalization.Fence
import ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit

set_option autoImplicit false

namespace ObservationBoundary.Test.DiagonalPatternLimitReach
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit
open ObservationBoundary.Meta.UniqueNormalization.KO7Fence
open ObservationBoundary.Meta.UniqueNormalization.Normalization (CR Conv NF)

theorem seven_symbols (R : TRS Nat Nat) :
    ¬ ∀ a b, Ground a → Ground b → ((∃ y, rootStep R (.app 6 [a,b]) y) ↔ a ≠ b) :=
  guard_impossible 6 1 0 2 (by decide) R

theorem pair_conversion : Conv (Step ko7TRS) tVoid tIntVoid :=
  .trans _ _ _ (.symm _ _ (.rel _ _ step_diag_void))
    (.trans _ _ _ (.rel _ _ step_diag_int) (.rel _ _ step_intMergeVV_intVoid))

theorem cost {S : Term Nat Nat → Term Nat Nat → Prop}
    (keeps : ∀ x y, Conv (Step ko7TRS) x y → Conv S x y) (cr : CR S) :
    (∃ u, S tVoid u) ∨ (∃ v, S tIntVoid v) :=
  completion_cost (by intro eq; cases eq) pair_conversion keeps cr

theorem no_repair {S : Term Nat Nat → Term Nat Nat → Prop}
    (keeps : ∀ x y, Conv (Step ko7TRS) x y → Conv S x y)
    (nf : ∀ x, NormalForm ko7TRS x → NF S x) : ¬ CR S := by
  intro cr
  rcases cost keeps cr with ⟨u,h⟩ | ⟨v,h⟩
  · exact nf _ tVoid_normalForm u h
  · exact nf _ tIntVoid_normalForm v h
end ObservationBoundary.Test.DiagonalPatternLimitReach

#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.unary
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.pair
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.Matches
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_const
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_unary
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_tower
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower_injective
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase_tower
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.replace_tail
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.diagonal_of_match
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.bounded_obstruction
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.finite_obstruction
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.redex_iff
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.guard_impossible
#check @ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.completion_cost
#check @ObservationBoundary.Test.DiagonalPatternLimitReach.seven_symbols
#check @ObservationBoundary.Test.DiagonalPatternLimitReach.pair_conversion
#check @ObservationBoundary.Test.DiagonalPatternLimitReach.cost
#check @ObservationBoundary.Test.DiagonalPatternLimitReach.no_repair

#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.Matches
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_const
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower_injective
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase_tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.replace_tail
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.diagonal_of_match
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.bounded_obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.finite_obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.redex_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.guard_impossible
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.completion_cost
#print axioms ObservationBoundary.Test.DiagonalPatternLimitReach.seven_symbols
#print axioms ObservationBoundary.Test.DiagonalPatternLimitReach.pair_conversion
#print axioms ObservationBoundary.Test.DiagonalPatternLimitReach.cost
#print axioms ObservationBoundary.Test.DiagonalPatternLimitReach.no_repair
