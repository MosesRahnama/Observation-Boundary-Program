import ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction

set_option autoImplicit false

namespace ObservationBoundary.Test.PeriodicObstructionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ThreeArgumentSeparation PeriodicObstruction
open ForcedFixedPoint (s)

theorem proposed_four {I : SymbolInterp Nat (Fin 4)} {ρ : Nat → Fin 4}
    (e : s I = four) : ¬ Separates I ρ Z (family 2) := by
  intro h
  apply excludes h
  rw [e]
  exact cycle_test

theorem individual (n : Nat) : UNconv (rules Z (family n)) ∧ UNred (rules Z (family n)) :=
  (result n).2

theorem no_finite_permutation {M : Type*} [Finite M] (p : M → M)
    (hi : Function.Injective p) :
    ∃ n, ∀ (I : SymbolInterp Nat M) (ρ : Nat → M), s I = p →
      ¬ Separates I ρ Z (family n) := by
  obtain ⟨n,per⟩ := finite_permutation hi
  refine ⟨n,fun I ρ e h => excludes h ?_⟩
  rw [e]
  exact per

end ObservationBoundary.Test.PeriodicObstructionReach

#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.curve
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.times
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.family
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.Period
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.impossible
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.eval_times
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.excludes
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.legal
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.tail
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.table
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.model
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.separates
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.result
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.four
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.cycle_test
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.pick
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.small_map
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.no_common
#check @ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.finite_permutation
#check @ObservationBoundary.Test.PeriodicObstructionReach.proposed_four
#check @ObservationBoundary.Test.PeriodicObstructionReach.individual
#check @ObservationBoundary.Test.PeriodicObstructionReach.no_finite_permutation

#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.times
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.family
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.Period
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.impossible
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.eval_times
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.tail
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.table
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.result
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.four
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.cycle_test
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.pick
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.small_map
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.no_common
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.finite_permutation
#print axioms ObservationBoundary.Test.PeriodicObstructionReach.proposed_four
#print axioms ObservationBoundary.Test.PeriodicObstructionReach.individual
#print axioms ObservationBoundary.Test.PeriodicObstructionReach.no_finite_permutation
