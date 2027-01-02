import ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction

set_option autoImplicit false

namespace ObservationBoundary.Test.InvolutionObstructionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint (s)

theorem small {M : Type} [Fintype M] (h : Fintype.card M ≤ 2)
    (I : SymbolInterp Nat M) (ρ : Nat → M) : ¬ Separates I ρ Z full :=
  fun e => (by omega : ¬ 3 ≤ Fintype.card M) (lower e)

theorem unlimited {M : Type*} (I : SymbolInterp Nat M) (ρ : Nat → M)
    (inv : Function.Involutive (s I)) : ¬ Separates I ρ Z full :=
  fun h => full_excludes h inv

theorem positive : UNconv (rules Z full) ∧ UNred (rules Z full) := result.2

end ObservationBoundary.Test.InvolutionObstructionReach

#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.expr
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.obstruction
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.excludes
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full_excludes
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short_excludes
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.lower
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.cycle
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.table
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.model
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.all_inputs
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.separates
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.legal
#check @ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.result
#check @ObservationBoundary.Test.InvolutionObstructionReach.small
#check @ObservationBoundary.Test.InvolutionObstructionReach.unlimited
#check @ObservationBoundary.Test.InvolutionObstructionReach.positive

#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.expr
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.full_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.short_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.lower
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.table
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.all_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.InvolutionObstruction.result
#print axioms ObservationBoundary.Test.InvolutionObstructionReach.small
#print axioms ObservationBoundary.Test.InvolutionObstructionReach.unlimited
#print axioms ObservationBoundary.Test.InvolutionObstructionReach.positive
