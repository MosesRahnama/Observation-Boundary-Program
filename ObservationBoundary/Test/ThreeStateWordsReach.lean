import ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords

set_option autoImplicit false

namespace ObservationBoundary.Test.ThreeStateWordsReach

open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords
open ObservationBoundary.Meta.UniqueNormalization.ThreeValueSeparation (flip3)

theorem all_lengths (w : Word) :
    UNconv (rules (term false w) Z) ∧ UNconv (rules Z (term true w)) :=
  ⟨(both w).1.1,(both w).2.1⟩

theorem exact_cover (H : V → V → Prop) : Hits H ↔ ∀ i, H i (flip3 i) := exact_hitting H

theorem no_odd_binary (n : Nat) (I : SymbolInterp Nat Bool) (ρ : Nat → Bool) :
    ¬ Separates I ρ (rhs (2*n+1)) Z := by
  intro h
  have lo := odd_lower h
  simp at lo

theorem every_even (n : Nat) : Separates binary (fun _ => false) (rhs (2*n)) Z :=
  even_model n

theorem sharp (n : Nat) :
    (∃ i, Separates (op (diagTable (.succ (chain (2*n+1))) i)) (fun _ => 0) (rhs (2*n+1)) Z) ∧
    ∀ (M : Type) [Fintype M] (I : SymbolInterp Nat M) (ρ : Nat → M),
      Separates I ρ (rhs (2*n+1)) Z → 3 ≤ Fintype.card M :=
  ⟨three_model _,fun _ _ _ _ h => odd_lower h⟩

end ObservationBoundary.Test.ThreeStateWordsReach

#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.V
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.holds
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.starts
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.swap_preserves
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel_preserves
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.covered
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Word
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.run
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.invariant
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.hitting
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.trial
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Hits
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testZero
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testTwo
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testOne
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_zero
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_one
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_two
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.exact_hitting
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.term
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_var
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.valid_inputs
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.op
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.eval
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diagTable
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_op
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_eq
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_curve
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.left_words
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.vertical
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curveTable
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_op
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_diag
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_eq
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.right_words
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.both
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.rhs
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary_even
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.even_model
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.col
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.iterate
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain_eval
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_return
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.separate_values
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_third
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.at_least_two
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_lower
#check @ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.three_model
#check @ObservationBoundary.Test.ThreeStateWordsReach.all_lengths
#check @ObservationBoundary.Test.ThreeStateWordsReach.exact_cover
#check @ObservationBoundary.Test.ThreeStateWordsReach.no_odd_binary
#check @ObservationBoundary.Test.ThreeStateWordsReach.every_even
#check @ObservationBoundary.Test.ThreeStateWordsReach.sharp

#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.V
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.holds
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.starts
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.swap_preserves
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.channel_preserves
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.covered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Word
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.run
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.invariant
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.hitting
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.trial
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.Hits
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testZero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testTwo
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.testOne
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.exact_hitting
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.term
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.only_var
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.valid_inputs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.eval
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diagTable
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.diag_curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.left_words
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.vertical
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curveTable
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_op
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.curve_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.right_words
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.both
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.binary_even
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.even_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.col
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.iterate
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.chain_eval
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_return
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.separate_values
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_third
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.at_least_two
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.odd_lower
#print axioms ObservationBoundary.Meta.UniqueNormalization.ThreeStateWords.three_model
#print axioms ObservationBoundary.Test.ThreeStateWordsReach.all_lengths
#print axioms ObservationBoundary.Test.ThreeStateWordsReach.exact_cover
#print axioms ObservationBoundary.Test.ThreeStateWordsReach.no_odd_binary
#print axioms ObservationBoundary.Test.ThreeStateWordsReach.every_even
#print axioms ObservationBoundary.Test.ThreeStateWordsReach.sharp
