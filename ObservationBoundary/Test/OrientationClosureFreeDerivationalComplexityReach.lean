import ObservationBoundary.Meta.Methods.OrientationClosure.FreeDerivationalComplexity

/-! # FreeDerivationalComplexity reach and axiom check -/

#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_eq_qw
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_eq_qw
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_rootStep
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_rootStep
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_plug_lt
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_plug_lt
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_contextStep
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_contextStep
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_le_freeWeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_le_freeWeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_le_qw
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_le_qw
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_add_two_le_pow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.freeWeight_add_two_le_pow
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.qw_add_two_le_pow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.qw_add_two_le_pow
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.derivation_lt_pow_size
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.derivation_lt_pow_size
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.sucOn
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.sucOn
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.wrapPow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.wrapPow
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_plug
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.relPow_plug
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.unfold_steps
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.unfold_steps
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.reduce_copies
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.reduce_copies
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nestFamily
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nestFamily
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nest
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nest
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_sucOn
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_sucOn
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_nestFamily
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_nestFamily
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_nest
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.termSize_nest
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nestFamily_long_derivation
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nestFamily_long_derivation
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nest_long_derivation
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.nest_long_derivation
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.exponential_sandwich
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.exponential_sandwich
#check @ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.callChain_length_eq
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity.callChain_length_eq

namespace OrientationClosureFreeDerivationalComplexityReach

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.ProcessorSemantics
open ObservationBoundary.Methods.OrientationClosure.SourceChainSoundness
open ObservationBoundary.Methods.OrientationClosure.FreeDerivationalComplexity

/-! The natural-number statements of the module before the generalization are instances of the
general statements. -/

example : ∀ {m : Nat} {t u : FreeTerm Nat}, RelPow ContextStep m t u → m + 2 ≤ 3 ^ termSize t :=
  fun h => derivation_lt_pow_size h

example :
    (∀ {m : Nat} {t u : FreeTerm Nat}, RelPow ContextStep m t u → m + 2 ≤ 3 ^ termSize t) ∧
      ∀ d : Nat, termSize (nest 2 d) = 5 * d + 4 ∧
        ∃ m u, 2 ^ d ≤ m ∧ RelPow ContextStep m (nest 2 d) u :=
  exponential_sandwich

example {m : Nat} {a c : FreeTerm Nat} (h : RelPow FreeRecursiveCallPair m a c) :
    m + recursiveCallRank c = recursiveCallRank a :=
  callChain_length_eq h

/-! Non-vacuity at other variable types: closed terms, Boolean variables and string variables. -/

example : ∃ m u, 2 ^ 3 ≤ m ∧ RelPow ContextStep m (nestFamily (ν := Empty) 2 3) u :=
  nestFamily_long_derivation 2 3

example : termSize (nestFamily (ν := Bool) 2 2) = 14 := rfl

example : termSize (nestFamily (ν := Bool) 3 2) = 16 := rfl

example : RelPow ContextStep 1 (FreeTerm.recur (FreeTerm.var "b") (FreeTerm.var "s") .zero)
    (FreeTerm.var "b") :=
  RelPow.succ (RelPow.zero _) (rootStep_contextStep (.recurZero _ _))

example : 1 + 2 ≤ 3 ^ termSize (FreeTerm.recur (FreeTerm.var "b") (FreeTerm.var "s") .zero) :=
  derivation_lt_pow_size (u := FreeTerm.var "b")
    (RelPow.succ (RelPow.zero _) (rootStep_contextStep (.recurZero _ _)))

example : freeWeight (FreeTerm.var true) < freeWeight (FreeTerm.recur (FreeTerm.var true) .zero .zero) :=
  freeWeight_contextStep (rootStep_contextStep (.recurZero _ _))

end OrientationClosureFreeDerivationalComplexityReach
