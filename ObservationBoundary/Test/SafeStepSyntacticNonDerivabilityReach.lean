import ObservationBoundary.Meta.SafeStep.SigmaFreeAlgebra
import ObservationBoundary.Meta.SafeStep.SyntacticNonDerivability

namespace SafeStepSyntacticNonDerivabilityReach

open ObservationBoundary Trace
open ObservationBoundary.Meta.SafeStep.SigmaFreeAlgebra
open ObservationBoundary.Meta.SafeStep.SyntacticNonDerivability

-- The headline theorem `disequality_not_sigma_expressible` is an
-- unconditional proven proposition discharged by the SigmaFreeAlgebra
-- substitution-invariance lemma. The file asserts the
-- unconditional form by name and confirms the seven-arity `SigmaTerm`
-- plus variable-slot signature is in scope.
#check @SigmaTerm
#check @evalSigma
#check @evalSigma_non_leaf_never_void
#check @substitution_invariance
#check @disequality_is_not_substitution_invariant
#check @disequality_not_sigma_expressible_unconditional
#check @disequality_not_sigma_expressible
#check @safestep_guard_requires_external_observer

example : ¬ ∃ (t : SigmaTerm),
    ∀ (a b : SigmaTerm),
      (a ≠ b) ↔ (evalSigma a b t ≠ SigmaTerm.void) :=
  disequality_not_sigma_expressible_unconditional

example : ¬ ∃ (t : SigmaTerm),
    ∀ (a b : SigmaTerm),
      (a ≠ b) ↔ (evalSigma a b t ≠ SigmaTerm.void) :=
  disequality_not_sigma_expressible

#print axioms evalSigma_non_leaf_never_void
#print axioms disequality_not_sigma_expressible_unconditional
#print axioms disequality_not_sigma_expressible

end SafeStepSyntacticNonDerivabilityReach
