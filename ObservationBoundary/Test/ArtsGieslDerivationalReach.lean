import ObservationBoundary.Meta.ProofTheoreticRegister
import ObservationBoundary.Meta.DependencyPairs_KernelFirstOrder
import Mathlib.Tactic

namespace ArtsGieslDerivationalReach

open ObservationBoundary

instance : Fintype ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol where
  elems :=
    { ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.void,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.delta,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.integrate,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.merge,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.app,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.recD,
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol.eqW }
  complete := by
    intro s
    cases s <;> simp

example : True := by
  have := @ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.mk
  trivial

#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.graphConstructionBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.graphConstructionBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.singleApplicationBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.singleApplicationBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.totalCertificateBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.totalCertificateBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.AffineBaseOrderBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.AffineBaseOrderBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.DependencyPairCountBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.DependencyPairCountBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ArtsGieslSingleApplicationAudit
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ArtsGieslSingleApplicationAudit
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_fixedFiniteTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_fixedFiniteTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_fixedFiniteTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_fixedFiniteTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial
#check ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_pairCountBound
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_pairCountBound
#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.canonicalAudit
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.canonicalAudit
#check ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount
#check ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount_le_ruleCount_mul_signatureSize
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount_le_ruleCount_mul_signatureSize
#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteHeadRuleEngine
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteHeadRuleEngine
#check ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteHeadRuleEngine
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteHeadRuleEngine
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteHeadRuleTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteHeadRuleTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteHeadRuleTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteHeadRuleTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteHeadRuleTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteHeadRuleTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount
#check ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount_le_ruleCount_mul_signatureSize
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount_le_ruleCount_mul_signatureSize
#check ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteFirstOrderEngine
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteFirstOrderEngine
#check ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteFirstOrderEngine
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteFirstOrderEngine
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteFirstOrderTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteFirstOrderTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteFirstOrderTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteFirstOrderTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteFirstOrderTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteFirstOrderTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS
#check ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit
#check ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_step_duplicating_recursor_via_fixedFiniteTRS
#print axioms ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_step_duplicating_recursor_via_fixedFiniteTRS

def idAffineBaseOrderBound :
    ObservationBoundary.ArtsGieslDerivationalComplexity.AffineBaseOrderBound (fun n => n) where
  coefficient := 1
  constant := 0
  bound := by
    intro n
    omega

noncomputable def ko7Audit :
    ObservationBoundary.ArtsGieslDerivationalComplexity.ArtsGieslSingleApplicationAudit
      (ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteFirstOrderEngine
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine) :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.canonicalAudit
    (ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteFirstOrderEngine
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine)
    1
    (fun n => n)
    1

noncomputable def ko7HeadAudit :
    ObservationBoundary.ArtsGieslDerivationalComplexity.ArtsGieslSingleApplicationAudit
      (ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteHeadRuleEngine
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine) :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.canonicalAudit
    (ObservationBoundary.ArtsGieslDerivationalComplexity.FixedFiniteTRS.ofFiniteHeadRuleEngine
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine)
    1
    (fun n => n)
    1

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.agLicenseOverhead = 18 :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_license_overhead_eq

example :
    ObservationBoundary.ProofTheoreticRegister.agLicenseOverhead = 18 :=
  ObservationBoundary.ProofTheoreticRegister.ag_license_overhead_eq

example (K : Nat) :
    ObservationBoundary.StepDuplicating.StepDuplicatingSchema.BaseDuplicatingSystem.residualProofWork K
      + ObservationBoundary.ProofTheoreticRegister.agLicenseOverhead =
        K + ObservationBoundary.ProofTheoreticRegister.agLicenseOverhead :=
  ObservationBoundary.ProofTheoreticRegister.ag_proof_length_on_step_duplicating_recursor K

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.totalProofLength ≤
      ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS.singleApplicationBound
        ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.constructionConstant
        ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.baseOrderProofLength
        ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_fixedFiniteTRS
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.totalProofLength ≤
      ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS.graphConstructionBound
        ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.constructionConstant
        +
          (ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound.coefficient
            * ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS.dependencyPairCount
            +
              ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound.constant)
        + ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.totalProofLength ≤
      ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorTRS.graphConstructionBound
        ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.constructionConstant
        +
          (ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound.coefficient
            * ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorPairCountBound.bound
            +
              ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound.constant)
        + ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_pairCountBound
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAffineBaseOrderBound
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorPairCountBound

example (K : Nat) :
    ObservationBoundary.ArtsGieslDerivationalComplexity.stepDuplicatingRecursorAudit.totalProofLength
      + ObservationBoundary.StepDuplicating.StepDuplicatingSchema.BaseDuplicatingSystem.residualProofWork K ≤
        K + ObservationBoundary.ArtsGieslDerivationalComplexity.agLicenseOverhead :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_step_duplicating_recursor_via_fixedFiniteTRS K

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine ≤
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size
          * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount_le_ruleCount_mul_signatureSize
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine

example :
    (ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteHeadRuleEngine
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine).bound =
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size
          * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol :=
  rfl

example :
    (ObservationBoundary.ArtsGieslDerivationalComplexity.dependencyPairCountBound_of_finiteFirstOrderEngine
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine).bound =
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size
          * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol :=
  rfl

example :
    ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount
      ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine ≤
        ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size
          * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount_le_ruleCount_mul_signatureSize
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine

example :
    ko7HeadAudit.totalProofLength ≤
      ko7HeadAudit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + ko7HeadAudit.baseOrderProofLength
          (ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount
            ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine)
      + ko7HeadAudit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteHeadRuleTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine
    ko7HeadAudit

example (residualCost : Nat) :
    ko7HeadAudit.totalProofLength + residualCost ≤
      ko7HeadAudit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + ko7HeadAudit.baseOrderProofLength
          (ObservationBoundary.ArtsGieslDerivationalComplexity.finiteHeadRuleEngineExtractedPairCount
            ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine)
      + ko7HeadAudit.soundnessConstant
      + residualCost :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteHeadRuleTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine
    ko7HeadAudit
    residualCost

example :
    ko7HeadAudit.totalProofLength ≤
      ko7HeadAudit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + (idAffineBaseOrderBound.coefficient
          * (ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine.rules.size
              * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol)
          + idAffineBaseOrderBound.constant)
      + ko7HeadAudit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteHeadRuleTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7HeadEngine
    ko7HeadAudit
    idAffineBaseOrderBound

example :
    ko7Audit.totalProofLength ≤
      ko7Audit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + ko7Audit.baseOrderProofLength
          (ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount
            ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine)
      + ko7Audit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_proof_length_on_finiteFirstOrderTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine
    ko7Audit

example (residualCost : Nat) :
    ko7Audit.totalProofLength + residualCost ≤
      ko7Audit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + ko7Audit.baseOrderProofLength
          (ObservationBoundary.ArtsGieslDerivationalComplexity.finiteFirstOrderEngineExtractedPairCount
            ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine)
      + ko7Audit.soundnessConstant
      + residualCost :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.ag_total_certificate_length_on_finiteFirstOrderTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine
    ko7Audit
    residualCost

example :
    ko7Audit.totalProofLength ≤
      ko7Audit.constructionConstant
        * ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size ^ 2
        * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol
      + (idAffineBaseOrderBound.coefficient
          * (ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine.rules.size
              * Fintype.card ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.Symbol)
          + idAffineBaseOrderBound.constant)
      + ko7Audit.soundnessConstant :=
  ObservationBoundary.ArtsGieslDerivationalComplexity.arts_giesl_derivational_overhead_polynomial_of_finiteFirstOrderTRS
    ObservationBoundary.DependencyPairsFragment.KernelFirstOrder.ko7Engine
    ko7Audit
    idAffineBaseOrderBound

end ArtsGieslDerivationalReach
