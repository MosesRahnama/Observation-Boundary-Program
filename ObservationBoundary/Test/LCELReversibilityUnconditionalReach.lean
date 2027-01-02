import ObservationBoundary.Meta.LCELReversibilityUnconditional
import ObservationBoundary.Meta.LCELDpInstance

/-!
# Reach test for `Meta/LCELReversibilityUnconditional.lean`

Exercises every public theorem and definition of the unconditional LCEL closure
module. Each of the seven core targets (Propositions 5.8 and 5.9, three
universal supports, universal stagewise equivalence, and the unconditional
artifact-facing structural-identity theorem) is named in a `#check` and
exercised on the canonical Gödel 1931, benchmark-transport, and DP-emitter
instances.
-/

namespace ObservationBoundary.Test.LCELReversibilityUnconditionalReach

open ObservationBoundary
open ObservationBoundary.LCELSchema
open ObservationBoundary.LCELReversibility
open ObservationBoundary.LCELReversibilityUnconditional
open ObservationBoundary.LCELStructuralIdentity
open ObservationBoundary.LCELDpInstance
open ObservationBoundary.ReflectionSchema

#check @ObservationBoundary.LCELReversibilityUnconditional.semanticBaseLayerSupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.semanticBaseLayerSupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.semanticLicenseTransferSupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.semanticLicenseTransferSupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.semanticReimportTransferSupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.semanticReimportTransferSupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.baseReversibilitySupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.baseReversibilitySupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.licenseIrreversibilitySupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.licenseIrreversibilitySupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.reimportReversibilitySupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.reimportReversibilitySupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.boundaryFactorizationSupport_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.boundaryFactorizationSupport_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.lcel_reversibility_asymmetry_unconditional
#print axioms ObservationBoundary.LCELReversibilityUnconditional.lcel_reversibility_asymmetry_unconditional
#check @ObservationBoundary.LCELReversibilityUnconditional.lcel_boundary_factorization_unconditional
#print axioms ObservationBoundary.LCELReversibilityUnconditional.lcel_boundary_factorization_unconditional
#check @ObservationBoundary.LCELReversibilityUnconditional.stagewiseEquivalent_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.stagewiseEquivalent_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.externalLicenseWitness_iff_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.externalLicenseWitness_iff_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.reimportClassWitness_iff_universal
#print axioms ObservationBoundary.LCELReversibilityUnconditional.reimportClassWitness_iff_universal
#check @ObservationBoundary.LCELReversibilityUnconditional.lcel_structural_identity_unconditional
#print axioms ObservationBoundary.LCELReversibilityUnconditional.lcel_structural_identity_unconditional
#check @ObservationBoundary.LCELReversibilityUnconditional.lcel_structural_identity_bidirectional_unconditional
#print axioms ObservationBoundary.LCELReversibilityUnconditional.lcel_structural_identity_bidirectional_unconditional

/-! ## Concrete instance exercises -/

/-- Reversibility asymmetry on the canonical Gödel 1931 instance. -/
example : LCELReversibilityAsymmetry godel1931LCELInstance :=
  lcel_reversibility_asymmetry_unconditional godel1931LCELInstance

/-- Boundary factorization on the canonical Gödel 1931 instance. -/
example : LCELBoundaryFactorization godel1931LCELInstance :=
  lcel_boundary_factorization_unconditional godel1931LCELInstance

/-- Reversibility asymmetry on the DP-emitter instance. -/
example : LCELReversibilityAsymmetry dpEmitterLCELInstance :=
  lcel_reversibility_asymmetry_unconditional dpEmitterLCELInstance

/-- Boundary factorization on the DP-emitter instance. -/
example : LCELBoundaryFactorization dpEmitterLCELInstance :=
  lcel_boundary_factorization_unconditional dpEmitterLCELInstance

/-- Universal stagewise equivalence between Gödel and DP. -/
example :
    StagewiseEquivalent
      godel1931LCELInstance.comparison.profile.shape
      dpEmitterLCELInstance.comparison.profile.shape :=
  stagewiseEquivalent_universal godel1931LCELInstance dpEmitterLCELInstance

/-- Universal cross-instance external-license equivalence. -/
example :
    godel1931LCELInstance.externalLicenseWitness ↔
      dpEmitterLCELInstance.externalLicenseWitness :=
  externalLicenseWitness_iff_universal godel1931LCELInstance dpEmitterLCELInstance

/-- Universal cross-instance reimport-class equivalence. -/
example :
    godel1931LCELInstance.reimportClassWitness ↔
      dpEmitterLCELInstance.reimportClassWitness :=
  reimportClassWitness_iff_universal godel1931LCELInstance dpEmitterLCELInstance

/-- Unconditional Gödel-to-DP quasi-functor. -/
example : Nonempty (LCELQuasiFunctor godel1931LCELInstance dpEmitterLCELInstance) :=
  lcel_structural_identity_unconditional
    godel1931LCELInstance dpEmitterLCELInstance

/-- Unconditional bidirectional Gödel-to-DP quasi-functor. -/
example :
    Nonempty (LCELQuasiFunctor godel1931LCELInstance dpEmitterLCELInstance)
      ∧ Nonempty (LCELQuasiFunctor dpEmitterLCELInstance godel1931LCELInstance) :=
  lcel_structural_identity_bidirectional_unconditional
    godel1931LCELInstance dpEmitterLCELInstance

end ObservationBoundary.Test.LCELReversibilityUnconditionalReach
