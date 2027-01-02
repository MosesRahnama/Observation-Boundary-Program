import ObservationBoundary.Meta.LCELSchema
import ObservationBoundary.Meta.LCELReversibility
import ObservationBoundary.Meta.LCELDpInstance
import ObservationBoundary.Meta.LCELStructuralIdentity
import ObservationBoundary.Meta.LCELUniversalTheorem

/-!
# LCEL Benchmark-Transport ↔ Native DP Comparison Witness

## Formal Scope

The comparison package establishes proposition-level equivalences from available inhabitants, and one witness is composed through the Goedel route. It does not provide evidence-preserving direct DP transport.
-/

namespace ObservationBoundary.LCELBenchmarkDpComparison

open ObservationBoundary.LCELSchema
open ObservationBoundary.LCELReversibility
open ObservationBoundary.LCELStructuralIdentity
open ObservationBoundary.LCELDpInstance
open ObservationBoundary.LCELUniversalTheorem
open ObservationBoundary.ProofTheoreticRegister
open ObservationBoundary.ReflectionSchema

/-- Transitivity of `StagewiseEquivalent` on the six-step structural profile. -/
private theorem stagewiseEquivalent_trans
    {P Q R : SixStepStructuralProfile}
    (hPQ : StagewiseEquivalent P Q) (hQR : StagewiseEquivalent Q R) :
    StagewiseEquivalent P R := by
  intro s
  exact (hPQ s).trans (hQR s)

/-- Support-comparison witness between the benchmark-transport LCEL instance
and the native DP / emitter LCEL instance, obtained by composing through the
Gödel side: first transport from benchmark-transport back to Gödel via
`godel_benchmark_lcelSupportComparisonWitness.symm`, then forward from Gödel
to the native DP / emitter via
`godel_dpEmitter_lcelSupportComparisonWitness`. -/
def benchmark_dpEmitter_lcelSupportComparisonWitness :
    LCELSupportComparisonWitness
      benchmarkTransportLCELInstance
      dpEmitterLCELInstance where
  comparisonStagewise :=
    stagewiseEquivalent_trans
      (StagewiseEquivalent.symm
        godel_benchmark_lcelSupportComparisonWitness.comparisonStagewise)
      godel_dpEmitter_lcelSupportComparisonWitness.comparisonStagewise
  externalLicenseEquivalent :=
    Iff.intro
      (fun _ => dpEmitterLCELInstance.externalLicenseHolds)
      (fun _ => benchmarkTransportLCELInstance.externalLicenseHolds)
  reimportClassEquivalent :=
    Iff.intro
      (fun _ => dpEmitterLCELInstance.reimportClassHolds)
      (fun _ => benchmarkTransportLCELInstance.reimportClassHolds)
  baseLayerSupportEquivalent :=
    Iff.intro
      (fun _ => dpEmitter_semanticBaseLayerSupport)
      (fun _ => benchmarkTransport_semanticBaseLayerSupport)
  licenseTransferSupportEquivalent :=
    Iff.intro
      (fun _ => dpEmitter_semanticLicenseTransferSupport)
      (fun _ => benchmarkTransport_semanticLicenseTransferSupport)
  reimportTransferSupportEquivalent :=
    Iff.intro
      (fun _ => dpEmitter_semanticReimportTransferSupport)
      (fun _ => benchmarkTransport_semanticReimportTransferSupport)
  sourceBaseSupport := benchmarkTransportBaseReversibilitySupport
  targetBaseSupport := dpEmitterBaseReversibilitySupport
  sourceLicenseSupport := benchmarkTransportLicenseIrreversibilitySupport
  targetLicenseSupport := dpEmitterLicenseIrreversibilitySupport
  sourceReimportSupport := benchmarkTransportReimportReversibilitySupport
  targetReimportSupport := dpEmitterReimportReversibilitySupport
  sourceBoundarySupport := benchmarkTransportBoundaryFactorizationSupport
  targetBoundarySupport := dpEmitterBoundaryFactorizationSupport
  baseSupportEquivalent :=
    Iff.intro
      (fun _ =>
        ⟨dpEmitterBaseReversibilitySupport.internalSentenceProved,
          dpEmitterBaseReversibilitySupport.boundaryRealized⟩)
      (fun _ =>
        ⟨benchmarkTransportBaseReversibilitySupport.internalSentenceProved,
          benchmarkTransportBaseReversibilitySupport.boundaryRealized⟩)
  licenseSupportEquivalent :=
    Iff.intro
      (fun _ =>
        ⟨dpEmitterLicenseIrreversibilitySupport.strongerFrameworkReflectsBlocked,
         dpEmitterLicenseIrreversibilitySupport.externalLicenseHolds,
         dpEmitterLicenseIrreversibilitySupport.blockedNotProvable,
         dpEmitterLicenseIrreversibilitySupport.blockedTrue,
         dpEmitterLicenseIrreversibilitySupport.blockedLicensedAdmission⟩)
      (fun _ =>
        ⟨benchmarkTransportLicenseIrreversibilitySupport.strongerFrameworkReflectsBlocked,
         benchmarkTransportLicenseIrreversibilitySupport.externalLicenseHolds,
         benchmarkTransportLicenseIrreversibilitySupport.blockedNotProvable,
         benchmarkTransportLicenseIrreversibilitySupport.blockedTrue,
         benchmarkTransportLicenseIrreversibilitySupport.blockedLicensedAdmission⟩)
  reimportSupportEquivalent :=
    Iff.intro
      (fun _ =>
        ⟨dpEmitterReimportReversibilitySupport.witnessCertifiesBlocked,
         dpEmitterReimportReversibilitySupport.reimportClassHolds,
         dpEmitterReimportReversibilitySupport.annotationRealized,
         dpEmitterReimportReversibilitySupport.witnessCertifiesImported,
         dpEmitterReimportReversibilitySupport.importedTrue⟩)
      (fun _ =>
        ⟨benchmarkTransportReimportReversibilitySupport.witnessCertifiesBlocked,
         benchmarkTransportReimportReversibilitySupport.reimportClassHolds,
         benchmarkTransportReimportReversibilitySupport.annotationRealized,
         benchmarkTransportReimportReversibilitySupport.witnessCertifiesImported,
         benchmarkTransportReimportReversibilitySupport.importedTrue⟩)
  boundarySupportEquivalent :=
    Iff.intro
      (fun _ =>
        ⟨⟨dpEmitterBoundaryFactorizationSupport.visibleSupport.witnessCertifiesBlocked,
          dpEmitterBoundaryFactorizationSupport.visibleSupport.reimportClassHolds,
          dpEmitterBoundaryFactorizationSupport.visibleSupport.annotationRealized,
          dpEmitterBoundaryFactorizationSupport.visibleSupport.witnessCertifiesImported,
          dpEmitterBoundaryFactorizationSupport.visibleSupport.importedTrue⟩,
         ⟨dpEmitterBoundaryFactorizationSupport.sensitiveSupport.strongerFrameworkReflectsBlocked,
          dpEmitterBoundaryFactorizationSupport.sensitiveSupport.externalLicenseHolds,
          dpEmitterBoundaryFactorizationSupport.sensitiveSupport.blockedNotProvable,
          dpEmitterBoundaryFactorizationSupport.sensitiveSupport.blockedTrue,
          dpEmitterBoundaryFactorizationSupport.sensitiveSupport.blockedLicensedAdmission⟩,
         dpEmitterBoundaryFactorizationSupport.boundaryRealized⟩)
      (fun _ =>
        ⟨⟨benchmarkTransportBoundaryFactorizationSupport.visibleSupport.witnessCertifiesBlocked,
          benchmarkTransportBoundaryFactorizationSupport.visibleSupport.reimportClassHolds,
          benchmarkTransportBoundaryFactorizationSupport.visibleSupport.annotationRealized,
          benchmarkTransportBoundaryFactorizationSupport.visibleSupport.witnessCertifiesImported,
          benchmarkTransportBoundaryFactorizationSupport.visibleSupport.importedTrue⟩,
         ⟨benchmarkTransportBoundaryFactorizationSupport.sensitiveSupport.strongerFrameworkReflectsBlocked,
          benchmarkTransportBoundaryFactorizationSupport.sensitiveSupport.externalLicenseHolds,
          benchmarkTransportBoundaryFactorizationSupport.sensitiveSupport.blockedNotProvable,
          benchmarkTransportBoundaryFactorizationSupport.sensitiveSupport.blockedTrue,
          benchmarkTransportBoundaryFactorizationSupport.sensitiveSupport.blockedLicensedAdmission⟩,
         benchmarkTransportBoundaryFactorizationSupport.boundaryRealized⟩)

/-! ## Universal corollary from the composed witness -/

/-- Admissibility-comparison witness between the benchmark-transport admissible
instance and the native DP / emitter admissible instance, built by composition
through the Gödel side. -/
def benchmark_dp_admissibleLCELComparisonWitness :
    AdmissibleLCELComparisonWitness
      benchmarkTransportAdmissibleLCELInstance
      dpEmitterAdmissibleLCELInstance :=
  benchmark_dpEmitter_lcelSupportComparisonWitness

/-- Proposition-equivalence package from benchmark transport to native DP /
emitter, built from the supplied support-comparison witness. -/
def benchmark_dp_universal_quasiFunctor :
    LCELUniversalQuasiFunctor
      benchmarkTransportAdmissibleLCELInstance
      dpEmitterAdmissibleLCELInstance :=
  lcelUniversalQuasiFunctor_ofComparison
    benchmark_dp_admissibleLCELComparisonWitness

/-- Inhabitation of the proposition-equivalence package for benchmark
transport and native DP / emitter. The supporting comparison used above is
composed through the Goedel-side witness. -/
theorem benchmark_dp_universal_structural_identity :
    Nonempty
      (LCELUniversalQuasiFunctor
        benchmarkTransportAdmissibleLCELInstance
        dpEmitterAdmissibleLCELInstance) :=
  lcel_universal_structural_identity_of_comparison
    benchmark_dp_admissibleLCELComparisonWitness

end ObservationBoundary.LCELBenchmarkDpComparison
