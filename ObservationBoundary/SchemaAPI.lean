-- Core schema and barrier theorems
import ObservationBoundary.Meta.StepDuplicatingSchema
import ObservationBoundary.Meta.FreeStepDuplicatingSyntax
import ObservationBoundary.Meta.FreeStepDuplicatingTraceBridge

-- Nonlinear scalar barrier extensions
import ObservationBoundary.Meta.QuadraticBarrier
import ObservationBoundary.Meta.QuadraticCrossTermBarrier
import ObservationBoundary.Meta.MultilinearBarrier
import ObservationBoundary.Meta.PolynomialBarrierGeneral
import ObservationBoundary.Meta.WPO_PolynomialBarrier
import ObservationBoundary.Meta.MaxBarrier
import ObservationBoundary.Meta.ArcticBarrier
import ObservationBoundary.Meta.TropicalBarrier

-- Max-aggregative depth barrier (schema + KO7)
import ObservationBoundary.Meta.DepthBarrier

-- Affine-bound sharpness
import ObservationBoundary.Meta.AffineThresholdSharpness

-- Vector / matrix-side barriers
import ObservationBoundary.Meta.MatrixBarrier2
import ObservationBoundary.Meta.MatrixBarrierD
import ObservationBoundary.Meta.MatrixBarrierLex
import ObservationBoundary.Meta.MatrixBarrierLexD
import ObservationBoundary.Meta.MatrixBarrierLexPermD
import ObservationBoundary.Meta.MatrixBarrierMix2
import ObservationBoundary.Meta.MatrixBarrierFunctional
import ObservationBoundary.Meta.MatrixBarrierArbitrary
import ObservationBoundary.Meta.MatrixBarrierArbitrary_Instances
import ObservationBoundary.Meta.MatrixBarrierArcticTropical
import ObservationBoundary.Meta.MatrixBarrierArcticTropical_Instances
import ObservationBoundary.Meta.ScalarProjectionBarrier
import ObservationBoundary.Meta.ProjectedPrimaryBarrier
import ObservationBoundary.Meta.MatrixProjectionCoverage
import ObservationBoundary.Meta.MatrixToolSearchMapping
import ObservationBoundary.Meta.ToolSearchFragmentCoverage
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_Status
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_PerFamily
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_ListAudit
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_Exactness
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_ResidualBoundary
import ObservationBoundary.Meta.ToolSearchFragmentCoverage_FinalCatalog

-- Symbolic comparator barriers
import ObservationBoundary.Meta.SymbolicComparatorBarrier
import ObservationBoundary.Meta.KBO_Impossible
import ObservationBoundary.Meta.KBO_SubtermCoefficient

-- Strengthened subclasses and pump infrastructure
import ObservationBoundary.Meta.PumpedBarrierClasses
import ObservationBoundary.Meta.StandardPumpLemmas

-- Pump discharge: the growth premises of the direct stack, and the certificate-free
-- natural-matrix barrier
import ObservationBoundary.Meta.BarrierPumpDischarge
import ObservationBoundary.Meta.MatrixBarrierNatural
import ObservationBoundary.Meta.MatrixBarrierNatural_EWZ

-- Second named schema instance
import ObservationBoundary.Meta.TextbookDupInstance

-- Executable boundary tooling
import ObservationBoundary.Meta.BarrierWitness
import ObservationBoundary.Meta.BarrierWitness_Extended
import ObservationBoundary.Meta.BarrierWitness_Budgets
import ObservationBoundary.Meta.SynthesisOracle
import ObservationBoundary.Meta.BarrierClass_Classifier

-- Confession method family (escape side)
import ObservationBoundary.Meta.ConfessionMethod
import ObservationBoundary.Meta.ConfessionMethod_RouteEvidence
import ObservationBoundary.Meta.ConfessionMethod_UsableRules
import ObservationBoundary.Meta.ConfessionMethod_UsableRulesConcrete
import ObservationBoundary.Meta.ConfessionMethod_UniversalUsableRules
import ObservationBoundary.Meta.ConfessionMethod_UsableRulesBridgeAttempt
import ObservationBoundary.Meta.ConfessionMethod_UsableRulesFinalStatus
import ObservationBoundary.Meta.ConfessionMethod_Family
import ObservationBoundary.Meta.TransformedCallClassification
import ObservationBoundary.Meta.ConstructionRouteCatalog
import ObservationBoundary.Meta.ConstructionRouteCatalog_Payload
import ObservationBoundary.Meta.ConstructionRouteCatalog_Certificate
import ObservationBoundary.Meta.ConstructionRouteCatalog_Audit
import ObservationBoundary.Meta.ConstructionRouteCatalog_Exactness
import ObservationBoundary.Meta.ConstructionRouteCatalog_Partition

-- Reusable DP fragment (schema-level rank / SCC descent)
import ObservationBoundary.Meta.DependencyPairs_Fragment

-- Graph / finite-SCC extraction utilities
import ObservationBoundary.Meta.GraphPathExtraction
import ObservationBoundary.Meta.FiniteGraphReachability
import ObservationBoundary.Meta.FiniteGraphSCC

-- Delayed-duplication SCC barrier family (Thm. "alternating-cycle composite-step barrier")
import ObservationBoundary.Meta.MutualDuplication_General
import ObservationBoundary.Meta.MutualDuplication_Schema
import ObservationBoundary.Meta.MutualDuplication_SchemaBarrier
import ObservationBoundary.Meta.MutualDuplication_FiniteSchema
import ObservationBoundary.Meta.MutualDuplication_SchemaProjection
import ObservationBoundary.Meta.MutualDuplication_CycleFlow
import ObservationBoundary.Meta.MutualDuplication_KNode
import ObservationBoundary.Meta.MutualDuplication_KNode_Abstract
import ObservationBoundary.Meta.MutualDuplication_GraphCycle
import ObservationBoundary.Meta.MutualDuplication_Transparent
import ObservationBoundary.Meta.MutualDuplication_RelationalGraph
import ObservationBoundary.Meta.MutualDuplication_CallGraph
import ObservationBoundary.Meta.MutualDuplication_ExtractedCallGraph

-- Multiplicity-preserving synchronized-SCC barrier family (Thm. "preserving-scc")
import ObservationBoundary.Meta.MutualDuplication_PayloadFlow
import ObservationBoundary.Meta.MutualDuplication_Preserving
import ObservationBoundary.Meta.MutualDuplication_Preserving_KNode
import ObservationBoundary.Meta.MutualDuplication_Preserving_Abstract
import ObservationBoundary.Meta.MutualDuplication_Preserving_Transparent
import ObservationBoundary.Meta.MutualDuplication_PacketGraph
import ObservationBoundary.Meta.EscapeTrichotomy_Schema

-- Cross-paper-capable schema interfaces
import ObservationBoundary.Meta.BenchmarkedPrimitiveRecursionFamily
import ObservationBoundary.Meta.OperationalIncompleteness
import ObservationBoundary.Meta.RecordStorageForm
import ObservationBoundary.Meta.ExternalizedTraceStorage
import ObservationBoundary.Meta.ProjectionTransactionDynamics

-- Paper 2 (Failure Floor) schema-level quantitative / structural layer
import ObservationBoundary.Meta.SchemaCanonicalTrace
import ObservationBoundary.Meta.SchemaConfessionDominance
import ObservationBoundary.Meta.SchemaOffsetAndWrapper
import ObservationBoundary.Meta.SchemaNormMismatch
import ObservationBoundary.Meta.SchemaSeedCarrierFactorization
import ObservationBoundary.Meta.SchemaForgettingWitness
import ObservationBoundary.Meta.SchemaOperationalIncompleteness
import ObservationBoundary.Meta.SchemaWitnessOrder

/-!
# Public Schema API: Hybrid Convenience Root

This module is the hybrid convenience root for the step-duplicating
development. It remains available as the broad one-import surface, but it is no
longer the only public entry point.

The other public roots are:

- `ObservationBoundary.PrimitiveSchemaAPI`: conservative primitive/schema-parametric core
- `ObservationBoundary.SchemaExtendedAPI`: broader reusable barrier/tooling/SCC layer

`SchemaAPI` continues to re-export the wider convenience surface for existing
downstream users. Because it still bundles confession-family and cross-paper
packaging, it should not be treated as the strict primitive boundary.

Contents:

Core schema definition:
- `StepDuplicatingSchema`: the four-role schema (base/succ/wrap/recur)
- `StepDuplicatingSystem`: schema + a step relation containing the dup rule
- `GlobalOrients`: the property that a measure globally orients a relation
- free generated schema `freeSchema` and its public uniqueness theorems
- true image shadow `PrimitiveTraceImage` inside `Trace`, together with the
  free-to-KO7 bridge on the primitive fragment

Barrier theorems (schema-level):
- Additive and transparent-compositional impossibility
- Affine / linear constructor-local barrier, together with a canonical affine
  sharpness family showing the generic pump bound is exact
- Restricted quadratic, bounded cross-term quadratic, bounded multilinear, and
  generalized degree-bounded polynomial barriers
- WPO-facing polynomial-branch corollary built on the bounded polynomial barrier
- Max-plus barrier, arctic primary-projection corollary, and tropical
  primary-projection continuation
- Schema-level max-aggregative depth barrier (`MaxDepthMeasure`)
- Fixed-dimension tracked componentwise vector barrier
- Dimension-2 lexicographic pair barrier
- Arbitrary finite tracked-primary lexicographic vector barrier
- Permutation-priority finite tracked-primary lexicographic vector barrier
- Balanced mixed-coordinate dimension-2 barrier
- Weighted scalar-projection componentwise barrier
- Arbitrary finite-dimensional mixed-matrix scalarization barrier under an
  explicit scalar-dominance certificate
- Concrete fixed-row / row-sum scalarization instances for the arbitrary
  mixed-matrix barrier
- Certificate-backed finite-vector arctic and tropical matrix barriers
- Scalar-projection meta-theorem
- Projected-primary dominance meta-theorem subsuming the tracked componentwise
  and tracked-primary lexicographic vector barriers
- Explicit fixed-row and row-sum matrix-projection coverage corollaries
- Symbolic variable-condition barrier (KBO-style) and KBO corollary

SCC-level barrier extensions:
- Delayed-duplication: first-class two-rule mutual schema, first-class
  finite-cycle mutual schema, alternating two-node SCC, abstract one-cycle
  metatheorem, finite cyclic `k+1`-node generalization, raw-graph cycle
  formulations, transparent-compositional and projection corollaries, relation-level,
  call-graph, and array-backed extracted-call-graph construction layers.
- Multiplicity-preserving synchronized SCC: abstract payload-flow metatheorems,
  finite synchronized-packet generalization, packet-transparent and
  projection corollaries, and raw-graph packet formulations.
- Graph-side utilities: path extraction from transitive-closure proofs,
  finite decidable reachability, and finite-SCC search packaging.
- Extracted schema half of the escape-trichotomy development.

Strengthened subclasses and pump infrastructure:
- Pumped subclasses with internalized growth conditions
- Reusable successor-pump and wrap-pump lemmas

Executable boundary tooling:
- Computable barrier-witness extractors (`additive_witness`, etc.)
- Extended witness extractors for quadratic, max-plus, and projected matrix families
- Canonical witness-budget theorems for the current extractor layer
- Synthesis-oracle interface
- Decidable coefficient-table classifier

Named schema instances:
- KO7 instances threaded through the barrier files.
- Textbook duplicating rule `f(x, s(y)) → g(x, f(x, y))` with direct additive,
  transparent-compositional, and affine corollaries and specialized witness
  aliases.

Confession-method family (escape side):
- Dependency pairs + subterm criterion
- Direct counter-projection alias
- Size-change termination (SCT)
- Argument filtering
- Shared `RouteEvidence` adapter layer above the four concrete route records
- KO7-local `ConfessionRouteConvergencePackage` collecting the common
  confession core, the common generic route-evidence object, the common
  forgetting witness, and the four route-local generic adapters
- Usable-rules residual projection/admission interface through
  `UsableRulesConvergenceExtension` and
  `hasUsableRulesConfessionRoute_iff_nonempty_convergence_extension`, without
  claiming an inhabited fifth concrete route
- Conditional usable-rules closeout packaging through the concrete candidate,
  universal wrapper, bridge-attempt obstruction surface, and final-status
  catalog, again without claiming an inhabited fifth concrete route
- Family-level API for rank agreement, certified forgetting, and license tags
- Reusable DP fragment (schema-level rank / SCC-path descent)
- Transformed-call (W2) classification bridge tying the W2 construction-route
  layer to the confession-route convergence package via
  `fullDuplicating_w2_success_projects_confession_route_evidence`

Cross-paper-capable schema interfaces:
- Six-member primitive-recursion family classification over the `RecCore` signature
- `CertifiedForgettingWitness` / `PayloadOperationalIncompleteness` schema
  packaging

Excluded content:

KO7-specific results (kernel definitions, KO7-only ablations, the certified
`SafeStep` / `SafeStepCtx` / `StepCtxFull` certification chain, confluence
and normalizer, ordinal calibration, MPO/polynomial full-step proofs, TTT2
/ CeTA validation, the explicit KO7 escape trichotomy, `EqW_Guard_Barrier`,
`PrecedenceBarrier` — which depends on `merge_cancel`, a KO7-specific
non-duplicating rule — and the `SafeStep`-based complexity bounds) live in
the main `ObservationBoundary` import path. This module is for users who want
the broad convenience surface rather than one of the stricter split roots.

Usage:

```lean
import ObservationBoundary.SchemaAPI

-- Define a schema instance and apply any barrier theorem directly.
```
-/
