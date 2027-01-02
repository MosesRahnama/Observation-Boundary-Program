import ObservationBoundary.Meta.SafeStep.EqWVoidAnomaly
import ObservationBoundary.Meta.SafeStep.GaugeFixingGuard
import ObservationBoundary.Meta.SafeStep.SmugglingUndecidability
import ObservationBoundary.Meta.SafeStep.SyntacticNonDerivability
import ObservationBoundary.Meta.SafeStep.DynamicalBoundaryFunctor
import ObservationBoundary.Meta.SafeStep.FaithfulnessNoGo
import ObservationBoundary.Meta.SafeStep.NonlinearityDichotomy

/-!
# SafeStep Worked Gauge-Fixing Example: namespace aggregator

This module re-exports the gauge-fixing modules as a single
`ObservationBoundary.Meta.SafeStep` namespace surface so
downstream callers (paper citations,
CrossPaperAPI) can resolve the entire SafeStep gauge-fixing
chain through one import.

## Citation chain (canonical)

- `PayloadDiscarding` (Axiom 5): the payload-discarding mass premise.
- `EqWVoidAnomaly` (this directory): the object-level critical pair.
- `GaugeFixingGuard`: the meta-level operational structure.
- `SyntacticNonDerivability`: the classification claim in unconditional proven form.
- `SmugglingUndecidability`: the smuggling-undecidability
 link to `PreUndecidabilityFracture`.
- `TypedRefusalCompleteness`: the typed-refusal completeness result.

## Anchors exposed

```
audit_safestep_eqw_void_void_critical_pair_anchor
  -> ObservationBoundary.Meta.SafeStep.EqWVoidAnomaly.local_confluence_fails_at_eqW_void_void

audit_safestep_gauge_guard_restores_local_confluence_anchor
  -> ObservationBoundary.Meta.SafeStep.GaugeFixingGuard.safestep_guard_restores_local_confluence

audit_safestep_is_meta_halt_anchor
  -> ObservationBoundary.Meta.SafeStep.GaugeFixingGuard.safestep_is_meta_halt

audit_safestep_eqw_void_void_is_pre_undecidability_fracture_anchor
  -> ObservationBoundary.Meta.SafeStep.SmugglingUndecidability.eqW_void_void_is_pre_undecidability_fracture

audit_safestep_smuggles_external_observer_anchor
  -> ObservationBoundary.Meta.SafeStep.SmugglingUndecidability.safestep_guard_smuggles_external_observer

audit_safestep_disequality_not_sigma_expressible_anchor
  -> ObservationBoundary.Meta.SafeStep.SyntacticNonDerivability.disequality_not_sigma_expressible
   (status: unconditional; proven via disequality_not_sigma_expressible_unconditional)

audit_safestep_dynamical_boundary_functor_anchor
  -> ObservationBoundary.Meta.SafeStep.DynamicalBoundaryFunctor.eqW_critical_pair_maps_to_distinction_boundary

audit_safestep_dynamical_boundary_nonfaithful_anchor
  -> ObservationBoundary.Meta.SafeStep.DynamicalBoundaryFunctor.distinction_dynamical_functor_not_faithful
```

This namespace re-exports the sibling modules with no
additional declarations. Pure additive aggregator.
-/

namespace ObservationBoundary.Meta.SafeStep
end ObservationBoundary.Meta.SafeStep
