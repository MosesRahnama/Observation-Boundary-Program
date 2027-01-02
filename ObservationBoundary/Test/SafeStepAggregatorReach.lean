import ObservationBoundary.Meta.SafeStep
import ObservationBoundary.Meta.Recursor.DPConfessionLicense

namespace SafeStepAggregatorReach

open ObservationBoundary Trace
open ObservationBoundary.Meta.SafeStep.EqWVoidAnomaly
open ObservationBoundary.Meta.SafeStep.GaugeFixingGuard
open ObservationBoundary.Meta.SafeStep.SmugglingUndecidability
open ObservationBoundary.Meta.SafeStep.SyntacticNonDerivability

-- Anchors visible through aggregator
#check @CriticalPairAt
#print axioms CriticalPairAt
#check @local_confluence_fails_at_eqW_void_void
#print axioms local_confluence_fails_at_eqW_void_void

-- Anchors visible through aggregator
#check @SafeStepGuard
#print axioms SafeStepGuard
#check @ExternalGaugeChoice
#print axioms ExternalGaugeChoice
#check @safestep_guard_restores_local_confluence
#print axioms safestep_guard_restores_local_confluence

-- Anchors visible through aggregator
#check @GaugeAnomalyAsSmuggling
#print axioms GaugeAnomalyAsSmuggling
#check @safestep_guard_smuggles_external_observer
#print axioms safestep_guard_smuggles_external_observer

-- Anchors visible through the aggregator
#check @disequality_is_not_substitution_invariant
#print axioms disequality_is_not_substitution_invariant
#check @disequality_not_sigma_expressible
#print axioms disequality_not_sigma_expressible

-- `PartialProgressClaim` is NOT re-exported by `Meta/SafeStep.lean`; it is
-- Declared in its own module and referenced here.
#check @ObservationBoundary.Meta.Recursor.DPConfessionLicense.PartialProgressClaim
#print axioms ObservationBoundary.Meta.Recursor.DPConfessionLicense.PartialProgressClaim

end SafeStepAggregatorReach
