import ObservationBoundary.Meta.SafeStep.GaugeFixingGuard

namespace SafeStepGaugeFixingGuardReach

open ObservationBoundary Trace
open ObservationBoundary.Meta.SafeStep.GaugeFixingGuard

#check @SafeStepGuard
#check @ExternalGaugeChoice
#check @safestep_guard_restores_local_confluence

example : SafeStepGuard void (integrate void) :=
  { disequality := by intro h; cases h }

example : ExternalGaugeChoice void (integrate void) :=
  { decide := Or.inl (by intro h; cases h) }

end SafeStepGaugeFixingGuardReach
