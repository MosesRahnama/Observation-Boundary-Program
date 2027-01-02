import ObservationBoundary.Meta.ConfessionMethod_FutureRouteSchema
import ObservationBoundary.Meta.ConfessionMethod_OptimalityBoundary
import ObservationBoundary.Meta.ConfessionMethod_UsableRulesBridgeAttempt

/-!
# Confession Method Universal API

This module provides a stable import boundary for universal-confession route
identifiers, theorem identifiers, boundary records, admission criteria, and
ledger-derived status counts.
-/

namespace ObservationBoundary.Meta.ConfessionMethodUniversalAPI

open ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger
open ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary
open ObservationBoundary.Meta.ConfessionMethodFutureRouteSchema
open ObservationBoundary.Meta.ConfessionMethodUsableRulesBridgeAttempt

/-- API alias for universal-confession route identifiers. -/
abbrev UniversalRouteId : Type :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalRouteId

/-- API alias for universal-confession route statuses. -/
abbrev UniversalRouteStatus : Type :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalRouteStatus

/-- API alias for universal-confession theorem identifiers. -/
abbrev UniversalTheoremId : Type :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId

/-- API alias for universal-confession theorem statuses. -/
abbrev UniversalTheoremStatus : Type :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremStatus

namespace UniversalTheoremStatus

/-- API alias for an unconditionally theorem-projected entry. -/
abbrev theoremProjected : UniversalTheoremStatus :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremStatus.theoremProjected

/-- API alias for an entry conditional on an optimality payload. -/
abbrev conditionalOnOptimalityPayload : UniversalTheoremStatus :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremStatus.conditionalOnOptimalityPayload

/-- API alias for an entry conditional on an information payload. -/
abbrev conditionalOnInformationPayload : UniversalTheoremStatus :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremStatus.conditionalOnInformationPayload

/-- API alias for an entry conditional on information and cost payloads. -/
abbrev conditionalOnInformationAndCostPayload : UniversalTheoremStatus :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremStatus.conditionalOnInformationAndCostPayload

end UniversalTheoremStatus

/-- API alias for optional supporting-module tags in theorem-boundary entries. -/
abbrev SupportingPhaseModule : Type :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule

/-- API alias for the proof-bearing input vocabulary documented by the theorem ledger. -/
abbrev UniversalBoundaryHypothesis : Type :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.UniversalBoundaryHypothesis

/-- API alias for one theorem-boundary entry. -/
abbrev OptimalityBoundaryEntry : Type :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.OptimalityBoundaryEntry

/-- API alias for the requirements imposed on a future route. -/
abbrev FutureRouteRequirements : Type 1 :=
  ObservationBoundary.Meta.ConfessionMethodFutureRouteSchema.FutureRouteRequirements

/-- API alias for the proposition that a future route satisfies all requirements. -/
abbrev FutureRouteUniversalAdmission
  (R : FutureRouteRequirements) : Prop :=
  ObservationBoundary.Meta.ConfessionMethodFutureRouteSchema.FutureRouteUniversalAdmission R

/-- API re-export of the theorem-boundary lookup. -/
abbrev optimalityBoundary : UniversalTheoremId → OptimalityBoundaryEntry :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.optimalityBoundary

/-- API re-export of the theorem-boundary ledger. -/
abbrev optimalityBoundaryLedger : List OptimalityBoundaryEntry :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.optimalityBoundaryLedger

/-- API re-export of the future-route admission equivalence. -/
abbrev future_route_admits_universal_surface_iff_requirements_met :=
  ObservationBoundary.Meta.ConfessionMethodFutureRouteSchema.future_route_admits_universal_surface_iff_requirements_met

namespace UniversalTheoremId

abbrev universalConfessionCharacterization : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.universalConfessionCharacterization

abbrev confessionCostFloor : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.confessionCostFloor

abbrev confessionConvergenceIffHEquivalent : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.confessionConvergenceIffHEquivalent

abbrev optimalConfessionUniversalProperty : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.optimalConfessionUniversalProperty

abbrev canonicalConfessionMinimizesDiscardedInformation : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.canonicalConfessionMinimizesDiscardedInformation

abbrev gaugeFixingIdentity : UniversalTheoremId :=
  ObservationBoundary.Meta.ConfessionMethodUniversalRouteLedger.UniversalTheoremId.gaugeFixingIdentity

end UniversalTheoremId

namespace SupportingPhaseModule

abbrev L1 : SupportingPhaseModule :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule.L1

abbrev L2 : SupportingPhaseModule :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule.L2

abbrev L3 : SupportingPhaseModule :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule.L3

abbrev L4 : SupportingPhaseModule :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule.L4

abbrev L5 : SupportingPhaseModule :=
  ObservationBoundary.Meta.ConfessionMethodOptimalityBoundary.SupportingPhaseModule.L5

end SupportingPhaseModule

/-- Number of theorem-backed routes in the universal route ledger. -/
def theoremBackedRouteCount : Nat :=
  theoremBackedRoutes.length

/-- Number of non-theorem-backed routes in the legacy conditional bucket. -/
def conditionalRouteCount : Nat :=
  conditionalRoutes.length

/-- Number of blocked routes in the universal route ledger. -/
def blockedRouteCount : Nat :=
  blockedRoutes.length

/-- Number of theorem identifiers in the theorem-projected ledger bucket. -/
def theoremProjectedCount : Nat :=
  theoremProjectedTheorems.length

/-- Number of theorem identifiers in the legacy optimality-payload bucket. -/
def optimalityStatusCount : Nat :=
  conditionalOnOptimalityPayloadTheorems.length

/-- Number of theorem identifiers in the legacy information-payload bucket. -/
def informationStatusCount : Nat :=
  conditionalOnInformationPayloadTheorems.length

/-- Number of theorem identifiers in the legacy information-and-cost bucket. -/
def costStatusCount : Nat :=
  conditionalOnInformationAndCostPayloadTheorems.length

/-- Number of recorded usable-rules bridge-attempt results. -/
noncomputable def bridgeAttemptResultCount : Nat :=
  [usableRulesSoundnessBridgeAttemptResult_artsGiesl,
    usableRulesSoundnessBridgeAttemptResult_lcel].length

/-- Number of theorem identifiers whose ledger status is payload-independent. -/
def unconditionallyTheoremBackedTheoremCount : Nat :=
  unconditionallyTheoremBackedTheorems.length

/-- Number of theorem identifiers outside the theorem-projected bucket. -/
def conditionalTheoremCount : Nat :=
  conditionalTheorems.length

/-- Number of theorem-boundary entries carrying a supporting-module tag. -/
def supportingPhaseModuleTaggedCount : Nat :=
  (optimalityBoundaryLedger.filterMap fun entry =>
    entry.supportingPhaseModule?.map fun _ => entry.theoremId).length

structure UniversalRouteStatusCounts where
  theoremBacked : Nat
  conditional : Nat
  blocked : Nat

structure UniversalCostStatusCounts where
  theoremProjected : Nat
  conditionalOnOptimalityPayload : Nat
  conditionalOnInformationPayload : Nat
  conditionalOnInformationAndCostPayload : Nat

/-- Route-status counts derived from the universal route ledger. -/
def universalRouteStatusCounts : UniversalRouteStatusCounts := {
  theoremBacked := theoremBackedRouteCount
  conditional := conditionalRouteCount
  blocked := blockedRouteCount
}

/-- Theorem-status counts derived from the theorem-boundary ledger. -/
def universalCostStatusCounts : UniversalCostStatusCounts := {
  theoremProjected := theoremProjectedCount
  conditionalOnOptimalityPayload := optimalityStatusCount
  conditionalOnInformationPayload := informationStatusCount
  conditionalOnInformationAndCostPayload := costStatusCount
}

/-- All five canonical routes are theorem-backed. -/
theorem theoremBackedRouteCount_exact : theoremBackedRouteCount = 5 :=
  theoremBackedRoutes_length

/-- The conditional route bucket is empty. -/
theorem conditionalRouteCount_exact : conditionalRouteCount = 0 :=
  conditionalRoutes_length

/-- The blocked route count is zero. -/
theorem blockedRouteCount_exact : blockedRouteCount = 0 :=
  blockedRoutes_length

/-- All six theorem identifiers are theorem-projected. -/
theorem theoremProjectedCount_exact : theoremProjectedCount = 6 :=
  theoremProjectedTheorems_length

/-- The optimality-payload subset of theorem identifiers is empty. -/
theorem optimalityStatusCount_exact : optimalityStatusCount = 0 :=
  rfl

/-- The information-only subset of theorem identifiers is empty. -/
theorem informationStatusCount_exact : informationStatusCount = 0 :=
  rfl

/-- The information-and-cost conditional bucket is empty. -/
theorem costStatusCount_exact : costStatusCount = 0 :=
  rfl

/-- The bridge-attempt result list contains two entries. -/
theorem bridgeAttemptResultCount_exact : bridgeAttemptResultCount = 2 :=
  rfl

/-- All six theorem identifiers have theorem-projected ledger status. -/
theorem unconditionallyTheoremBackedTheoremCount_exact :
    unconditionallyTheoremBackedTheoremCount = 6 :=
  theoremProjectedTheorems_length

/-- No theorem identifier remains outside the theorem-projected bucket. -/
theorem conditionalTheoremCount_exact : conditionalTheoremCount = 0 :=
  conditionalTheorems_length

/-- One theorem-boundary entry carries a supporting-module tag. -/
theorem supportingPhaseModuleTaggedCount_exact : supportingPhaseModuleTaggedCount = 1 :=
  rfl

end ObservationBoundary.Meta.ConfessionMethodUniversalAPI
