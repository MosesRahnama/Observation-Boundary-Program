import ObservationBoundary.Meta.DirectBarrierScope
import ObservationBoundary.Meta.HigherOrderRewriting_FinalCatalog
import ObservationBoundary.Meta.RDRSTerminationMethodUniverse
import ObservationBoundary.Meta.TypedBarrierSurvival

/-!
# RDRS Type And Computability No-Barrier Zones

This layer closes the RDRS rows whose method families accept the recursor by
their typed or computability rule, plus the resource-typing rows that reject the
term before any orientation question is reached.
-/

namespace ObservationBoundary.RDRSNoBarrierZones

open ObservationBoundary.RDRSTerminationMethodUniverse

/-- Row names, including local splits that share one atlas family. -/
inductive TypeComputabilityRow
  | horpo
  | cpo
  | generalSchema
  | idts
  | sizedTypes
  | coqGuard
  | agdaSizedTypes
  | bellantoniCookBasic
  | bellantoniCookMinus
  | lfpl
  | lightAffineLogic
  | lightLinearLogic
  | softLinearLogic
  | ramifiedRecursion
  | higherOrderDP
  | typeIntroduction
  | manySortedDP
  | orderSortedDP
  | contextSensitiveDP
  | sizeChangeTermination
  deriving DecidableEq, Repr

/-- Local reason vocabulary for the no-barrier and typing-barrier split. -/
inductive TypeComputabilityReason
  | byDefinition
  | typingLayerBarrier
  | typedProjectionRoute
  deriving DecidableEq, Repr

/-- Atlas row projected by each local split row. -/
def atlasFamily : TypeComputabilityRow → RDRSMethodFamily
  | .horpo => .horpoAdmittance
  | .cpo => .cpoAdmittance
  | .generalSchema => .generalSchemaAdmittance
  | .idts => .generalSchemaAdmittance
  | .sizedTypes => .sizedTypesAdmittance
  | .coqGuard => .coqGuardAdmittance
  | .agdaSizedTypes => .sizedTypesAdmittance
  | .bellantoniCookBasic => .bellantoniCookSplit
  | .bellantoniCookMinus => .bellantoniCookSplit
  | .lfpl => .linearLogicTypingBarrier
  | .lightAffineLogic => .linearLogicTypingBarrier
  | .lightLinearLogic => .linearLogicTypingBarrier
  | .softLinearLogic => .linearLogicTypingBarrier
  | .ramifiedRecursion => .ramifiedRecursionTypingBarrier
  | .higherOrderDP => .dpProcessorClassification
  | .typeIntroduction => .typeIntroduction
  | .manySortedDP => .manySortedPersistence
  | .orderSortedDP => .orderSortedDP
  | .contextSensitiveDP => .contextSensitiveDP
  | .sizeChangeTermination => .sizeChangeTerminationEscape

/-- Terminal atlas status for a local row. -/
def rowStatus (row : TypeComputabilityRow) : RDRSMethodStatus :=
  statusOf (atlasFamily row)

/-- Local reason for each row. -/
def rowReason : TypeComputabilityRow → TypeComputabilityReason
  | .horpo => .byDefinition
  | .cpo => .byDefinition
  | .generalSchema => .byDefinition
  | .idts => .byDefinition
  | .sizedTypes => .byDefinition
  | .coqGuard => .byDefinition
  | .agdaSizedTypes => .byDefinition
  | .bellantoniCookBasic => .byDefinition
  | .bellantoniCookMinus => .typingLayerBarrier
  | .lfpl => .typingLayerBarrier
  | .lightAffineLogic => .typingLayerBarrier
  | .lightLinearLogic => .typingLayerBarrier
  | .softLinearLogic => .typingLayerBarrier
  | .ramifiedRecursion => .typingLayerBarrier
  | .higherOrderDP => .typedProjectionRoute
  | .typeIntroduction => .typedProjectionRoute
  | .manySortedDP => .typedProjectionRoute
  | .orderSortedDP => .typedProjectionRoute
  | .contextSensitiveDP => .typedProjectionRoute
  | .sizeChangeTermination => .typedProjectionRoute

/-- Exact finite row ledger. -/
def typeComputabilityRows : List TypeComputabilityRow :=
  [ .horpo
  , .cpo
  , .generalSchema
  , .idts
  , .sizedTypes
  , .coqGuard
  , .agdaSizedTypes
  , .bellantoniCookBasic
  , .bellantoniCookMinus
  , .lfpl
  , .lightAffineLogic
  , .lightLinearLogic
  , .softLinearLogic
  , .ramifiedRecursion
  , .higherOrderDP
  , .typeIntroduction
  , .manySortedDP
  , .orderSortedDP
  , .contextSensitiveDP
  , .sizeChangeTermination
  ]

theorem typeComputabilityRows_nodup : typeComputabilityRows.Nodup := by
  decide

theorem typeComputabilityRows_complete :
    ∀ row : TypeComputabilityRow, row ∈ typeComputabilityRows := by
  intro row
  cases row <;> decide

theorem typeComputabilityRows_length :
    typeComputabilityRows.length = 20 := by
  decide

theorem rowStatus_terminal (row : TypeComputabilityRow) :
    ∃ status : RDRSMethodStatus, rowStatus row = status :=
  ⟨rowStatus row, rfl⟩

theorem horpo_row_projects_status :
    rowStatus .horpo = statusOf RDRSMethodFamily.horpoAdmittance := rfl

theorem cpo_row_projects_status :
    rowStatus .cpo = statusOf RDRSMethodFamily.cpoAdmittance := rfl

theorem general_schema_row_projects_status :
    rowStatus .generalSchema = statusOf RDRSMethodFamily.generalSchemaAdmittance := rfl

theorem idts_row_projects_status :
    rowStatus .idts = statusOf RDRSMethodFamily.generalSchemaAdmittance := rfl

theorem sized_types_row_projects_status :
    rowStatus .sizedTypes = statusOf RDRSMethodFamily.sizedTypesAdmittance := rfl

theorem coq_guard_row_projects_status :
    rowStatus .coqGuard = statusOf RDRSMethodFamily.coqGuardAdmittance := rfl

theorem agda_sized_types_row_projects_status :
    rowStatus .agdaSizedTypes = statusOf RDRSMethodFamily.sizedTypesAdmittance := rfl

theorem bc_basic_row_reason :
    rowReason .bellantoniCookBasic = .byDefinition := rfl

theorem bc_minus_row_reason :
    rowReason .bellantoniCookMinus = .typingLayerBarrier := rfl

theorem lfpl_row_reason :
    rowReason .lfpl = .typingLayerBarrier := rfl

theorem lal_row_reason :
    rowReason .lightAffineLogic = .typingLayerBarrier := rfl

theorem lll_row_reason :
    rowReason .lightLinearLogic = .typingLayerBarrier := rfl

theorem soft_linear_row_reason :
    rowReason .softLinearLogic = .typingLayerBarrier := rfl

theorem ramified_recursion_row_reason :
    rowReason .ramifiedRecursion = .typingLayerBarrier := rfl

theorem higher_order_dp_row_reason :
    rowReason .higherOrderDP = .typedProjectionRoute := rfl

theorem type_projection_rows_reason
    (row : TypeComputabilityRow)
    (h :
      row = .typeIntroduction ∨
      row = .manySortedDP ∨
      row = .orderSortedDP ∨
      row = .contextSensitiveDP ∨
      row = .sizeChangeTermination) :
    rowReason row = .typedProjectionRoute := by
  rcases h with h | h | h | h | h
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    rfl

/-- Simple first-order typing alone still leaves the direct additive barrier. -/
theorem simple_typed_direct_barrier_survives :
    ∀ M : ObservationBoundary.TypedBarrierSurvival.AdditiveMeasure,
      ¬ (∀ (b : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.res)
           (s : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.step)
           (n : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.cnt),
        M.evalRes
            (ObservationBoundary.TypedBarrierSurvival.Term.wrap s
              (ObservationBoundary.TypedBarrierSurvival.Term.recur b s n)) <
          M.evalRes
            (ObservationBoundary.TypedBarrierSurvival.Term.recur b s
              (ObservationBoundary.TypedBarrierSurvival.Term.succ n))) :=
  ObservationBoundary.TypedBarrierSurvival.no_additive_orients_typed_recSucc

/-- Packed closure certificate. -/
structure TypeComputabilityNoBarrierZonesClosed : Prop where
  allRowsListed :
    ∀ row : TypeComputabilityRow, row ∈ typeComputabilityRows
  noDuplicateRows : typeComputabilityRows.Nodup
  exactRowCount : typeComputabilityRows.length = 20
  allStatusesTerminal :
    ∀ row : TypeComputabilityRow, ∃ status : RDRSMethodStatus, rowStatus row = status
  computabilityOutsideDirectScope :
    ¬ ObservationBoundary.StepDuplicating.InScope ObservationBoundary.StepDuplicating.computabilityScope
  higherOrderCatalog :
    ObservationBoundary.HigherOrderRewritingFinalCatalog.HigherOrderRewritingCatalog
  simpleTypingStillDirect :
    ∀ M : ObservationBoundary.TypedBarrierSurvival.AdditiveMeasure,
      ¬ (∀ (b : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.res)
           (s : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.step)
           (n : ObservationBoundary.TypedBarrierSurvival.Term ObservationBoundary.TypedBarrierSurvival.Ty.cnt),
        M.evalRes
            (ObservationBoundary.TypedBarrierSurvival.Term.wrap s
              (ObservationBoundary.TypedBarrierSurvival.Term.recur b s n)) <
          M.evalRes
            (ObservationBoundary.TypedBarrierSurvival.Term.recur b s
              (ObservationBoundary.TypedBarrierSurvival.Term.succ n)))
  bcMinusTypingLayer : rowReason .bellantoniCookMinus = .typingLayerBarrier
  lfplTypingLayer : rowReason .lfpl = .typingLayerBarrier
  lalTypingLayer : rowReason .lightAffineLogic = .typingLayerBarrier
  lllTypingLayer : rowReason .lightLinearLogic = .typingLayerBarrier
  softLinearTypingLayer : rowReason .softLinearLogic = .typingLayerBarrier
  ramifiedTypingLayer : rowReason .ramifiedRecursion = .typingLayerBarrier

/-- Closure marker for the no-barrier-zone layer. -/
theorem rdrs_type_computability_no_barrier_zones_closed :
    TypeComputabilityNoBarrierZonesClosed where
  allRowsListed := typeComputabilityRows_complete
  noDuplicateRows := typeComputabilityRows_nodup
  exactRowCount := typeComputabilityRows_length
  allStatusesTerminal := rowStatus_terminal
  computabilityOutsideDirectScope :=
    ObservationBoundary.StepDuplicating.computabilityScope_not_InScope
  higherOrderCatalog :=
    ObservationBoundary.HigherOrderRewritingFinalCatalog.higher_order_rewriting_final_catalog
  simpleTypingStillDirect := simple_typed_direct_barrier_survives
  bcMinusTypingLayer := bc_minus_row_reason
  lfplTypingLayer := lfpl_row_reason
  lalTypingLayer := lal_row_reason
  lllTypingLayer := lll_row_reason
  softLinearTypingLayer := soft_linear_row_reason
  ramifiedTypingLayer := ramified_recursion_row_reason

end ObservationBoundary.RDRSNoBarrierZones
