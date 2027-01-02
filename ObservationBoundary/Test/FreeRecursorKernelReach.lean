import ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel

/-! Declaration, axiom, and concrete execution checks for the free recursor. -/

set_option autoImplicit false

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorDPPair
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorDPPair

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootNext
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootNext

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpNext
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpNext

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootNext_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootNext_iff

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpNext_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpNext_iff

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.extractCall
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.extractCall

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.extractCall_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.extractCall_iff

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_extraction_sound
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_extraction_sound

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_extraction_complete
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_extraction_complete

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.deltaPrefix
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.deltaPrefix

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.stripDelta
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.stripDelta

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpRank
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpRank

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rank_exact
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rank_exact

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rank_decreases
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rank_decreases

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpMachine
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpMachine

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpMachine_step_eq
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.dpMachine_step_eq

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rev_wellFounded
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_rev_wellFounded

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_deterministic
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_deterministic

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_confluent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_confluent

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_length
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_length

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_normalize
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_normalize

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootWeight
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootWeight

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootWeight_decreases
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootWeight_decreases

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootMachine
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootMachine

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootMachine_step_eq
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootMachine_step_eq

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_step_rev_wellFounded
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_step_rev_wellFounded

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_root_confluent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_root_confluent

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_normalization_certificate
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_normalization_certificate

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.ExtendedStep
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.ExtendedStep

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.ExtractionComplete
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.ExtractionComplete

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.PairFree
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.PairFree

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.CompatibleExtra
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.CompatibleExtra

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_compatible
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_compatible

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_added_rules_pair_free
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_added_rules_pair_free

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.pair_free_extension_extraction_complete
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.pair_free_extension_extraction_complete

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.repeated_root_rules_preserve_extraction
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.repeated_root_rules_preserve_extraction

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spuriousEdge
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spuriousEdge

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_not_step
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_not_step

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_not_dp
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_not_dp

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_extension_pair_free
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.spurious_extension_pair_free

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_step_nonvacuous
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_step_nonvacuous

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_nonvacuous
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_dp_nonvacuous

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_pair_free_criterion_needs_disjointness
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_pair_free_criterion_needs_disjointness

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep.zero
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep.zero

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep.succ
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorStep.succ

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorDPPair.succ
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.FreeRecursorDPPair.succ

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_root_deterministic
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_root_deterministic

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_successor_root_cost
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.freeRecursor_successor_root_cost

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.newEdges
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.newEdges

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_new_edges_pair_free
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.rootExtension_extraction_complete_iff_new_edges_pair_free

#check @ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.wrong_rhs_extension_not_complete
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel.wrong_rhs_extension_not_complete

namespace ObservationBoundary.Test.FreeRecursorKernelReach

open ObservationBoundary.Meta.Recursor.DPConfessionLicense
open ObservationBoundary.Meta.OperationalInexpressibility.FreeRecursorKernel

example : FreeRecursorStep
    (.recR .void .void (.delta .void))
    (.app .void (.recR .void .void .void)) :=
  freeRecursor_step_nonvacuous

example : extractCall
    (.recR .void .void (.delta .void))
    (.app .void (.recR .void .void .void)) =
      some (.recR .void .void .void) := by
  decide

example : extractCall
    (.recR .void .void (.delta .void)) .void = none := by
  decide

example : ¬ FreeRecursorDPPair
    (.recR .void .void (.delta .void))
    (.app .void (.recR .void .void .void)) := by
  intro h
  cases h

example : dpMachine.cost
    (.recR .void .void (.delta (.delta (.delta .void)))) = 3 := by
  rw [freeRecursor_dp_length]
  rfl

example : dpMachine.normalize
    (.recR .void .void (.delta (.delta (.delta .void)))) =
      .recR .void .void .void := by
  rw [freeRecursor_dp_normalize]
  rfl

example : rootMachine.normalize
    (.recR (.recR .void .void .void) .void .void) = .void := by
  rw [rootMachine.normalize_step (show rootMachine.Step
    (.recR (.recR .void .void .void) .void .void)
    (.recR .void .void .void) from rfl)]
  rw [rootMachine.normalize_step (show rootMachine.Step
    (.recR .void .void .void) .void from rfl)]
  exact rootMachine.normalize_terminal rfl

example : ExtractionComplete (ExtendedStep spuriousEdge) :=
  pair_free_extension_extraction_complete spurious_extension_pair_free

example : ExtractionComplete (ExtendedStep FreeRecursorStep) ∧
    ¬ PairFree FreeRecursorStep :=
  repeated_root_rules_preserve_extraction

example : rootMachine.cost (.recR .void .void (.delta (.delta (.delta .void)))) = 1 :=
  freeRecursor_successor_root_cost _ _ _

example (extra : RecursorTerm → RecursorTerm → Prop) :
    ExtractionComplete (ExtendedStep extra) ↔ PairFree (newEdges extra) :=
  rootExtension_extraction_complete_iff_new_edges_pair_free extra

end ObservationBoundary.Test.FreeRecursorKernelReach
