import ObservationBoundary.Meta.Methods.OrientationClosure.AttainedPairs

/-!
# AttainedPairs reach and axiom check

Paired declaration reach and axiom checks for `AttainedPairs.lean`, with
non-vacuity controls at a carrier other than `Empty`.
-/

set_option autoImplicit false

#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterTerm
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadTerm
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix_counterTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix_counterTerm
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation_payloadTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation_payloadTerm
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation_payloadTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation_payloadTerm
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profileMeasure
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profileMeasure
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_profile
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_profile
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.closedEmbed_injective
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.closedEmbed_injective
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix_closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.succPrefix_closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation_closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counterObservation_closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation_closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.payloadObservation_closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profileMeasure_closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profileMeasure_closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.rootStep_closedEmbed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.rootStep_closedEmbed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.every_successor_profile_attained
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.every_successor_profile_attained
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_orientation_restricts_to_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_orientation_restricts_to_closed
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profile_orients_successors_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.profile_orients_successors_iff
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_orientation_carrier_independent
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.successor_orientation_carrier_independent
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counter_profile_orients_successors
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.counter_profile_orients_successors
#check @ObservationBoundary.Methods.OrientationClosure.AttainedPairs.free_successor_orientation_implies_payloadBlind
#print axioms ObservationBoundary.Methods.OrientationClosure.AttainedPairs.free_successor_orientation_implies_payloadBlind

/-! ## Non-vacuity controls at the carrier `Bool` -/

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs

/-- The attainment theorem at the carrier `Bool` for the profile `(c, p, L) = (2, 3, 4)`. -/
example : ∃ a b : FreeTerm Bool, RootStep a b ∧ counterObservation a = 3 ∧
    payloadObservation a = 3 ∧ counterObservation b = 2 ∧ payloadObservation b = 7 :=
  every_successor_profile_attained (ν := Bool) 2 3 4 (by decide)

/-- The orientation equivalence at the carrier `Bool`, applied to the counter projection. -/
example : ∀ b s n : FreeTerm Bool,
    profileMeasure (fun c _ => c) (.wrap s (.recur b s n)) <
      profileMeasure (fun c _ => c) (.recur b s (.succ n)) :=
  (profile_orients_successors_iff (ν := Bool) (fun c _ => c)).2
    (fun c _ _ _ => Nat.lt_succ_self c)

/-- The inclusion keeps the observations of a term carrying a variable-free payload. -/
example : counterObservation (closedEmbed (ν := Bool) (.recur (counterTerm 1) (payloadTerm 2)
    (.succ (counterTerm 3)))) = 4 :=
  (counterObservation_closedEmbed _).trans rfl
