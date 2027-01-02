import ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope

/-! Reach and axiom check for the `
SnellEnvelope
` module. Permanent. -/

#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_isLeast_excessiveMajorant
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_isLeast_excessiveMajorant
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy_value
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy_value
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy_stops_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy_stops_iff

/-! ## Complete public-surface reachability and axiom check -/

#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.IsExcessiveMajorant
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_isExcessiveMajorant
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_le_of_isExcessiveMajorant
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.exists_action_of_value_ne_stop
#check @ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy

#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.IsExcessiveMajorant
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_isExcessiveMajorant
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.value_le_of_isExcessiveMajorant
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.exists_action_of_value_ne_stop
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.SnellEnvelope.envelopePolicy
