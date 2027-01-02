import ObservationBoundary.Meta.ReverseMath.ConfluenceOrderType

/-! Paired reach and axiom gate for ConfluenceOrderType. -/

set_option autoImplicit false

namespace ObservationBoundary.Test.ConfluenceOrderTypeReach

open ObservationBoundary.ReverseMath

#check @confluence_measure_order_type
#check @confluence_measure_trace_bound
#check @confluence_measure_order_type_lt_epsilon0
#check @confluence_measure_below_epsilon0

#print axioms confluence_measure_order_type
#print axioms confluence_measure_trace_bound
#print axioms confluence_measure_order_type_lt_epsilon0
#print axioms confluence_measure_below_epsilon0

end ObservationBoundary.Test.ConfluenceOrderTypeReach
