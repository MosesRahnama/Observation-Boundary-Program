import ObservationBoundary.Meta.Methods.OrientationClosure.LinearCallComparison

set_option autoImplicit false

namespace ObservationBoundary.Test.LinearCallComparisonReach
open ObservationBoundary.Methods.OrientationClosure.LinearCallComparison
#check @linear
#print axioms linear
#check @linear_root
#print axioms linear_root
#check @linear_plug
#print axioms linear_plug
#check @linear_context
#print axioms linear_context
#check @extracted_call
#print axioms extracted_call
#check @inner_stop_rises
#print axioms inner_stop_rises
#check @marked
#print axioms marked
#check @decoder_strict
#print axioms decoder_strict
#check @marked_weak
#print axioms marked_weak
#check @marked_strict
#print axioms marked_strict
#check @linked_calls
#print axioms linked_calls
#check @orientation_iff_linked
#print axioms orientation_iff_linked
#check @termination_of_marked_rank
#print axioms termination_of_marked_rank
#check @termination_from_orientation
#print axioms termination_from_orientation
#check @termination_from_counter
#print axioms termination_from_counter

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.OrientationBoundaryObject

example (ν : Type) : WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_from_counter ν

example : linear ((.recur (.succ .zero) .zero .zero) : FreeTerm Empty) = 1 := rfl

example (ν : Type) (e : ObservationBoundary.Meta.BoundaryGeneral.DirectMeasureGrammarClosure.MeasureExpr)
    (h : e ∈ orienters ν) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_from_orientation h

end ObservationBoundary.Test.LinearCallComparisonReach
