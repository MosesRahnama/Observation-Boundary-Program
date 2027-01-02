import ObservationBoundary.Meta.Methods.OrientationClosure.StoppingStepBoundary

set_option autoImplicit false

namespace ObservationBoundary.Test.StoppingStepBoundaryReach

open ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary

#check @stoppingStep_record_eq
#check @stoppingStep_ne
#check @stoppingStep_isMergedPair
#check @stoppingStep_in_boundary
#check @no_record_determined_root_orients
#check @recordImage_rootStep_not_wellFounded
#check @tower_record
#check @tower_step
#check @ranking_ge_tower
#check @no_bounded_side_record_root
#check @counter_add_stopCount_root
#check @no_silent_root_step
#check @counter_add_stopCount_spine
#check @spineStep_orients_sum
#check @recurStep_stop_contextStep
#check @recurStep_stop_tripleRecord_eq
#check @no_tripleRecord_determined_context_orients
#check @wrapLeft_sip_contextStep
#check @wrapLeft_sip_tripleRecord
#check @zeroFiberChain_records_and_coupled

#print axioms stoppingStep_record_eq
#print axioms stoppingStep_ne
#print axioms stoppingStep_isMergedPair
#print axioms stoppingStep_in_boundary
#print axioms no_record_determined_root_orients
#print axioms recordImage_rootStep_not_wellFounded
#print axioms tower_record
#print axioms tower_step
#print axioms ranking_ge_tower
#print axioms no_bounded_side_record_root
#print axioms counter_add_stopCount_root
#print axioms no_silent_root_step
#print axioms counter_add_stopCount_spine
#print axioms spineStep_orients_sum
#print axioms recurStep_stop_contextStep
#print axioms recurStep_stop_tripleRecord_eq
#print axioms no_tripleRecord_determined_context_orients
#print axioms wrapLeft_sip_contextStep
#print axioms wrapLeft_sip_tripleRecord
#print axioms zeroFiberChain_records_and_coupled

end ObservationBoundary.Test.StoppingStepBoundaryReach
