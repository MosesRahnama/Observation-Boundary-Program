import ObservationBoundary.Meta.Methods.OrientationClosure.SystemTRecursor

/-! # SystemTRecursor reach and axiom check -/

#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.fvar
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.fvar
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.bvar
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.bvar
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.zero
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.zero
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.app
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.app
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.lam
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.lam
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.iter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.iter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.recR
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.recR
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.openAt
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TTerm.openAt
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.beta
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.beta
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itZero
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itZero
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itSucc
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itSucc
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recZero
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recZero
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recSucc
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recSucc
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.appL
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.appL
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.appR
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.appR
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.lam
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.lam
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itB
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itB
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itS
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itS
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itN
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.itN
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recB
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recB
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recS
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recS
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recN
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.TStep.recN
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iteratorSchema
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iteratorSchema
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWith
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWith
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_eq_foldWith
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_eq_foldWith
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.unfoldT
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.unfoldT
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.unfoldT_iterFold
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.unfoldT_iterFold
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_injective
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_injective
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.fvar
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.fvar
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.zero
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.zero
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.app
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.app
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.iter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.IterFree.iter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_iterFold
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_iterFold
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_unfoldT
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_unfoldT
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.mem_range_iterFold_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.mem_range_iterFold_iff
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_plug
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_plug
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_of_rootStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_of_rootStep
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_of_contextStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_of_contextStep
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_step
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_step
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_iterFold_closed
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tStep_iterFold_closed
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.contextStep_iff_tStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.contextStep_iff_tStep
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterEmbedding
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterEmbedding
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterRelIso
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterRelIso
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_acc
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFold_acc
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_acc
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterFree_acc
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImageSchema
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImageSchema
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImageIso
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImageIso
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_orients_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_orients_iff
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_exact_criterion
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_exact_criterion
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_coupling
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_coupling
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_barrier_cell
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_barrier_cell
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.mk
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.mk
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_base
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_base
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_wrap
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_wrap
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_recur
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.map_recur
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWithHom
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWithHom
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWithHom_var
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.foldWithHom_var
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaHom_eq_foldWith
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaHom_eq_foldWith
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.var_irreducible
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.var_irreducible
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.betaAssignment_not_reflecting
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.betaAssignment_not_reflecting
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.mk
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.mk
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedBoundedOrienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedBoundedOrienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedBoundedNonorienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedBoundedNonorienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.unboundedUnboundedOrienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.unboundedUnboundedOrienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.unboundedUnboundedNonorienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.unboundedUnboundedNonorienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedUnboundedOrienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedUnboundedOrienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedUnboundedNonorienter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.boundedUnboundedNonorienter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.wrapBoundedAt_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.wrapBoundedAt_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.gainBoundedAt_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.gainBoundedAt_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.wrapUnboundedAt_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.wrapUnboundedAt_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.gainUnboundedAt_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.gainUnboundedAt_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.orients_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.orients_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.not_orients_pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.SchemaHom.not_orients_pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.pullback
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.NonBarrierCellVerdicts.pullback
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.freeSchema_empty_nonBarrierCellVerdicts
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.freeSchema_empty_nonBarrierCellVerdicts
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.closeVarsHom
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.closeVarsHom
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.closeVarsHom_surjective
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.closeVarsHom_surjective
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.freeSchema_nonBarrierCellVerdicts
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.freeSchema_nonBarrierCellVerdicts
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaIsoSymmHom
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaIsoSymmHom
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_nonbarrier_cells_have_both_verdicts
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_nonbarrier_cells_have_both_verdicts
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_four_cells
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterImage_four_cells
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterator_wrapper_realizes
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.iterator_wrapper_realizes
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tTermSize
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tTermSize
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With_indep_or_size_le
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With_indep_or_size_le
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_context_realizes_recursor
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_context_realizes_recursor
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_context_with_free_variables_realizes_recursor
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_context_with_free_variables_realizes_recursor
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.liftHoles
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.liftHoles
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With_liftHoles
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.fill2With_liftHoles
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_wrapper_realizes_recursor
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_two_hole_wrapper_realizes_recursor
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.mk
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.mk
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.T
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.T
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.base
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.base
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.wrap3
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.wrap3
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.recur
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.CounterWrapSchema.recur
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.recursorSchema
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.recursorSchema
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.recursorSchema_rule
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.recursorSchema_rule
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterBlind
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterBlind
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterBlind_rule
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterBlind_rule
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.wrapperCost3Z
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.wrapperCost3Z
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterGain3Z
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.counterGain3Z
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.orients3_all_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.orients3_all_iff
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.retained_wrapper3_forces_counter_coupled_gain
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.retained_wrapper3_forces_counter_coupled_gain
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_orientation3_of_counter_bounded_gain
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_orientation3_of_counter_bounded_gain
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_orientation3_of_payload_bounded_gain
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.no_orientation3_of_payload_bounded_gain
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_orients_iterator
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_orients_iterator
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_recursor_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_recursor_iff
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.numeral
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.numeral
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_numeral
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_numeral
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_not_orients_recursor
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.schemaWeight_not_orients_recursor
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight_orients_recursor
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight_orients_recursor
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight_retains3_and_gain
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.tWeight_retains3_and_gain
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.fvar
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.fvar
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.bvar
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.bvar
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.zero
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.zero
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.succ
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.app
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.app
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.iter
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.iter
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.recR
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.LamFree.recR
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_step
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_step
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_acc_aux
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_acc_aux
#check @ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_acc
#print axioms ObservationBoundary.Methods.OrientationClosure.SystemTRecursor.lamFree_acc

namespace OrientationClosureSystemTRecursorReach

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.SystemTRecursor

/-! Four-cell theorem on the iterator image at closed terms and at natural-number
variables. -/

example : NonBarrierCellVerdicts (iterImageSchema Empty) :=
  iterImage_nonbarrier_cells_have_both_verdicts Empty

example : NonBarrierCellVerdicts (iterImageSchema Nat) :=
  (iterImage_four_cells Nat).2.2

example : NonBarrierCellVerdicts (freeSchema Bool) :=
  freeSchema_nonBarrierCellVerdicts Bool

/-! General statement at another target type and another type of further variables,
the free-variable form, and the closed two-hole statement as its instance. -/

example : ¬ ∃ W : TTerm (Bool ⊕ Bool), ∀ b s n : TTerm Empty,
    fill2With (fun _ => TTerm.zero) s (.recR b s n) W = .app (.app s n) (.recR b s n) :=
  no_two_hole_context_realizes_recursor _

example : ¬ ∃ W : TTerm (Bool ⊕ String), ∀ b s n : TTerm String,
    fill2With TTerm.fvar s (.recR b s n) W = .app (.app s n) (.recR b s n) :=
  no_two_hole_context_with_free_variables_realizes_recursor

example : ¬ ∃ W : TTerm Bool, ∀ b s n : TTerm Nat,
    fill2 s (.recR b s n) W = .app (.app s n) (.recR b s n) :=
  fun ⟨W, hW⟩ => no_two_hole_context_realizes_recursor (κ := Empty) (ν := Nat) Empty.elim
    ⟨liftHoles W, fun b s n => (fill2With_liftHoles Empty.elim s (.recR b s n) W).trans (hW b s n)⟩

/-! Non-vacuity of the context class: a context with a further variable realizes the iterator
rule, and one that reads the further variable in the counter position matches the recursor rule at
the counter `zero`; only the quantification over every counter fails. -/

example : ∃ W : TTerm (Bool ⊕ Unit), ∀ b s n : TTerm Nat,
    fill2With (fun _ => TTerm.zero) s (.iter b s n) W = .app s (.iter b s n) :=
  ⟨.app (.fvar (.inl false)) (.fvar (.inl true)), fun _ _ _ => rfl⟩

example : fill2With (fun _ : Unit => (TTerm.zero : TTerm Nat)) .zero (.recR .zero .zero .zero)
    (.app (.app (.fvar (.inl false)) (.fvar (.inr ()))) (.fvar (.inl true))) =
      .app (.app .zero .zero) (.recR .zero .zero .zero) :=
  rfl

end OrientationClosureSystemTRecursorReach
