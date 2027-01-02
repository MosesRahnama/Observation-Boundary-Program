import ObservationBoundary.Meta.Methods.OrientationClosure.SchemaCore

/-!
# SchemaCore reach and axiom check

Paired declaration reach and axiom checks for `SchemaCore.lean`.
-/

#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_var
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_var
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_zero
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_zero
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_succ
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_wrap
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_wrap
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_recur
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_recur
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_id
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_id
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_comp
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.subst_comp
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.subst
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.subst
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.comp
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.comp
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug_hole
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug_hole
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug_comp
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.plug_comp
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.subst_plug
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.subst_plug
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.subst
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.subst
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.rootStep_contextStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.rootStep_contextStep
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeSchema
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeSchema
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeRootSystem
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeRootSystem
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeRootSystem_dup
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.freeRootSystem_dup
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.var
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.var
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.zero
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.zero
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.succ
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.wrap
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.wrap
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.recur
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeTerm.recur
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.hole
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.hole
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.succ
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.succ
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.wrapLeft
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.wrapLeft
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.wrapRight
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.wrapRight
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurBase
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurBase
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurStep
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurStep
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurCounter
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.FreeContext.recurCounter
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.recurZero
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.recurZero
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.recurSucc
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.RootStep.recurSucc
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.lift
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.lift
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.outer
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.outer
#check @ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.subst
#print axioms ObservationBoundary.Methods.OrientationClosure.SchemaCore.ContextStep.subst
