import ObservationBoundary.Meta.TPDB_Export

/-!
Minimal check for the KO7 TPDB exporter.

The file prints the exported full-step TRS and checks the exact-match theorem
on the generated text.
-/

#eval IO.println ObservationBoundary.ko7_full_step_tpdb
#check ObservationBoundary.ko7_full_step_tpdb_matches_artifact_text
#eval IO.println ObservationBoundary.free_recursor_tpdb
#check ObservationBoundary.free_recursor_tpdb_matches_artifact_text

/-! Paired `#check @` and `#print axioms` for every public declaration of
`ObservationBoundary/Meta/TPDB_Export.lean`; the text rendered from the Lean rule objects is checked in
`Test/TPDB_ExportFromRulesReach.lean`. -/

#check @ObservationBoundary.TpdbTerm
#print axioms ObservationBoundary.TpdbTerm
#check @ObservationBoundary.TpdbTerm.var
#print axioms ObservationBoundary.TpdbTerm.var
#check @ObservationBoundary.TpdbTerm.app
#print axioms ObservationBoundary.TpdbTerm.app
#check @ObservationBoundary.TpdbRule
#print axioms ObservationBoundary.TpdbRule
#check @ObservationBoundary.TpdbRule.mk
#print axioms ObservationBoundary.TpdbRule.mk
#check @ObservationBoundary.TpdbRule.lhs
#print axioms ObservationBoundary.TpdbRule.lhs
#check @ObservationBoundary.TpdbRule.rhs
#print axioms ObservationBoundary.TpdbRule.rhs
#check @ObservationBoundary.TpdbTerm.render
#print axioms ObservationBoundary.TpdbTerm.render
#check @ObservationBoundary.TpdbTerm.renderTail
#print axioms ObservationBoundary.TpdbTerm.renderTail
#check @ObservationBoundary.TpdbRule.render
#print axioms ObservationBoundary.TpdbRule.render
#check @ObservationBoundary.renderRuleBlock
#print axioms ObservationBoundary.renderRuleBlock
#check @ObservationBoundary.tx
#print axioms ObservationBoundary.tx
#check @ObservationBoundary.ty
#print axioms ObservationBoundary.ty
#check @ObservationBoundary.tz
#print axioms ObservationBoundary.tz
#check @ObservationBoundary.tvoid
#print axioms ObservationBoundary.tvoid
#check @ObservationBoundary.tdelta
#print axioms ObservationBoundary.tdelta
#check @ObservationBoundary.tintegrate
#print axioms ObservationBoundary.tintegrate
#check @ObservationBoundary.tmerge
#print axioms ObservationBoundary.tmerge
#check @ObservationBoundary.tapp
#print axioms ObservationBoundary.tapp
#check @ObservationBoundary.trecD
#print axioms ObservationBoundary.trecD
#check @ObservationBoundary.teqW
#print axioms ObservationBoundary.teqW
#check @ObservationBoundary.ko7FullStepTpdbRules
#print axioms ObservationBoundary.ko7FullStepTpdbRules
#check @ObservationBoundary.ko7_full_step_tpdb
#print axioms ObservationBoundary.ko7_full_step_tpdb
#check @ObservationBoundary.ko7_full_step_tpdb_embedded_reference
#print axioms ObservationBoundary.ko7_full_step_tpdb_embedded_reference
#check @ObservationBoundary.ko7_full_step_tpdb_artifact_text
#print axioms ObservationBoundary.ko7_full_step_tpdb_artifact_text
#check @ObservationBoundary.ko7_full_step_tpdb_matches_embedded_reference
#print axioms ObservationBoundary.ko7_full_step_tpdb_matches_embedded_reference
#check @ObservationBoundary.ko7_full_step_tpdb_matches_artifact_text
#print axioms ObservationBoundary.ko7_full_step_tpdb_matches_artifact_text
#check @ObservationBoundary.ko7_full_step_tpdb_rule_count
#print axioms ObservationBoundary.ko7_full_step_tpdb_rule_count
#check @ObservationBoundary.tb
#print axioms ObservationBoundary.tb
#check @ObservationBoundary.ts
#print axioms ObservationBoundary.ts
#check @ObservationBoundary.tn
#print axioms ObservationBoundary.tn
#check @ObservationBoundary.tzero
#print axioms ObservationBoundary.tzero
#check @ObservationBoundary.tsucc
#print axioms ObservationBoundary.tsucc
#check @ObservationBoundary.twrap
#print axioms ObservationBoundary.twrap
#check @ObservationBoundary.trecur
#print axioms ObservationBoundary.trecur
#check @ObservationBoundary.freeRecursorTpdbRules
#print axioms ObservationBoundary.freeRecursorTpdbRules
#check @ObservationBoundary.free_recursor_tpdb
#print axioms ObservationBoundary.free_recursor_tpdb
#check @ObservationBoundary.free_recursor_tpdb_embedded_reference
#print axioms ObservationBoundary.free_recursor_tpdb_embedded_reference
#check @ObservationBoundary.free_recursor_tpdb_artifact_text
#print axioms ObservationBoundary.free_recursor_tpdb_artifact_text
#check @ObservationBoundary.free_recursor_tpdb_matches_embedded_reference
#print axioms ObservationBoundary.free_recursor_tpdb_matches_embedded_reference
#check @ObservationBoundary.free_recursor_tpdb_matches_artifact_text
#print axioms ObservationBoundary.free_recursor_tpdb_matches_artifact_text
#check @ObservationBoundary.free_recursor_tpdb_rule_count
#print axioms ObservationBoundary.free_recursor_tpdb_rule_count
