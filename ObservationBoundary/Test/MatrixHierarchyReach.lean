/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelExponent
import ObservationBoundary.Meta.MatrixTermination.LevelQuartic
import ObservationBoundary.Meta.MatrixTermination.LevelOneState
import ObservationBoundary.Meta.MatrixTermination.LevelBudgets
import ObservationBoundary.Meta.MatrixTermination.LevelSoundness
import ObservationBoundary.Meta.MatrixTermination.LevelSize
import ObservationBoundary.Meta.MatrixTermination.LevelExactFamilies
import ObservationBoundary.Meta.MatrixTermination.LevelRelations
import ObservationBoundary.Meta.MatrixTermination.LevelExample
import ObservationBoundary.Meta.MatrixTermination.LevelRational

set_option autoImplicit false

#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_map
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_map
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.map
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.map
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.map
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.map
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_subset_iff_of
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_subset_iff_of
#check ObservationBoundary.Meta.MatrixTermination.Levels.algNN
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.algNN
#check ObservationBoundary.Meta.MatrixTermination.Levels.subtype_strictMono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subtype_strictMono
#check ObservationBoundary.Meta.MatrixTermination.Levels.ratAlg
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ratAlg
#check ObservationBoundary.Meta.MatrixTermination.Levels.ratAlg_strictMono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ratAlg_strictMono
#check ObservationBoundary.Meta.MatrixTermination.Levels.alg_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.alg_level
#check ObservationBoundary.Meta.MatrixTermination.Levels.pow_gap
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pow_gap
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_state_two
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_state_two
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_state
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_state
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_state_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_state_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.InhabitedLevel
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.InhabitedLevel
#check ObservationBoundary.Meta.MatrixTermination.Levels.inhabited_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.inhabited_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Holds
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Holds
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE
#check ObservationBoundary.Meta.MatrixTermination.Levels.orE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.orE
#check ObservationBoundary.Meta.MatrixTermination.Levels.anyE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.anyE
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_allE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_allE
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_orE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_orE
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_anyE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_anyE
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red
#check ObservationBoundary.Meta.MatrixTermination.Levels.mulP_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mulP_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.orE_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.orE_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.anyE_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.anyE_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.manyOne
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.manyOne
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.comp
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.comp
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.of_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.of_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.of_decidable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.of_decidable
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.and
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.and
#check ObservationBoundary.Meta.MatrixTermination.Levels.Red.exists_mem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Red.exists_mem
#check ObservationBoundary.Meta.MatrixTermination.Levels.memB
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.memB
#check ObservationBoundary.Meta.MatrixTermination.Levels.memB_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.memB_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.subB
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subB
#check ObservationBoundary.Meta.MatrixTermination.Levels.subB_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subB_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.memB_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.memB_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.subB_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subB_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.bool_pred
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.bool_pred
#check ObservationBoundary.Meta.MatrixTermination.Levels.subs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subs
#check ObservationBoundary.Meta.MatrixTermination.Levels.subs_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subs_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.filter_mem_subs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.filter_mem_subs
#check ObservationBoundary.Meta.MatrixTermination.Levels.ix
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ix
#check ObservationBoundary.Meta.MatrixTermination.Levels.ends
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ends
#check ObservationBoundary.Meta.MatrixTermination.Levels.cells
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cells
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqNil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqNil
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqWord
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqWord
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqLoop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqLoop
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqRule
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqRule
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqStrict
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqStrict
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqns
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqns
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_cells
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_cells
#check ObservationBoundary.Meta.MatrixTermination.Levels.head_mem_ends
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.head_mem_ends
#check ObservationBoundary.Meta.MatrixTermination.Levels.tail_mem_ends
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tail_mem_ends
#check ObservationBoundary.Meta.MatrixTermination.Levels.ne_nil_of_mem_ends
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ne_nil_of_mem_ends
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_range
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_range
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_eqns
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_eqns
#check ObservationBoundary.Meta.MatrixTermination.Levels.StepAt
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StepAt
#check ObservationBoundary.Meta.MatrixTermination.Levels.stepAt_of_holds
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stepAt_of_holds
#check ObservationBoundary.Meta.MatrixTermination.Levels.df
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.df
#check ObservationBoundary.Meta.MatrixTermination.Levels.df_spec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.df_spec
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_of_stepAt
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_of_stepAt
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_eqns
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_eqns
#check ObservationBoundary.Meta.MatrixTermination.Levels.ix_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ix_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.mono_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mono_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.poly_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.poly_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.poly2_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.poly2_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.word_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.word_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.ends_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ends_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqWord_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqWord_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqLoop_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqLoop_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqRule_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqRule_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqStrict_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqStrict_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqns_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqns_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_iff_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_iff_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.same_left
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.same_left
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.same_left
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.same_left
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.single
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.single
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_succ_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_succ_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.sub_red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sub_red
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_red
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_red
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_equiv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_equiv
#check ObservationBoundary.Meta.MatrixTermination.Levels.systems_equiv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.systems_equiv
#check ObservationBoundary.Meta.MatrixTermination.Levels.levels_equiv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.levels_equiv
#check ObservationBoundary.Meta.MatrixTermination.Levels.computable_level_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.computable_level_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExactFamily
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExactFamily
#check ObservationBoundary.Meta.MatrixTermination.Levels.exact_family_of_words
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exact_family_of_words
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_exact_family
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_exact_family
#check ObservationBoundary.Meta.MatrixTermination.Levels.rat_exact_family
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rat_exact_family
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExactFamily.no_decider
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExactFamily.no_decider
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_exact_undecidable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_exact_undecidable
#check ObservationBoundary.Meta.MatrixTermination.Levels.rat_exact_undecidable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rat_exact_undecidable
#check ObservationBoundary.Meta.MatrixTermination.Levels.shortBound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shortBound
#check ObservationBoundary.Meta.MatrixTermination.Levels.shortCommon
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shortCommon
#check ObservationBoundary.Meta.MatrixTermination.Levels.shortSystem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shortSystem
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_mem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_mem
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_lower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_lower
#check ObservationBoundary.Meta.MatrixTermination.Levels.shortMatrix
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shortMatrix
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_witness
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_witness
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_tie
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_tie
#check ObservationBoundary.Meta.MatrixTermination.Levels.example_three
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.example_three
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_replicate_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_replicate_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.dioph_of_rePred
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.dioph_of_rePred
#check ObservationBoundary.Meta.MatrixTermination.Levels.shifted_encoding
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shifted_encoding
#check ObservationBoundary.Meta.MatrixTermination.Levels.natural_family
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.natural_family
#check ObservationBoundary.Meta.MatrixTermination.Levels.IntegersDiophantine
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.IntegersDiophantine
#check ObservationBoundary.Meta.MatrixTermination.Levels.aeval_encoding
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.aeval_encoding
#check ObservationBoundary.Meta.MatrixTermination.Levels.unknown_encoding
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.unknown_encoding
#check ObservationBoundary.Meta.MatrixTermination.Levels.toNNRat_sub_toNNRat_neg
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.toNNRat_sub_toNNRat_neg
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_natCast
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_natCast
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_congr
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_congr
#check ObservationBoundary.Meta.MatrixTermination.Levels.rational_family
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rational_family
#check ObservationBoundary.Meta.MatrixTermination.Levels.enumerable_of_reducible
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.enumerable_of_reducible
#check ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete
#check ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete.of_equiv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete.of_equiv
#check ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete.undecidable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.EnumComplete.undecidable
#check ObservationBoundary.Meta.MatrixTermination.Levels.valL
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.valL
#check ObservationBoundary.Meta.MatrixTermination.Levels.valL_eq
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.valL_eq
#check ObservationBoundary.Meta.MatrixTermination.Levels.valL_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.valL_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_enumerable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_enumerable
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_complete
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nat_complete
#check ObservationBoundary.Meta.MatrixTermination.Levels.homog
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.homog
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_homog
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_homog
#check ObservationBoundary.Meta.MatrixTermination.Levels.homog_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.homog_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.rational_reduces
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rational_reduces
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_rat_complete
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_rat_complete
#check ObservationBoundary.Meta.MatrixTermination.Levels.Level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Level
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_level_complete
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_level_complete
#check ObservationBoundary.Meta.MatrixTermination.Levels.rat_level_complete
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rat_level_complete
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_neighbors
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_neighbors
#check ObservationBoundary.Meta.MatrixTermination.Levels.rat_neighbors
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rat_neighbors
#check ObservationBoundary.Meta.MatrixTermination.Levels.FixedUndecidable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.FixedUndecidable
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_fixed
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_fixed
#check ObservationBoundary.Meta.MatrixTermination.Levels.rat_fixed
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rat_fixed
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.entry_le_rowS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entry_le_rowS
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_le_msum
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_le_msum
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_mul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_mul
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_mul_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_mul_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_add
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_add
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_sum
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_sum
#check ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_add
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_add
#check ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_nsmul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_nsmul
#check ObservationBoundary.Meta.MatrixTermination.Levels.Slow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Slow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Slow.not_exp
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Slow.not_exp
#check ObservationBoundary.Meta.MatrixTermination.Levels.slow_of_double
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.slow_of_double
#check ObservationBoundary.Meta.MatrixTermination.Levels.slow_poly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.slow_poly
#check ObservationBoundary.Meta.MatrixTermination.Levels.Slow.poly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Slow.poly
#check ObservationBoundary.Meta.MatrixTermination.Levels.loop_pow_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loop_pow_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_le_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_le_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.two_of_large
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.two_of_large
#check ObservationBoundary.Meta.MatrixTermination.Levels.loop_exp
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loop_exp
#check ObservationBoundary.Meta.MatrixTermination.Levels.row_slow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.row_slow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Slow.loop_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Slow.loop_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.row_poly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.row_poly
#check ObservationBoundary.Meta.MatrixTermination.Levels.prefix_loops
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.prefix_loops
#check ObservationBoundary.Meta.MatrixTermination.Levels.cornerE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cornerE
#check ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_same
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_same
#check ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_le_left
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_le_left
#check ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_le_right
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cornerE_le_right
#check ObservationBoundary.Meta.MatrixTermination.Levels.double_lower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.double_lower
#check ObservationBoundary.Meta.MatrixTermination.Levels.keep
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.keep
#check ObservationBoundary.Meta.MatrixTermination.Levels.keep_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.keep_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.pow_split_last
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pow_split_last
#check ObservationBoundary.Meta.MatrixTermination.Levels.pow_split_first
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pow_split_first
#check ObservationBoundary.Meta.MatrixTermination.Levels.rowS_col
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rowS_col
#check ObservationBoundary.Meta.MatrixTermination.Levels.poly_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.poly_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.keep_poly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.keep_poly
#check ObservationBoundary.Meta.MatrixTermination.Levels.poly_of_loops
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.poly_of_loops
#check ObservationBoundary.Meta.MatrixTermination.Levels.reach_bound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.reach_bound
#check ObservationBoundary.Meta.MatrixTermination.Levels.large_loop_of_exp
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.large_loop_of_exp
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_large_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_large_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_large_loop_entry
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_large_loop_entry
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.sub
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.sub
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.refl
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.refl
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.refl
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.refl
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.weaken
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.weaken
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_nil_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_nil_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.cast
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.cast
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.terminates
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.terminates
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.first
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.first
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_ne_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_ne_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_of_solvable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_of_solvable
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_universal
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_universal
#check ObservationBoundary.Meta.MatrixTermination.Levels.le_of_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.le_of_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.step_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.step_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_level
#check ObservationBoundary.Meta.MatrixTermination.Levels.uL_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.uL_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.mL_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mL_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.sfx_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sfx_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.cons_front
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cons_front
#check ObservationBoundary.Meta.MatrixTermination.Levels.memW
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.memW
#check ObservationBoundary.Meta.MatrixTermination.Levels.memW_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.memW_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.once_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.once_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.br_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.br_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.wordP_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.wordP_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.shiftR_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shiftR_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairsS_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairsS_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairR_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairR_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.decide_of_promise
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.decide_of_promise
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_reduces_systems
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_reduces_systems
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_reduces
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_reduces
#check ObservationBoundary.Meta.MatrixTermination.Levels.Separates
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Separates
#check ObservationBoundary.Meta.MatrixTermination.Levels.not_decides
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.not_decides
#check ObservationBoundary.Meta.MatrixTermination.Levels.not_computable_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.not_computable_level
#check ObservationBoundary.Meta.MatrixTermination.Levels.not_separable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.not_separable
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_add
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_add
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_perm
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_perm
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_length_eq
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_length_eq
#check ObservationBoundary.Meta.MatrixTermination.Levels.alph
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.alph
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_letters
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_letters
#check ObservationBoundary.Meta.MatrixTermination.Levels.not_separable_fixed
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.not_separable_fixed
#check ObservationBoundary.Meta.MatrixTermination.Levels.add_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.add_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.splitM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.splitM
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_letters
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_letters
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_matrices
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_matrices
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_split_low
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_split_low
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_split_high
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_split_high
#check ObservationBoundary.Meta.MatrixTermination.Levels.join_step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.join_step
#check ObservationBoundary.Meta.MatrixTermination.Levels.union_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.union_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_letter_bound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_letter_bound
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_universal_ne
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_universal_ne
#check ObservationBoundary.Meta.MatrixTermination.Levels.exact_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exact_level
#check ObservationBoundary.Meta.MatrixTermination.Levels.separate_levels
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.separate_levels
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_solvable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_solvable
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_not_solvable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_not_solvable
#check ObservationBoundary.Meta.MatrixTermination.Levels.sqrt_two_algebraic
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sqrt_two_algebraic
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_solvable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_solvable
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_not_solvable
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_not_solvable
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_level_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_level_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.alg_level_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.alg_level_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.rootY
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rootY
#check ObservationBoundary.Meta.MatrixTermination.Levels.rootX
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rootX
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_rule_notMem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_rule_notMem
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.removes
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.removes
#check ObservationBoundary.Meta.MatrixTermination.Levels.rootM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rootM
#check ObservationBoundary.Meta.MatrixTermination.Levels.rootM_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.rootM_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_lt_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_lt_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_step
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_entry
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_entry
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_of_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_of_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_pair_subring
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_pair_subring
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox
#check ObservationBoundary.Meta.MatrixTermination.Levels.coe_map_sub
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.coe_map_sub
#check ObservationBoundary.Meta.MatrixTermination.Levels.coe_map_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.coe_map_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.algApprox_int
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.algApprox_int
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.pos
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.pos
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.nonneg
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.nonneg
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.ne_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.ne_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.extend
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.extend
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.root_near
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.root_near
#check ObservationBoundary.Meta.MatrixTermination.Levels.pseudo_division
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pseudo_division
#check ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.AlgApprox.step
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_algApprox
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_algApprox
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.algebraic
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.algebraic
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.algebraic
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.algebraic
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_real_iff_algebraic
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_real_iff_algebraic
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_real_iff_algebraic
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_real_iff_algebraic
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.rank
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.rank
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set_subset
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set_subset
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set_subset_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.set_subset_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.larger
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.larger
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_two_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_two_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.domain_inclusions
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.domain_inclusions
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_cons
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_cons
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_append
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_append
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_replicate
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_replicate
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_reindex
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_reindex
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_wm_cons
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_wm_cons
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_wm_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_wm_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.row_eq
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.row_eq
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.Falls
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.Falls
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_of_rows
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_of_rows
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.St
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.St
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.fs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.fs
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.qs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.qs
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gs
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_apply
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_apply
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_same
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_same
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_ne
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_ne
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.xM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.xM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.fM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.fM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.nM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.nM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.kM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.kM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_un
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_un
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_unf
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_unf
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.f_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.f_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_s
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_s
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_s
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_s
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_n
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_n
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_n
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_n
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_s
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.n_s
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_n
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.s_n
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_mul_un
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_mul_un
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.un_mul_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.oM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.oM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.aM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.aM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gain
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gain
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.o_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.o_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.v_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.v_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.a_v_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.a_v_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.zM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.zM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_pump
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.wm_pump
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_un
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_un
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_s
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_s
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_n
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mul_n
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_apply_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_apply_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_apply_other
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_apply_other
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_other
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.x_mul_other
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.Inv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.Inv
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sum_ini
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sum_ini
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sum_fin
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sum_fin
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_step
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_pumps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.inv_pumps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_of_x
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_of_x
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_apply
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_apply
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_mul_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_mul_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_pumps_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.k_pumps_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gain_lt
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gain_lt
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.o_k_o_o
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.o_k_o_o
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_stS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_stS
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_o
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_o
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_g
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_g
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_b
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_b
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_e
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_e
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_a
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_a
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_v
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_v
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_m
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_m
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_u
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_u
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.letters_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_smul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_smul
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_un
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_un
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_xM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_xM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_oM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_oM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_gM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_gM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_kM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.vec_kM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gad_oM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.gad_oM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_g
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_g
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.rv_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.bS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.bS
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.eM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.eM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.mS
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uS
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.solM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.solM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_o
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_o
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_g
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_g
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_b
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_b
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_e
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_e
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_m
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_m
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_u
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_u
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_gad_b
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_gad_b
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_gad_m
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_gad_m
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_loop_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_loop_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_loop_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_loop_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl_cons
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.tl_cons
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.br_eq_tl
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.br_eq_tl
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_br
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_br
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_side
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_side
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_o
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_o
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_pairs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_pairs
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_shift
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_shift
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_idem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.falls_idem
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.card_St
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.card_St
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.numbered
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.numbered
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_g
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_g
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_nil
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_nil
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.ru_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_fin
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.single_fin
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.bU
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.bU
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uniM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uniM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_o
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_o
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_g
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_g
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_k
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_k
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_b
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_b
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_eM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_eM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_e
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_e
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_mat_m
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_mat_m
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_mat_u
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_mat_u
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_gad_eM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_gad_eM
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_gad_b
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_gad_b
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_loop_q
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_loop_q
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_loop_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_loop_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uside
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uside
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_br_f
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_br_f
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_br_i
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_br_i
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_tl
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_tl
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_word
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_word
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_pairs
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_pairs
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_shift
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_shift
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_falls
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.uni_falls
#check ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_falls
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Automaton.sol_falls
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_of_solution
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_of_solution
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_universal
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_universal
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_model
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_model
#check ObservationBoundary.Meta.MatrixTermination.Levels.SolvableRat
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.SolvableRat
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_hom
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_hom
#check ObservationBoundary.Meta.MatrixTermination.Levels.coe_value
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.coe_value
#check ObservationBoundary.Meta.MatrixTermination.Levels.substP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.substP
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_substP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_substP
#check ObservationBoundary.Meta.MatrixTermination.Levels.substP_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.substP_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffW
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffW
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffE
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_diffW
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_diffW
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_diffP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_diffP
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_diffE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_diffE
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffW_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffW_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffE_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffE_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_red
#check ObservationBoundary.Meta.MatrixTermination.Levels.sum_four_squares_rat
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sum_four_squares_rat
#check ObservationBoundary.Meta.MatrixTermination.Levels.sqP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sqP
#check ObservationBoundary.Meta.MatrixTermination.Levels.sqE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sqE
#check ObservationBoundary.Meta.MatrixTermination.Levels.value_sqP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.value_sqP
#check ObservationBoundary.Meta.MatrixTermination.Levels.holds_sqE
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.holds_sqE
#check ObservationBoundary.Meta.MatrixTermination.Levels.sqE_primrec
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sqE_primrec
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nonneg_red
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_nonneg_red
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_equiv
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_equiv
#check ObservationBoundary.Meta.MatrixTermination.Levels.systems_equiv_rat
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.systems_equiv_rat
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_equiv_rat
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_equiv_rat
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffPoly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffPoly
#check ObservationBoundary.Meta.MatrixTermination.Levels.aeval_diffPoly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.aeval_diffPoly
#check ObservationBoundary.Meta.MatrixTermination.Levels.diffPoly_surjective
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diffPoly_surjective
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_iff_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_iff_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_polynomials
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvableRat_polynomials
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseStep
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseStep
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.loose
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.loose
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.loose
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.loose
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.restrict
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.restrict
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_empty_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_empty_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseStep.add
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseStep.add
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.pad
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.pad
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_one_state
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_one_state
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_opposite
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_opposite
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.first_drop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.first_drop
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_tower_gap
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_tower_gap
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_guards
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_guards
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_root_of_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_root_of_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.loose
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Proves.loose
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.system
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.system
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.root
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.root
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_single_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_single_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.loose_succ
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.loose_succ
#check ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.extend
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Domain.Loose.extend
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_inclusions
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_inclusions
#check ObservationBoundary.Meta.MatrixTermination.Levels.aS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.aS
#check ObservationBoundary.Meta.MatrixTermination.Levels.vS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.vS
#check ObservationBoundary.Meta.MatrixTermination.Levels.mL
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mL
#check ObservationBoundary.Meta.MatrixTermination.Levels.uL
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.uL
#check ObservationBoundary.Meta.MatrixTermination.Levels.pump
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pump
#check ObservationBoundary.Meta.MatrixTermination.Levels.pumps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pumps
#check ObservationBoundary.Meta.MatrixTermination.Levels.fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.budget
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.budget
#check ObservationBoundary.Meta.MatrixTermination.Levels.gadS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.gadS
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS
#check ObservationBoundary.Meta.MatrixTermination.Levels.sfx
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sfx
#check ObservationBoundary.Meta.MatrixTermination.Levels.once
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.once
#check ObservationBoundary.Meta.MatrixTermination.Levels.words
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words
#check ObservationBoundary.Meta.MatrixTermination.Levels.br
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.br
#check ObservationBoundary.Meta.MatrixTermination.Levels.wordP
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.wordP
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairsS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairsS
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairR
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairR
#check ObservationBoundary.Meta.MatrixTermination.Levels.shiftR
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shiftR
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_stS_gad
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_stS_gad
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_subset
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_subset
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_idem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_idem
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_shift
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_shift
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_sys_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_cases
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_cases
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_first
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_first
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_unit
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_unit
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_side
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_side
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_comm
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_comm
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_word
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_pairs_word
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairs_cases
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairs_cases
#check ObservationBoundary.Meta.MatrixTermination.Levels.pairs_front
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pairs_front
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_once
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_once
#check ObservationBoundary.Meta.MatrixTermination.Levels.once_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.once_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.nil_notMem_sfx
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nil_notMem_sfx
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.nil_mem_words
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nil_mem_words
#check ObservationBoundary.Meta.MatrixTermination.Levels.self_mem_sfx
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.self_mem_sfx
#check ObservationBoundary.Meta.MatrixTermination.Levels.mono_mem_words
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mono_mem_words
#check ObservationBoundary.Meta.MatrixTermination.Levels.sfx_cons
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sfx_cons
#check ObservationBoundary.Meta.MatrixTermination.Levels.cons_mem_words
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cons_mem_words
#check ObservationBoundary.Meta.MatrixTermination.Levels.word_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.word_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.factor_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.factor_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_replicate
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_replicate
#check ObservationBoundary.Meta.MatrixTermination.Levels.flat_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.flat_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.sfx_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sfx_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.words_length_bound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.words_length_bound
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_length_formula
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_length_formula
#check ObservationBoundary.Meta.MatrixTermination.Levels.occurrences
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.occurrences
#check ObservationBoundary.Meta.MatrixTermination.Levels.mulP_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mulP_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.orE_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.orE_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.anyE_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.anyE_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.subs_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.subs_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.eqns_count
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eqns_count
#check ObservationBoundary.Meta.MatrixTermination.Levels.mul_apply_unit_row
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mul_apply_unit_row
#check ObservationBoundary.Meta.MatrixTermination.Levels.mul_apply_two
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mul_apply_two
#check ObservationBoundary.Meta.MatrixTermination.Levels.col_zero_mul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.col_zero_mul
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_weak_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_weak_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.sys_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.sys_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.cancel_pos
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.cancel_pos
#check ObservationBoundary.Meta.MatrixTermination.Levels.stepRow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stepRow
#check ObservationBoundary.Meta.MatrixTermination.Levels.stepRow_mul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stepRow_mul
#check ObservationBoundary.Meta.MatrixTermination.Levels.row_flatMap
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.row_flatMap
#check ObservationBoundary.Meta.MatrixTermination.Levels.br_row
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.br_row
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_row_unit
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_row_unit
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_k_rr
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_k_rr
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_pair_row
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_pair_row
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_m_ri
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_m_ri
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_weak_diag
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_weak_diag
#check ObservationBoundary.Meta.MatrixTermination.Levels.block_p_pos
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.block_p_pos
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_rows
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_rows
#check ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.solvable_of_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.context_gap
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.context_gap
#check ObservationBoundary.Meta.MatrixTermination.Levels.eventually_small
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eventually_small
#check ObservationBoundary.Meta.MatrixTermination.Levels.Follows
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Follows
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.relative
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.relative
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.relative
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.relative
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.terminates
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.terminates
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_le_mul_entries
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_le_mul_entries
#check ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_mul_one_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_mul_one_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_one_le_mul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entryLe_one_le_mul
#check ObservationBoundary.Meta.MatrixTermination.Levels.diag_of_one_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.diag_of_one_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.row_mul_eq
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.row_mul_eq
#check ObservationBoundary.Meta.MatrixTermination.Levels.row_mul_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.row_mul_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.two_le_mul_entry
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.two_le_mul_entry
#check ObservationBoundary.Meta.MatrixTermination.Levels.mul_row_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mul_row_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.mul_row_single
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mul_row_single
#check ObservationBoundary.Meta.MatrixTermination.Levels.pow_rows_pair
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pow_rows_pair
#check ObservationBoundary.Meta.MatrixTermination.Levels.eq_zero_of_mul_le_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.eq_zero_of_mul_le_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_add_cornerE_le
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_add_cornerE_le
#check ObservationBoundary.Meta.MatrixTermination.Levels.slow_sq
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.slow_sq
#check ObservationBoundary.Meta.MatrixTermination.Levels.nsmul_le_pow_entry
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nsmul_le_pow_entry
#check ObservationBoundary.Meta.MatrixTermination.Levels.entry_le_one_of_sandwich
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.entry_le_one_of_sandwich
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_cases
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_cases
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules
#check ObservationBoundary.Meta.MatrixTermination.Levels.stRules_of_weak
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stRules_of_weak
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_pump
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_pump
#check ObservationBoundary.Meta.MatrixTermination.Levels.le_matW_pump
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.le_matW_pump
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_flatMap_sublist
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_flatMap_sublist
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_pump
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_pump
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_flatMap
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_flatMap
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_pumps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.one_le_pumps
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.pump_le_pumps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.pump_le_pumps
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.le_pumps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.le_pumps
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_weak_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_weak_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.le_fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.le_fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.zero_of_fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.zero_of_fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.gadget_state
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.gadget_state
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.sq_le_sandwich
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.sq_le_sandwich
#check ObservationBoundary.Meta.MatrixTermination.Levels.o_rows
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.o_rows
#check ObservationBoundary.Meta.MatrixTermination.Levels.Block
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Block
#check ObservationBoundary.Meta.MatrixTermination.Levels.gadget_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.gadget_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_block
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_block
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_weak_diag
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_weak_diag
#check ObservationBoundary.Meta.MatrixTermination.Levels.edge_or_unit
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.edge_or_unit
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.dnR
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.dnR
#check ObservationBoundary.Meta.MatrixTermination.Levels.upR
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.upR
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower
#check ObservationBoundary.Meta.MatrixTermination.Levels.upR_mem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.upR_mem
#check ObservationBoundary.Meta.MatrixTermination.Levels.dnR_mem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.dnR_mem
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_tower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_tower
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.strict_corner
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.strict_corner
#check ObservationBoundary.Meta.MatrixTermination.Levels.no_large_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.no_large_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.upR_not_strict
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.upR_not_strict
#check ObservationBoundary.Meta.MatrixTermination.Levels.letter_entry
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.letter_entry
#check ObservationBoundary.Meta.MatrixTermination.Levels.dnR_not_strict
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.dnR_not_strict
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.tM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tM
#check ObservationBoundary.Meta.MatrixTermination.Levels.gM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.gM
#check ObservationBoundary.Meta.MatrixTermination.Levels.twM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.twM
#check ObservationBoundary.Meta.MatrixTermination.Levels.joM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.joM
#check ObservationBoundary.Meta.MatrixTermination.Levels.tM_gM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tM_gM
#check ObservationBoundary.Meta.MatrixTermination.Levels.one_le_tM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.one_le_tM
#check ObservationBoundary.Meta.MatrixTermination.Levels.tM_le_gM
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tM_le_gM
#check ObservationBoundary.Meta.MatrixTermination.Levels.twM_loop
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.twM_loop
#check ObservationBoundary.Meta.MatrixTermination.Levels.twM_mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.twM_mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.matW_low
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.matW_low
#check ObservationBoundary.Meta.MatrixTermination.Levels.joM_high
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.joM_high
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_step
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_step
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_chain
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_chain
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_length
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_length
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_length
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_length
#check ObservationBoundary.Meta.MatrixTermination.Levels.tagS
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tagS
#check ObservationBoundary.Meta.MatrixTermination.Levels.tagS_gad
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tagS_gad
#check ObservationBoundary.Meta.MatrixTermination.Levels.gadS_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.gadS_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.tower_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.tower_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.stS_tower_nodup
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stS_tower_nodup
#check ObservationBoundary.Meta.MatrixTermination.Levels.exists_level_steps
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exists_level_steps
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.mono_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.mono_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.of_same
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.of_same
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.mono
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.mono
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.cast
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.cast
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_not_subset
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_not_subset
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_subset_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_subset_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.half_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.half_level
#check ObservationBoundary.Meta.MatrixTermination.Levels.root_level
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.root_level
#check ObservationBoundary.Meta.MatrixTermination.Compatible
#print axioms ObservationBoundary.Meta.MatrixTermination.Compatible
#check ObservationBoundary.Meta.MatrixTermination.UnitFinal
#print axioms ObservationBoundary.Meta.MatrixTermination.UnitFinal
#check ObservationBoundary.Meta.MatrixTermination.exists_gap
#print axioms ObservationBoundary.Meta.MatrixTermination.exists_gap
#check ObservationBoundary.Meta.MatrixTermination.exists_shift
#print axioms ObservationBoundary.Meta.MatrixTermination.exists_shift
#check ObservationBoundary.Meta.MatrixTermination.matW_shift
#print axioms ObservationBoundary.Meta.MatrixTermination.matW_shift
#check ObservationBoundary.Meta.MatrixTermination.exists_interpretation
#print axioms ObservationBoundary.Meta.MatrixTermination.exists_interpretation
#check ObservationBoundary.Meta.MatrixTermination.border
#print axioms ObservationBoundary.Meta.MatrixTermination.border
#check ObservationBoundary.Meta.MatrixTermination.border_ll
#print axioms ObservationBoundary.Meta.MatrixTermination.border_ll
#check ObservationBoundary.Meta.MatrixTermination.border_lc
#print axioms ObservationBoundary.Meta.MatrixTermination.border_lc
#check ObservationBoundary.Meta.MatrixTermination.border_cl
#print axioms ObservationBoundary.Meta.MatrixTermination.border_cl
#check ObservationBoundary.Meta.MatrixTermination.border_cc
#print axioms ObservationBoundary.Meta.MatrixTermination.border_cc
#check ObservationBoundary.Meta.MatrixTermination.border_unitFinal
#print axioms ObservationBoundary.Meta.MatrixTermination.border_unitFinal
#check ObservationBoundary.Meta.MatrixTermination.matW_border
#print axioms ObservationBoundary.Meta.MatrixTermination.matW_border
#check ObservationBoundary.Meta.MatrixTermination.compatible_border
#print axioms ObservationBoundary.Meta.MatrixTermination.compatible_border
#check ObservationBoundary.Meta.MatrixTermination.inner
#print axioms ObservationBoundary.Meta.MatrixTermination.inner
#check ObservationBoundary.Meta.MatrixTermination.matW_inner
#print axioms ObservationBoundary.Meta.MatrixTermination.matW_inner
#check ObservationBoundary.Meta.MatrixTermination.orients_inner
#print axioms ObservationBoundary.Meta.MatrixTermination.orients_inner
#check ObservationBoundary.Meta.MatrixTermination.Compatible.cast
#print axioms ObservationBoundary.Meta.MatrixTermination.Compatible.cast
#check ObservationBoundary.Meta.MatrixTermination.no_algorithm_automata
#print axioms ObservationBoundary.Meta.MatrixTermination.no_algorithm_automata
#check ObservationBoundary.Meta.MatrixTermination.not_computable_automata
#print axioms ObservationBoundary.Meta.MatrixTermination.not_computable_automata

#check ObservationBoundary.Meta.MatrixTermination.Levels.positiveOnList
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.positiveOnList
#check ObservationBoundary.Meta.MatrixTermination.Levels.integralOnList
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.integralOnList
#check ObservationBoundary.Meta.MatrixTermination.Levels.oneStatePowers
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.oneStatePowers
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.natural_one
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.natural_one
#check ObservationBoundary.Meta.MatrixTermination.Levels.oneStateDomains
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.oneStateDomains
#check ObservationBoundary.Meta.MatrixTermination.Levels.looseOneInclusions
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.looseOneInclusions
#check ObservationBoundary.Meta.MatrixTermination.Levels.Step.restrictSource
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Step.restrictSource
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.replaceSource
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.replaceSource
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.short
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.short
#check ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.lastStep
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LooseSteps.lastStep
#check ObservationBoundary.Meta.MatrixTermination.Levels.Steps.withLast
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Steps.withLast
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_last_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_last_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.steps_cap_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.steps_cap_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.loose_cap_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.loose_cap_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.bit_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.bit_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.selected_le_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.selected_le_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.selected_lt_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.selected_lt_iff

#check ObservationBoundary.Meta.MatrixTermination.Levels.double_lower_full
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.double_lower_full
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_budget
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_budget
#check ObservationBoundary.Meta.MatrixTermination.Levels.mem_stSAt_gad
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mem_stSAt_gad
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_weak_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_weak_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.gadget_states_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.gadget_states_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_block
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_block
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_weak_diag
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_weak_diag
#check ObservationBoundary.Meta.MatrixTermination.Levels.edge_or_unit_at
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.edge_or_unit_at
#check ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.stSAt_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.growthCost
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.growthCost
#check ObservationBoundary.Meta.MatrixTermination.Levels.unitCost
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.unitCost
#check ObservationBoundary.Meta.MatrixTermination.Levels.pumpCost
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.pumpCost
#check ObservationBoundary.Meta.MatrixTermination.Levels.endpoints_add
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.endpoints_add
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.product_floor
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.product_floor
#check ObservationBoundary.Meta.MatrixTermination.Levels.Block.power_rows
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Block.power_rows
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.product_ceiling
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.product_ceiling
#check ObservationBoundary.Meta.MatrixTermination.Levels.strict_block
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.strict_block
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.pump_floor
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.pump_floor
#check ObservationBoundary.Meta.MatrixTermination.Levels.exponent_lower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exponent_lower
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_pump_floor
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_pump_floor
#check ObservationBoundary.Meta.MatrixTermination.Levels.StRules.fence_last
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.StRules.fence_last
#check ObservationBoundary.Meta.MatrixTermination.Levels.nat_fence_lower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.nat_fence_lower
#check ObservationBoundary.Meta.MatrixTermination.Levels.weight_lower
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.weight_lower
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.Mat
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.Mat
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.edge
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.edge
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.arm
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.arm
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.gate
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.gate
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.shift
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.shift
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.grow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.grow
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.branch
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.branch
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.left
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.left
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.right
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.right
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.unit_mul
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.unit_mul
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ee
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ee
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.exg
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.exg
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.gxe
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.gxe
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ke
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ke
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ek
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ek
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.kk
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.kk
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ks
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ks
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sk
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sk
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ss
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ss
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.es
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.es
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.se
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.se
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.kn
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.kn
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ns
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ns
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sn
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sn
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sn_zero
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.sn_zero
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.en
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.en
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ne
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.ne
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.nn
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.nn
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.shift_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.shift_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.right_pow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.right_pow
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.pump_product
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.pump_product
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.lettersAt
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.lettersAt
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.read_left
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.read_left
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.read_right
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.read_right
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.letter_loops
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.letter_loops
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word_cons
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word_cons
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.edge_word
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.edge_word
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.arm_word
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.arm_word
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word_product
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.word_product
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.fence_prod
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.fence_prod
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_edge
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_edge
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_more
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_more
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_gadget
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_gadget
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_fence
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.falls_fence
#check ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.orient
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.ExponentModel.orient
#check ObservationBoundary.Meta.MatrixTermination.Levels.weighted_model
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.weighted_model
#check ObservationBoundary.Meta.MatrixTermination.Levels.weight_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.weight_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.exponent_suffices
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exponent_suffices
#check ObservationBoundary.Meta.MatrixTermination.Levels.exponent_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exponent_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.exponent_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.exponent_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.shortSystem_mem
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.shortSystem_mem
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_compatible_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_compatible_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_states
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_states
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_exponent_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_exponent_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.short_weight_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.short_weight_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Equation
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Equation
#check ObservationBoundary.Meta.MatrixTermination.Levels.DegreeAtMost
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.DegreeAtMost
#check ObservationBoundary.Meta.MatrixTermination.Levels.LocalEquation
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.LocalEquation
#check ObservationBoundary.Meta.MatrixTermination.Levels.mul_degree
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.mul_degree
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE_degree
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE_degree
#check ObservationBoundary.Meta.MatrixTermination.Levels.allE_linear
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.allE_linear
#check ObservationBoundary.Meta.MatrixTermination.Levels.quartic_assembly
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.quartic_assembly
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.readsBelow
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.readsBelow
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.eval
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.eval
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.eqn
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.eqn
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.small
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.small
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.holds
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.holds
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.agree
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Gate.agree
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Ordered
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.Ordered
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns_length
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns_length
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns_small
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.eqns_small
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_before
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_before
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_solves
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_solves
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_fixed
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_fixed
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.output
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.output
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.compile
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.compile
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.equivalent
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.equivalent
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_agrees
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.run_agrees
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.extends_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.extends_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.size_bound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.size_bound
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.level_iff
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.level_iff
#check ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.rule_bound
#print axioms ObservationBoundary.Meta.MatrixTermination.Levels.Circuit.rule_bound

open ObservationBoundary.Meta.MatrixTermination
open ObservationBoundary.Meta.MatrixTermination.Levels
open scoped NNReal NNRat

/- The statement checks specify the requested quantifiers and numerical thresholds. -/
section
variable {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R]
variable {d s : ℕ}

example (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ X, X.Nodup ∧ X.length + 5 = 4 * d + 2 * s ∧ Steps ℕ d s X [] ∧
      (∀ e < d, ∀ t, ¬ Steps ℝ≥0 e t X []) ∧ ∀ e t, t < s → ¬ Steps ℝ≥0 e t X [] := by
  obtain ⟨X,hx,hl,hp,h⟩ := exists_level_steps hd hs
  exact ⟨X,hx,hl,hp,h ℝ≥0⟩

example {W W' : Domain} {e t : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y, W.Proves d s X Y → W'.Proves e t X Y) ↔
      d ≤ e ∧ s ≤ t ∧ (W.set ⊆ W'.set ∨ W = .real ∧ W' = .alg) := domain_inclusions hd hs

example (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ManyOneEquiv (Solvable R) (fun p : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s p.1 p.2) := steps_equiv hd hs

example (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ManyOneEquiv SolvableRat (fun p : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps ℚ≥0 d s p.1 p.2) := steps_equiv_rat hd hs

example (hd : 2 ≤ d) (hu : ¬ ComputablePred (Solvable R)) :
    ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ X, True → Step ℕ (d + 1) X [] → (Step R d X [] → true ∈ f X) ∧
        ((∀ t, ¬ Steps R d t X []) → false ∈ f X) :=
  not_separable R hu hd

example {D : ℕ} {p : List (List ℕ) × List (List ℕ)} (hs : 1 ≤ s) :
    Steps R (D+2) s (sys D p) [] ↔ Solvable R p := steps_iff hs

example (k : ℕ) : ((∃ β : R, 2 * β ^ k = 1) → Step R 2 (rootX k) (rootY k)) ∧
    ((¬ ∃ β : R, 2 * β ^ k = 1) → ∀ e t, ¬ Steps R e t (rootX k) (rootY k)) := root_pair k

example (hd : 2 ≤ d) : FixedUndecidable ℕ d := nat_fixed hd
example (hd : 2 ≤ d) (h : IntegersDiophantine) : FixedUndecidable ℚ≥0 d := rat_fixed h hd

example (hd : 2 ≤ d) (hs : 1 ≤ s) (S : ℕ → Prop) (hS : REPred S) :
    ∃ X, ExactFamily ℕ d s S X := nat_exact_family hS hd hs
example (hd : 2 ≤ d) (hs : 1 ≤ s) (S : ℕ → Prop) (hS : REPred S) (hJ : IntegersDiophantine) :
    ∃ X, ExactFamily ℚ≥0 d s S X := rat_exact_family hJ hS hd hs

example (X : List (List ℕ × List ℕ)) : LooseSteps R d s X [] ↔ Steps R d s X [] :=
  loose_empty_iff
example {W W' : Domain} {e t : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y, W.Loose d s X Y → W'.Loose e t X Y) ↔
      d ≤ e ∧ s ≤ t ∧ (W.set ⊆ W'.set ∨ W = .real ∧ W' = .alg) := loose_inclusions hd hs
example (hd : d < 3) : ¬ Steps ℝ≥0 d s (shortSystem 7) [] := example_three.2.2.2 ℝ≥0 d hd s
end

section
variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R]
variable {d s : ℕ} {X Y : List (List ℕ × List ℕ)}
example (h : Steps R d s X Y) (u : ℕ → List ℕ) (r : ℕ → List ℕ × List ℕ)
    (trace : ∀ n, ∃ x y, u n = x ++ ((r n).1 ++ y) ∧ u (n+1) = x ++ ((r n).2 ++ y))
    (hr : ∀ n, r n ∈ X) : ∃ N, ∀ n ≥ N, r n ∈ Y :=
  h.relative (u := u) (r := r) trace ⟨0,fun n _ => hr n⟩
example (h : Steps R d s X []) : StrTerminates X := h.terminates
end

example (D : ℕ) (p : List (List ℕ) × List (List ℕ)) :
    (sys D p).length = 4 * D + 7 * (words p).length + 6 := sys_length_formula D p
example (X : List (List ℕ × List ℕ)) : (subs X).length = 2 ^ X.length := subs_count X

section
variable {X Y : List (List ℕ × List ℕ)} {d s : ℕ} {W W' : Domain}

example (A : ℕ → Matrix (Fin 1) (Fin 1) ℝ≥0) (h : ∀ x, 1 ≤ A x 0 0) (ws : List (List ℕ)) :
    ∃ k : ℕ → ℕ, ∀ u ∈ ws, ∀ v ∈ ws, (matW A u 0 0 < matW A v 0 0 ↔
      matW (fun x => (Matrix.of fun _ _ => 2 ^ k x : Matrix (Fin 1) (Fin 1) ℕ)) u 0 0 <
      matW (fun x => (Matrix.of fun _ _ => 2 ^ k x : Matrix (Fin 1) (Fin 1) ℕ)) v 0 0) :=
  oneStatePowers A h ws
example (hs : 1 ≤ s) : W.Proves 1 s X Y ↔ Step ℕ 1 X Y := oneStateDomains W hs
example {t : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (ht : 1 ≤ t) :
    (∀ U V, W.Loose 1 s U V → W'.Loose d t U V) ↔ s = 1 ∨ 2 ≤ t :=
  looseOneInclusions hs hd ht

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

example (hd : 1 ≤ d) :
    Steps R d s X Y ↔ Steps R d (min s (X.toFinset.card - Y.toFinset.card)) X Y := steps_cap_iff hd
example : LooseSteps R d (s + 1) X Y ↔ ∃ Z, Steps R d s X Z ∧ LooseStep R d Z Y := loose_last_iff
example (hd : 1 ≤ d) :
    LooseSteps R d s X Y ↔ LooseSteps R d (min s (X.toFinset.card + 1)) X Y := loose_cap_iff hd
example {c u v : R} (hc : c * c = c) :
    (∃ z, c * (u + z) = c * v) ↔ (c = 1 → u ≤ v) := selected_le_iff hc
example [Archimedean R] {c u v : R} (hc : c * c = c) :
    (∃ z y t, c * (u + z) = c * v ∧ z * y = c + t) ↔ (c = 1 → u < v) := selected_lt_iff hc
end

section
variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {D N d s : ℕ}

example (h : Steps R d s (stSAt D N) []) : D + 2 ≤ d := exponent_states h
example : Step R (D + 2) (stSAt D N) [] ↔ D * (2^(D+1) - 1) < N := exponent_iff
example {t : ℕ} :
    (∃ (A : ℕ → Matrix (Fin (D+2)) (Fin (D+2)) ℕ) (i f : Fin (D+2)),
      A 0 i f = t ∧ Compatible A i f (stSAt D N)) ↔
    0 < t ∧ (0 < D → 3 ≤ t) ∧
      D * ((2^(D+1) - 1) * t + (D+2 + 2 * (2^(D+1) - 1))) < N * t := weight_iff
example : Step R 3 (shortSystem N) [] ↔ 4 ≤ N := short_exponent_iff
example {t : ℕ} :
    (∃ (A : ℕ → Matrix (Fin 3) (Fin 3) ℕ) (i f : Fin 3),
      A 0 i f = t ∧ Compatible A i f (shortSystem N)) ↔ 3 ≤ t ∧ 3*t+9 < N*t := short_weight_iff
example : ¬ Step ℝ≥0 3 (shortSystem 3) [] := fun h => by
  have := short_exponent_iff.mp h
  omega
example : ∃ (A : ℕ → Matrix (Fin 3) (Fin 3) ℕ) (i f : Fin 3),
    A 0 i f = 10 ∧ Compatible A i f (shortSystem 4) :=
  short_weight_iff.mpr (by decide)

variable {b x y : ℕ} {l : List Circuit.Gate}

example (m : ℕ → R) (es : List Equation) (h : ∀ e ∈ es, LocalEquation e) :
    (Holds m (allE es) ↔ ∀ e ∈ es, Holds m e) ∧
      DegreeAtMost 4 (allE es) ∧ occurrences (allE es) ≤ 9 * es.length :=
  quartic_assembly m h
example (hl : Circuit.Ordered b l) (hx : x < b + l.length) (hy : y < b + l.length) (m : ℕ → R) :
    (∃ n : ℕ → R, (∀ k < b, m k = n k) ∧ Holds n (Circuit.compile b l x y)) ↔
      Circuit.run b l m x = Circuit.run b l m y :=
  Circuit.extends_iff hl hx hy m
example : DegreeAtMost 4 (Circuit.compile b l x y) ∧
    occurrences (Circuit.compile b l x y) ≤ 9 * l.length + 4 := Circuit.size_bound b l x y
example (hl : Circuit.Ordered b l) (hs : 1 ≤ s) :
    Steps R (D+2) s (sys D (Circuit.compile b l x y)) [] ↔
      ∃ m : ℕ → R, Circuit.run b l m x = Circuit.run b l m y :=
  Circuit.level_iff hl hs x y
example : (sys D (Circuit.compile b l x y)).length ≤ 4*D + 504*l.length + 237 :=
  Circuit.rule_bound D b l x y
end
