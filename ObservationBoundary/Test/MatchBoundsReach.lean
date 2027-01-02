/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.TileSystems
import ObservationBoundary.Meta.MatchBounds.LetterLevels
import ObservationBoundary.Meta.MatchBounds.SplitRules
import ObservationBoundary.Meta.MatchBounds.WordSteps
import ObservationBoundary.Meta.MatchBounds.InverseSystems
import ObservationBoundary.Meta.MatchBounds.Lengths
import ObservationBoundary.Meta.MatchBounds.ExactHeights
import ObservationBoundary.Meta.MatchBounds.CyclicWords
import ObservationBoundary.Meta.MatchBounds.ForwardClosures
import ObservationBoundary.Meta.MatchBounds.TwoLetters
import ObservationBoundary.Meta.MatchBounds.TopHeights
import ObservationBoundary.Meta.MatchBounds.Overlaps
import ObservationBoundary.Meta.MatchBounds.Consequences
import ObservationBoundary.Meta.MatchBounds.Decision
import ObservationBoundary.Meta.MatchBounds.Observer
import ObservationBoundary.Meta.MatchBounds.Records
import ObservationBoundary.Meta.MatchBounds.SharpBounds
import ObservationBoundary.Meta.MatchBounds.Limits
import ObservationBoundary.Meta.MatchBounds.Witnesses

set_option autoImplicit false

#check @ObservationBoundary.Meta.MatchBounds.HWord
#print axioms ObservationBoundary.Meta.MatchBounds.HWord
#check @ObservationBoundary.Meta.MatchBounds.MStep
#print axioms ObservationBoundary.Meta.MatchBounds.MStep
#check @ObservationBoundary.Meta.MatchBounds.start
#print axioms ObservationBoundary.Meta.MatchBounds.start
#check @ObservationBoundary.Meta.MatchBounds.MatchBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.MatchBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.MatchBounded
#print axioms ObservationBoundary.Meta.MatchBounds.MatchBounded
#check @ObservationBoundary.Meta.MatchBounds.MStep.map
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.map
#check @ObservationBoundary.Meta.MatchBounds.MatchBoundedBy.of_map
#print axioms ObservationBoundary.Meta.MatchBounds.MatchBoundedBy.of_map
#check @ObservationBoundary.Meta.MatchBounds.Tile
#print axioms ObservationBoundary.Meta.MatchBounds.Tile
#check @ObservationBoundary.Meta.MatchBounds.Tiles
#print axioms ObservationBoundary.Meta.MatchBounds.Tiles
#check @ObservationBoundary.Meta.MatchBounds.Tiles.mono
#print axioms ObservationBoundary.Meta.MatchBounds.Tiles.mono
#check @ObservationBoundary.Meta.MatchBounds.triangle
#print axioms ObservationBoundary.Meta.MatchBounds.triangle
#check @ObservationBoundary.Meta.MatchBounds.TileRule
#print axioms ObservationBoundary.Meta.MatchBounds.TileRule
#check @ObservationBoundary.Meta.MatchBounds.Placed
#print axioms ObservationBoundary.Meta.MatchBounds.Placed
#check @ObservationBoundary.Meta.MatchBounds.Filled
#print axioms ObservationBoundary.Meta.MatchBounds.Filled
#check @ObservationBoundary.Meta.MatchBounds.Fits
#print axioms ObservationBoundary.Meta.MatchBounds.Fits
#check @ObservationBoundary.Meta.MatchBounds.stop
#print axioms ObservationBoundary.Meta.MatchBounds.stop
#check @ObservationBoundary.Meta.MatchBounds.stop_mono
#print axioms ObservationBoundary.Meta.MatchBounds.stop_mono
#check @ObservationBoundary.Meta.MatchBounds.fits_append
#print axioms ObservationBoundary.Meta.MatchBounds.fits_append
#check @ObservationBoundary.Meta.MatchBounds.put
#print axioms ObservationBoundary.Meta.MatchBounds.put
#check @ObservationBoundary.Meta.MatchBounds.put_same
#print axioms ObservationBoundary.Meta.MatchBounds.put_same
#check @ObservationBoundary.Meta.MatchBounds.put_row
#print axioms ObservationBoundary.Meta.MatchBounds.put_row
#check @ObservationBoundary.Meta.MatchBounds.put_col
#print axioms ObservationBoundary.Meta.MatchBounds.put_col
#check @ObservationBoundary.Meta.MatchBounds.Filled.put
#print axioms ObservationBoundary.Meta.MatchBounds.Filled.put
#check @ObservationBoundary.Meta.MatchBounds.fits_put_before
#print axioms ObservationBoundary.Meta.MatchBounds.fits_put_before
#check @ObservationBoundary.Meta.MatchBounds.fits_put_after
#print axioms ObservationBoundary.Meta.MatchBounds.fits_put_after
#check @ObservationBoundary.Meta.MatchBounds.fits_put
#print axioms ObservationBoundary.Meta.MatchBounds.fits_put
#check @ObservationBoundary.Meta.MatchBounds.fits_step
#print axioms ObservationBoundary.Meta.MatchBounds.fits_step
#check @ObservationBoundary.Meta.MatchBounds.fits_start
#print axioms ObservationBoundary.Meta.MatchBounds.fits_start
#check @ObservationBoundary.Meta.MatchBounds.Fits.filled
#print axioms ObservationBoundary.Meta.MatchBounds.Fits.filled
#check @ObservationBoundary.Meta.MatchBounds.tiles_of_height
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_of_height
#check @ObservationBoundary.Meta.MatchBounds.layer
#print axioms ObservationBoundary.Meta.MatchBounds.layer
#check @ObservationBoundary.Meta.MatchBounds.peel
#print axioms ObservationBoundary.Meta.MatchBounds.peel
#check @ObservationBoundary.Meta.MatchBounds.height_of_tiles
#print axioms ObservationBoundary.Meta.MatchBounds.height_of_tiles
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_iff
#check @ObservationBoundary.Meta.MatchBounds.tiles_plane_of_triangles
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_plane_of_triangles
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_iff
#check @ObservationBoundary.Meta.MatchBounds.tileSet
#print axioms ObservationBoundary.Meta.MatchBounds.tileSet
#check @ObservationBoundary.Meta.MatchBounds.TilesPlane
#print axioms ObservationBoundary.Meta.MatchBounds.TilesPlane
#check @ObservationBoundary.Meta.MatchBounds.tileSet_finite
#print axioms ObservationBoundary.Meta.MatchBounds.tileSet_finite
#check @ObservationBoundary.Meta.MatchBounds.pairSystem
#print axioms ObservationBoundary.Meta.MatchBounds.pairSystem
#check @ObservationBoundary.Meta.MatchBounds.listSystem
#print axioms ObservationBoundary.Meta.MatchBounds.listSystem
#check @ObservationBoundary.Meta.MatchBounds.tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.tileRules
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_tileRules
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_tileRules
#check @ObservationBoundary.Meta.MatchBounds.primrec_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_tileRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_two
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_two
#check @ObservationBoundary.Meta.MatchBounds.asLists
#print axioms ObservationBoundary.Meta.MatchBounds.asLists
#check @ObservationBoundary.Meta.MatchBounds.listSystem_asLists
#print axioms ObservationBoundary.Meta.MatchBounds.listSystem_asLists
#check @ObservationBoundary.Meta.MatchBounds.primrec_asLists
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_asLists
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded
#check @ObservationBoundary.Meta.MatchBounds.level
#print axioms ObservationBoundary.Meta.MatchBounds.level
#check @ObservationBoundary.Meta.MatchBounds.level_anti
#print axioms ObservationBoundary.Meta.MatchBounds.level_anti
#check @ObservationBoundary.Meta.MatchBounds.level_le
#print axioms ObservationBoundary.Meta.MatchBounds.level_le
#check @ObservationBoundary.Meta.MatchBounds.mem_level_of_height
#print axioms ObservationBoundary.Meta.MatchBounds.mem_level_of_height
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_level
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_level
#check @ObservationBoundary.Meta.MatchBounds.level_const
#print axioms ObservationBoundary.Meta.MatchBounds.level_const
#check @ObservationBoundary.Meta.MatchBounds.level_card_eq_empty_iff
#print axioms ObservationBoundary.Meta.MatchBounds.level_card_eq_empty_iff
#check @ObservationBoundary.Meta.MatchBounds.MStep.context
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.context
#check @ObservationBoundary.Meta.MatchBounds.reach_context
#print axioms ObservationBoundary.Meta.MatchBounds.reach_context
#check @ObservationBoundary.Meta.MatchBounds.reach_append
#print axioms ObservationBoundary.Meta.MatchBounds.reach_append
#check @ObservationBoundary.Meta.MatchBounds.start_append
#print axioms ObservationBoundary.Meta.MatchBounds.start_append
#check @ObservationBoundary.Meta.MatchBounds.exists_least
#print axioms ObservationBoundary.Meta.MatchBounds.exists_least
#check @ObservationBoundary.Meta.MatchBounds.reach_of_single
#print axioms ObservationBoundary.Meta.MatchBounds.reach_of_single
#check @ObservationBoundary.Meta.MatchBounds.reach_of_short
#print axioms ObservationBoundary.Meta.MatchBounds.reach_of_short
#check @ObservationBoundary.Meta.MatchBounds.reach_blocks
#print axioms ObservationBoundary.Meta.MatchBounds.reach_blocks
#check @ObservationBoundary.Meta.MatchBounds.reach_of_subsingleton
#print axioms ObservationBoundary.Meta.MatchBounds.reach_of_subsingleton
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_iff_level
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_iff_level
#check @ObservationBoundary.Meta.MatchBounds.SplitLetter
#print axioms ObservationBoundary.Meta.MatchBounds.SplitLetter
#check @ObservationBoundary.Meta.MatchBounds.SplitRule
#print axioms ObservationBoundary.Meta.MatchBounds.SplitRule
#check @ObservationBoundary.Meta.MatchBounds.Covers
#print axioms ObservationBoundary.Meta.MatchBounds.Covers
#check @ObservationBoundary.Meta.MatchBounds.Covers.append
#print axioms ObservationBoundary.Meta.MatchBounds.Covers.append
#check @ObservationBoundary.Meta.MatchBounds.Covers.split
#print axioms ObservationBoundary.Meta.MatchBounds.Covers.split
#check @ObservationBoundary.Meta.MatchBounds.Covers.bound
#print axioms ObservationBoundary.Meta.MatchBounds.Covers.bound
#check @ObservationBoundary.Meta.MatchBounds.exists_covers_start
#print axioms ObservationBoundary.Meta.MatchBounds.exists_covers_start
#check @ObservationBoundary.Meta.MatchBounds.Covers.step
#print axioms ObservationBoundary.Meta.MatchBounds.Covers.step
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_splitRule
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_splitRule
#check @ObservationBoundary.Meta.MatchBounds.double_step
#print axioms ObservationBoundary.Meta.MatchBounds.double_step
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_splitRule
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_splitRule
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_splitRule_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_splitRule_iff
#check @ObservationBoundary.Meta.MatchBounds.tripleSystem
#print axioms ObservationBoundary.Meta.MatchBounds.tripleSystem
#check @ObservationBoundary.Meta.MatchBounds.tileCode
#print axioms ObservationBoundary.Meta.MatchBounds.tileCode
#check @ObservationBoundary.Meta.MatchBounds.tripleRules
#print axioms ObservationBoundary.Meta.MatchBounds.tripleRules
#check @ObservationBoundary.Meta.MatchBounds.letterCode
#print axioms ObservationBoundary.Meta.MatchBounds.letterCode
#check @ObservationBoundary.Meta.MatchBounds.letterDecode
#print axioms ObservationBoundary.Meta.MatchBounds.letterDecode
#check @ObservationBoundary.Meta.MatchBounds.letterDecode_code
#print axioms ObservationBoundary.Meta.MatchBounds.letterDecode_code
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_tripleRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_tripleRules
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_tripleRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_tripleRules
#check @ObservationBoundary.Meta.MatchBounds.primrec_tripleRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_tripleRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_three
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_three
#check @ObservationBoundary.Meta.MatchBounds.Step
#print axioms ObservationBoundary.Meta.MatchBounds.Step
#check @ObservationBoundary.Meta.MatchBounds.Derives
#print axioms ObservationBoundary.Meta.MatchBounds.Derives
#check @ObservationBoundary.Meta.MatchBounds.CStep
#print axioms ObservationBoundary.Meta.MatchBounds.CStep
#check @ObservationBoundary.Meta.MatchBounds.ChangeBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.ChangeBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.ChangeBounded
#print axioms ObservationBoundary.Meta.MatchBounds.ChangeBounded
#check @ObservationBoundary.Meta.MatchBounds.square
#print axioms ObservationBoundary.Meta.MatchBounds.square
#check @ObservationBoundary.Meta.MatchBounds.inverse
#print axioms ObservationBoundary.Meta.MatchBounds.inverse
#check @ObservationBoundary.Meta.MatchBounds.PreservesRegular
#print axioms ObservationBoundary.Meta.MatchBounds.PreservesRegular
#check @ObservationBoundary.Meta.MatchBounds.CycleStep
#print axioms ObservationBoundary.Meta.MatchBounds.CycleStep
#check @ObservationBoundary.Meta.MatchBounds.TerminatesOnCycles
#print axioms ObservationBoundary.Meta.MatchBounds.TerminatesOnCycles
#check @ObservationBoundary.Meta.MatchBounds.TilesPeriodically
#print axioms ObservationBoundary.Meta.MatchBounds.TilesPeriodically
#check @ObservationBoundary.Meta.MatchBounds.Terminates
#print axioms ObservationBoundary.Meta.MatchBounds.Terminates
#check @ObservationBoundary.Meta.MatchBounds.UndecidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.UndecidableOn
#check @ObservationBoundary.Meta.MatchBounds.computablePred_of_partrec
#print axioms ObservationBoundary.Meta.MatchBounds.computablePred_of_partrec
#check @ObservationBoundary.Meta.MatchBounds.CStep.map
#print axioms ObservationBoundary.Meta.MatchBounds.CStep.map
#check @ObservationBoundary.Meta.MatchBounds.ChangeBoundedBy.of_map
#print axioms ObservationBoundary.Meta.MatchBounds.ChangeBoundedBy.of_map
#check @ObservationBoundary.Meta.MatchBounds.Derives.reach
#print axioms ObservationBoundary.Meta.MatchBounds.Derives.reach
#check @ObservationBoundary.Meta.MatchBounds.exists_derives_iff
#print axioms ObservationBoundary.Meta.MatchBounds.exists_derives_iff
#check @ObservationBoundary.Meta.MatchBounds.TilesPeriodically.tiles
#print axioms ObservationBoundary.Meta.MatchBounds.TilesPeriodically.tiles
#check @ObservationBoundary.Meta.MatchBounds.turned
#print axioms ObservationBoundary.Meta.MatchBounds.turned
#check @ObservationBoundary.Meta.MatchBounds.tiles_turned
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_turned
#check @ObservationBoundary.Meta.MatchBounds.tiles_turned_iff
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_turned_iff
#check @ObservationBoundary.Meta.MatchBounds.inverse_of_turned_rule
#print axioms ObservationBoundary.Meta.MatchBounds.inverse_of_turned_rule
#check @ObservationBoundary.Meta.MatchBounds.turned_of_inverse_rule
#print axioms ObservationBoundary.Meta.MatchBounds.turned_of_inverse_rule
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_inverse_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_inverse_iff
#check @ObservationBoundary.Meta.MatchBounds.changeBoundedBy_inverse_iff
#print axioms ObservationBoundary.Meta.MatchBounds.changeBoundedBy_inverse_iff
#check @ObservationBoundary.Meta.MatchBounds.turned_finite
#print axioms ObservationBoundary.Meta.MatchBounds.turned_finite
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_inverse_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_inverse_iff
#check @ObservationBoundary.Meta.MatchBounds.inverse_pairSystem_swap
#print axioms ObservationBoundary.Meta.MatchBounds.inverse_pairSystem_swap
#check @ObservationBoundary.Meta.MatchBounds.primrec_map_swap
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_map_swap
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_inverse
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_inverse
#check @ObservationBoundary.Meta.MatchBounds.step_layer
#print axioms ObservationBoundary.Meta.MatchBounds.step_layer
#check @ObservationBoundary.Meta.MatchBounds.derive_triangle
#print axioms ObservationBoundary.Meta.MatchBounds.derive_triangle
#check @ObservationBoundary.Meta.MatchBounds.alternating
#print axioms ObservationBoundary.Meta.MatchBounds.alternating
#check @ObservationBoundary.Meta.MatchBounds.alternating_staircase
#print axioms ObservationBoundary.Meta.MatchBounds.alternating_staircase
#check @ObservationBoundary.Meta.MatchBounds.alternating_count
#print axioms ObservationBoundary.Meta.MatchBounds.alternating_count
#check @ObservationBoundary.Meta.MatchBounds.countP_step
#print axioms ObservationBoundary.Meta.MatchBounds.countP_step
#check @ObservationBoundary.Meta.MatchBounds.not_preservesRegular_of_tiles
#print axioms ObservationBoundary.Meta.MatchBounds.not_preservesRegular_of_tiles
#check @ObservationBoundary.Meta.MatchBounds.preservesRegular_iff
#print axioms ObservationBoundary.Meta.MatchBounds.preservesRegular_iff
#check @ObservationBoundary.Meta.MatchBounds.isRegular_preimage_map
#print axioms ObservationBoundary.Meta.MatchBounds.isRegular_preimage_map
#check @ObservationBoundary.Meta.MatchBounds.reach_map
#print axioms ObservationBoundary.Meta.MatchBounds.reach_map
#check @ObservationBoundary.Meta.MatchBounds.PreservesRegular.of_equiv
#print axioms ObservationBoundary.Meta.MatchBounds.PreservesRegular.of_equiv
#check @ObservationBoundary.Meta.MatchBounds.preservesRegular_tileSet
#print axioms ObservationBoundary.Meta.MatchBounds.preservesRegular_tileSet
#check @ObservationBoundary.Meta.MatchBounds.not_computable_preservesRegular
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_preservesRegular
#check @ObservationBoundary.Meta.MatchBounds.across
#print axioms ObservationBoundary.Meta.MatchBounds.across
#check @ObservationBoundary.Meta.MatchBounds.rise
#print axioms ObservationBoundary.Meta.MatchBounds.rise
#check @ObservationBoundary.Meta.MatchBounds.rise_add_across
#print axioms ObservationBoundary.Meta.MatchBounds.rise_add_across
#check @ObservationBoundary.Meta.MatchBounds.across_append
#print axioms ObservationBoundary.Meta.MatchBounds.across_append
#check @ObservationBoundary.Meta.MatchBounds.rise_append
#print axioms ObservationBoundary.Meta.MatchBounds.rise_append
#check @ObservationBoundary.Meta.MatchBounds.under
#print axioms ObservationBoundary.Meta.MatchBounds.under
#check @ObservationBoundary.Meta.MatchBounds.mem_under_inl
#print axioms ObservationBoundary.Meta.MatchBounds.mem_under_inl
#check @ObservationBoundary.Meta.MatchBounds.under_box
#print axioms ObservationBoundary.Meta.MatchBounds.under_box
#check @ObservationBoundary.Meta.MatchBounds.under_closed
#print axioms ObservationBoundary.Meta.MatchBounds.under_closed
#check @ObservationBoundary.Meta.MatchBounds.under_append
#print axioms ObservationBoundary.Meta.MatchBounds.under_append
#check @ObservationBoundary.Meta.MatchBounds.card_under_le
#print axioms ObservationBoundary.Meta.MatchBounds.card_under_le
#check @ObservationBoundary.Meta.MatchBounds.under_step
#print axioms ObservationBoundary.Meta.MatchBounds.under_step
#check @ObservationBoundary.Meta.MatchBounds.stop_start
#print axioms ObservationBoundary.Meta.MatchBounds.stop_start
#check @ObservationBoundary.Meta.MatchBounds.fits_zero
#print axioms ObservationBoundary.Meta.MatchBounds.fits_zero
#check @ObservationBoundary.Meta.MatchBounds.Record
#print axioms ObservationBoundary.Meta.MatchBounds.Record
#check @ObservationBoundary.Meta.MatchBounds.Record.refl
#print axioms ObservationBoundary.Meta.MatchBounds.Record.refl
#check @ObservationBoundary.Meta.MatchBounds.Record.step
#print axioms ObservationBoundary.Meta.MatchBounds.Record.step
#check @ObservationBoundary.Meta.MatchBounds.Derives.record
#print axioms ObservationBoundary.Meta.MatchBounds.Derives.record
#check @ObservationBoundary.Meta.MatchBounds.Placed.tiles
#print axioms ObservationBoundary.Meta.MatchBounds.Placed.tiles
#check @ObservationBoundary.Meta.MatchBounds.Record.square
#print axioms ObservationBoundary.Meta.MatchBounds.Record.square
#check @ObservationBoundary.Meta.MatchBounds.derives_le_quarter
#print axioms ObservationBoundary.Meta.MatchBounds.derives_le_quarter
#check @ObservationBoundary.Meta.MatchBounds.derives_le_linear
#print axioms ObservationBoundary.Meta.MatchBounds.derives_le_linear
#check @ObservationBoundary.Meta.MatchBounds.Derives.trans
#print axioms ObservationBoundary.Meta.MatchBounds.Derives.trans
#check @ObservationBoundary.Meta.MatchBounds.Derives.context
#print axioms ObservationBoundary.Meta.MatchBounds.Derives.context
#check @ObservationBoundary.Meta.MatchBounds.Derives.map
#print axioms ObservationBoundary.Meta.MatchBounds.Derives.map
#check @ObservationBoundary.Meta.MatchBounds.edgeCol
#print axioms ObservationBoundary.Meta.MatchBounds.edgeCol
#check @ObservationBoundary.Meta.MatchBounds.edgeRow
#print axioms ObservationBoundary.Meta.MatchBounds.edgeRow
#check @ObservationBoundary.Meta.MatchBounds.edgeCol_succ
#print axioms ObservationBoundary.Meta.MatchBounds.edgeCol_succ
#check @ObservationBoundary.Meta.MatchBounds.edgeRow_succ
#print axioms ObservationBoundary.Meta.MatchBounds.edgeRow_succ
#check @ObservationBoundary.Meta.MatchBounds.derives_row
#print axioms ObservationBoundary.Meta.MatchBounds.derives_row
#check @ObservationBoundary.Meta.MatchBounds.derives_rectangle
#print axioms ObservationBoundary.Meta.MatchBounds.derives_rectangle
#check @ObservationBoundary.Meta.MatchBounds.exists_edges
#print axioms ObservationBoundary.Meta.MatchBounds.exists_edges
#check @ObservationBoundary.Meta.MatchBounds.exists_derives_quarter
#print axioms ObservationBoundary.Meta.MatchBounds.exists_derives_quarter
#check @ObservationBoundary.Meta.MatchBounds.tiles_plane_of_squares
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_plane_of_squares
#check @ObservationBoundary.Meta.MatchBounds.exists_not_square
#print axioms ObservationBoundary.Meta.MatchBounds.exists_not_square
#check @ObservationBoundary.Meta.MatchBounds.linear_iff
#print axioms ObservationBoundary.Meta.MatchBounds.linear_iff
#check @ObservationBoundary.Meta.MatchBounds.SouthHeight
#print axioms ObservationBoundary.Meta.MatchBounds.SouthHeight
#check @ObservationBoundary.Meta.MatchBounds.EastHeight
#print axioms ObservationBoundary.Meta.MatchBounds.EastHeight
#check @ObservationBoundary.Meta.MatchBounds.SouthHeight.succ
#print axioms ObservationBoundary.Meta.MatchBounds.SouthHeight.succ
#check @ObservationBoundary.Meta.MatchBounds.EastHeight.succ
#print axioms ObservationBoundary.Meta.MatchBounds.EastHeight.succ
#check @ObservationBoundary.Meta.MatchBounds.Carries
#print axioms ObservationBoundary.Meta.MatchBounds.Carries
#check @ObservationBoundary.Meta.MatchBounds.carries_append
#print axioms ObservationBoundary.Meta.MatchBounds.carries_append
#check @ObservationBoundary.Meta.MatchBounds.Carries.mono
#print axioms ObservationBoundary.Meta.MatchBounds.Carries.mono
#check @ObservationBoundary.Meta.MatchBounds.carries_start
#print axioms ObservationBoundary.Meta.MatchBounds.carries_start
#check @ObservationBoundary.Meta.MatchBounds.Carries.diagonal
#print axioms ObservationBoundary.Meta.MatchBounds.Carries.diagonal
#check @ObservationBoundary.Meta.MatchBounds.stop_eq
#print axioms ObservationBoundary.Meta.MatchBounds.stop_eq
#check @ObservationBoundary.Meta.MatchBounds.exists_carries
#print axioms ObservationBoundary.Meta.MatchBounds.exists_carries
#check @ObservationBoundary.Meta.MatchBounds.changeBoundedBy_of_square
#print axioms ObservationBoundary.Meta.MatchBounds.changeBoundedBy_of_square
#check @ObservationBoundary.Meta.MatchBounds.heightV
#print axioms ObservationBoundary.Meta.MatchBounds.heightV
#check @ObservationBoundary.Meta.MatchBounds.heightH
#print axioms ObservationBoundary.Meta.MatchBounds.heightH
#check @ObservationBoundary.Meta.MatchBounds.heightV_succ
#print axioms ObservationBoundary.Meta.MatchBounds.heightV_succ
#check @ObservationBoundary.Meta.MatchBounds.heightH_succ
#print axioms ObservationBoundary.Meta.MatchBounds.heightH_succ
#check @ObservationBoundary.Meta.MatchBounds.exists_change_height
#print axioms ObservationBoundary.Meta.MatchBounds.exists_change_height
#check @ObservationBoundary.Meta.MatchBounds.changeBounded_iff
#print axioms ObservationBoundary.Meta.MatchBounds.changeBounded_iff
#check @ObservationBoundary.Meta.MatchBounds.tileRule_code
#print axioms ObservationBoundary.Meta.MatchBounds.tileRule_code
#check @ObservationBoundary.Meta.MatchBounds.tileRule_decode
#print axioms ObservationBoundary.Meta.MatchBounds.tileRule_decode
#check @ObservationBoundary.Meta.MatchBounds.changeBounded_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.changeBounded_tileRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_of_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_of_tileRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_changeBounded
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_changeBounded
#check @ObservationBoundary.Meta.MatchBounds.barrier_linear
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_linear
#check @ObservationBoundary.Meta.MatchBounds.HeightsOf
#print axioms ObservationBoundary.Meta.MatchBounds.HeightsOf
#check @ObservationBoundary.Meta.MatchBounds.heightsOf_append
#print axioms ObservationBoundary.Meta.MatchBounds.heightsOf_append
#check @ObservationBoundary.Meta.MatchBounds.heightsOf_start
#print axioms ObservationBoundary.Meta.MatchBounds.heightsOf_start
#check @ObservationBoundary.Meta.MatchBounds.HeightsOf.congr_before
#print axioms ObservationBoundary.Meta.MatchBounds.HeightsOf.congr_before
#check @ObservationBoundary.Meta.MatchBounds.HeightsOf.congr_after
#print axioms ObservationBoundary.Meta.MatchBounds.HeightsOf.congr_after
#check @ObservationBoundary.Meta.MatchBounds.le_height_iff_filled
#print axioms ObservationBoundary.Meta.MatchBounds.le_height_iff_filled
#check @ObservationBoundary.Meta.MatchBounds.exists_height_equations
#print axioms ObservationBoundary.Meta.MatchBounds.exists_height_equations
#check @ObservationBoundary.Meta.MatchBounds.exists_heights
#print axioms ObservationBoundary.Meta.MatchBounds.exists_heights
#check @ObservationBoundary.Meta.MatchBounds.Record.convex
#print axioms ObservationBoundary.Meta.MatchBounds.Record.convex
#check @ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_iff_wf
#print axioms ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_iff_wf
#check @ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_of_chain
#print axioms ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_of_chain
#check @ObservationBoundary.Meta.MatchBounds.cycle_layer
#print axioms ObservationBoundary.Meta.MatchBounds.cycle_layer
#check @ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_of_periodic
#print axioms ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_of_periodic
#check @ObservationBoundary.Meta.MatchBounds.Run
#print axioms ObservationBoundary.Meta.MatchBounds.Run
#check @ObservationBoundary.Meta.MatchBounds.Next
#print axioms ObservationBoundary.Meta.MatchBounds.Next
#check @ObservationBoundary.Meta.MatchBounds.Next.exists
#print axioms ObservationBoundary.Meta.MatchBounds.Next.exists
#check @ObservationBoundary.Meta.MatchBounds.Run.keep
#print axioms ObservationBoundary.Meta.MatchBounds.Run.keep
#check @ObservationBoundary.Meta.MatchBounds.Run.next_east
#print axioms ObservationBoundary.Meta.MatchBounds.Run.next_east
#check @ObservationBoundary.Meta.MatchBounds.Run.next_south
#print axioms ObservationBoundary.Meta.MatchBounds.Run.next_south
#check @ObservationBoundary.Meta.MatchBounds.Run.ne
#print axioms ObservationBoundary.Meta.MatchBounds.Run.ne
#check @ObservationBoundary.Meta.MatchBounds.Run.touched
#print axioms ObservationBoundary.Meta.MatchBounds.Run.touched
#check @ObservationBoundary.Meta.MatchBounds.tilesPeriodically_of_maps
#print axioms ObservationBoundary.Meta.MatchBounds.tilesPeriodically_of_maps
#check @ObservationBoundary.Meta.MatchBounds.mod_injective
#print axioms ObservationBoundary.Meta.MatchBounds.mod_injective
#check @ObservationBoundary.Meta.MatchBounds.mod_shift
#print axioms ObservationBoundary.Meta.MatchBounds.mod_shift
#check @ObservationBoundary.Meta.MatchBounds.Run.tilesPeriodically
#print axioms ObservationBoundary.Meta.MatchBounds.Run.tilesPeriodically
#check @ObservationBoundary.Meta.MatchBounds.Reads
#print axioms ObservationBoundary.Meta.MatchBounds.Reads
#check @ObservationBoundary.Meta.MatchBounds.reads_exists
#print axioms ObservationBoundary.Meta.MatchBounds.reads_exists
#check @ObservationBoundary.Meta.MatchBounds.Reads.word
#print axioms ObservationBoundary.Meta.MatchBounds.Reads.word
#check @ObservationBoundary.Meta.MatchBounds.Reads.step
#print axioms ObservationBoundary.Meta.MatchBounds.Reads.step
#check @ObservationBoundary.Meta.MatchBounds.exists_run
#print axioms ObservationBoundary.Meta.MatchBounds.exists_run
#check @ObservationBoundary.Meta.MatchBounds.Run.repeat
#print axioms ObservationBoundary.Meta.MatchBounds.Run.repeat
#check @ObservationBoundary.Meta.MatchBounds.Run.exists_eq
#print axioms ObservationBoundary.Meta.MatchBounds.Run.exists_eq
#check @ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_iff
#print axioms ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_iff
#check @ObservationBoundary.Meta.MatchBounds.CycleStep.map
#print axioms ObservationBoundary.Meta.MatchBounds.CycleStep.map
#check @ObservationBoundary.Meta.MatchBounds.Reached
#print axioms ObservationBoundary.Meta.MatchBounds.Reached
#check @ObservationBoundary.Meta.MatchBounds.Reached.start
#print axioms ObservationBoundary.Meta.MatchBounds.Reached.start
#check @ObservationBoundary.Meta.MatchBounds.flatten_rotate
#print axioms ObservationBoundary.Meta.MatchBounds.flatten_rotate
#check @ObservationBoundary.Meta.MatchBounds.Reached.rotate
#print axioms ObservationBoundary.Meta.MatchBounds.Reached.rotate
#check @ObservationBoundary.Meta.MatchBounds.Reached.step
#print axioms ObservationBoundary.Meta.MatchBounds.Reached.step
#check @ObservationBoundary.Meta.MatchBounds.Reached.le
#print axioms ObservationBoundary.Meta.MatchBounds.Reached.le
#check @ObservationBoundary.Meta.MatchBounds.weight
#print axioms ObservationBoundary.Meta.MatchBounds.weight
#check @ObservationBoundary.Meta.MatchBounds.weight_append
#print axioms ObservationBoundary.Meta.MatchBounds.weight_append
#check @ObservationBoundary.Meta.MatchBounds.weight_rotate
#print axioms ObservationBoundary.Meta.MatchBounds.weight_rotate
#check @ObservationBoundary.Meta.MatchBounds.acc_of_reached
#print axioms ObservationBoundary.Meta.MatchBounds.acc_of_reached
#check @ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_of_matchBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_of_matchBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_of_matchBounded
#print axioms ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_of_matchBounded
#check @ObservationBoundary.Meta.MatchBounds.InseparablePeriodic
#print axioms ObservationBoundary.Meta.MatchBounds.InseparablePeriodic
#check @ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.not_terminatesOnCycles_tileRules
#check @ObservationBoundary.Meta.MatchBounds.barrier_cycles
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_cycles
#check @ObservationBoundary.Meta.MatchBounds.not_computable_terminatesOnCycles
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_terminatesOnCycles
#check @ObservationBoundary.Meta.MatchBounds.RFC
#print axioms ObservationBoundary.Meta.MatchBounds.RFC
#check @ObservationBoundary.Meta.MatchBounds.MatchBoundedOn
#print axioms ObservationBoundary.Meta.MatchBounds.MatchBoundedOn
#check @ObservationBoundary.Meta.MatchBounds.Extended
#print axioms ObservationBoundary.Meta.MatchBounds.Extended
#check @ObservationBoundary.Meta.MatchBounds.Marked
#print axioms ObservationBoundary.Meta.MatchBounds.Marked
#check @ObservationBoundary.Meta.MatchBounds.markedStarts
#print axioms ObservationBoundary.Meta.MatchBounds.markedStarts
#check @ObservationBoundary.Meta.MatchBounds.Above
#print axioms ObservationBoundary.Meta.MatchBounds.Above
#check @ObservationBoundary.Meta.MatchBounds.Above.map_fst
#print axioms ObservationBoundary.Meta.MatchBounds.Above.map_fst
#check @ObservationBoundary.Meta.MatchBounds.Above.split
#print axioms ObservationBoundary.Meta.MatchBounds.Above.split
#check @ObservationBoundary.Meta.MatchBounds.Above.exists_le
#print axioms ObservationBoundary.Meta.MatchBounds.Above.exists_le
#check @ObservationBoundary.Meta.MatchBounds.Above.bound
#print axioms ObservationBoundary.Meta.MatchBounds.Above.bound
#check @ObservationBoundary.Meta.MatchBounds.Above.step
#print axioms ObservationBoundary.Meta.MatchBounds.Above.step
#check @ObservationBoundary.Meta.MatchBounds.Above.reach
#print axioms ObservationBoundary.Meta.MatchBounds.Above.reach
#check @ObservationBoundary.Meta.MatchBounds.above_start
#print axioms ObservationBoundary.Meta.MatchBounds.above_start
#check @ObservationBoundary.Meta.MatchBounds.start_above
#print axioms ObservationBoundary.Meta.MatchBounds.start_above
#check @ObservationBoundary.Meta.MatchBounds.split_around
#print axioms ObservationBoundary.Meta.MatchBounds.split_around
#check @ObservationBoundary.Meta.MatchBounds.reach_split
#print axioms ObservationBoundary.Meta.MatchBounds.reach_split
#check @ObservationBoundary.Meta.MatchBounds.reach_split_back
#print axioms ObservationBoundary.Meta.MatchBounds.reach_split_back
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_letters
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_letters
#check @ObservationBoundary.Meta.MatchBounds.someRules
#print axioms ObservationBoundary.Meta.MatchBounds.someRules
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_someRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_someRules
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_new_rules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_new_rules
#check @ObservationBoundary.Meta.MatchBounds.MStep.source_ne_nil
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.source_ne_nil
#check @ObservationBoundary.Meta.MatchBounds.eq_nil_of_reach_nil
#print axioms ObservationBoundary.Meta.MatchBounds.eq_nil_of_reach_nil
#check @ObservationBoundary.Meta.MatchBounds.rfc_word
#print axioms ObservationBoundary.Meta.MatchBounds.rfc_word
#check @ObservationBoundary.Meta.MatchBounds.bound_of_rfc
#print axioms ObservationBoundary.Meta.MatchBounds.bound_of_rfc
#check @ObservationBoundary.Meta.MatchBounds.reach_marked_word
#print axioms ObservationBoundary.Meta.MatchBounds.reach_marked_word
#check @ObservationBoundary.Meta.MatchBounds.bound_of_marked
#print axioms ObservationBoundary.Meta.MatchBounds.bound_of_marked
#check @ObservationBoundary.Meta.MatchBounds.Unmarks
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.append
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.append
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.split
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.split
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.map_some
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.map_some
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.eq_of_map_some
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.eq_of_map_some
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.zero
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.zero
#check @ObservationBoundary.Meta.MatchBounds.exists_unmarks
#print axioms ObservationBoundary.Meta.MatchBounds.exists_unmarks
#check @ObservationBoundary.Meta.MatchBounds.exists_map_some
#print axioms ObservationBoundary.Meta.MatchBounds.exists_map_some
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.step
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.step
#check @ObservationBoundary.Meta.MatchBounds.marked_zero
#print axioms ObservationBoundary.Meta.MatchBounds.marked_zero
#check @ObservationBoundary.Meta.MatchBounds.Unmarks.reach
#print axioms ObservationBoundary.Meta.MatchBounds.Unmarks.reach
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_marked
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_marked
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_extended_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_extended_iff
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedOn_rfc_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedOn_rfc_iff
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedOn_marked_iff
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedOn_marked_iff
#check @ObservationBoundary.Meta.MatchBounds.pairLetters
#print axioms ObservationBoundary.Meta.MatchBounds.pairLetters
#check @ObservationBoundary.Meta.MatchBounds.extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.extendPairs
#check @ObservationBoundary.Meta.MatchBounds.extendPairs_old
#print axioms ObservationBoundary.Meta.MatchBounds.extendPairs_old
#check @ObservationBoundary.Meta.MatchBounds.extendPairs_new
#print axioms ObservationBoundary.Meta.MatchBounds.extendPairs_new
#check @ObservationBoundary.Meta.MatchBounds.mem_pairLetters
#print axioms ObservationBoundary.Meta.MatchBounds.mem_pairLetters
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedOn_rfc_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedOn_rfc_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedOn_marked_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedOn_marked_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.primrec_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_rfc
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_rfc
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_marked
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_marked
#check @ObservationBoundary.Meta.MatchBounds.codeWord
#print axioms ObservationBoundary.Meta.MatchBounds.codeWord
#check @ObservationBoundary.Meta.MatchBounds.codeOf
#print axioms ObservationBoundary.Meta.MatchBounds.codeOf
#check @ObservationBoundary.Meta.MatchBounds.CodeRule
#print axioms ObservationBoundary.Meta.MatchBounds.CodeRule
#check @ObservationBoundary.Meta.MatchBounds.codeOf_eq_flatMap
#print axioms ObservationBoundary.Meta.MatchBounds.codeOf_eq_flatMap
#check @ObservationBoundary.Meta.MatchBounds.length_codeWord
#print axioms ObservationBoundary.Meta.MatchBounds.length_codeWord
#check @ObservationBoundary.Meta.MatchBounds.codeWord_ne_nil
#print axioms ObservationBoundary.Meta.MatchBounds.codeWord_ne_nil
#check @ObservationBoundary.Meta.MatchBounds.of_codeWord_eq_false
#print axioms ObservationBoundary.Meta.MatchBounds.of_codeWord_eq_false
#check @ObservationBoundary.Meta.MatchBounds.codeWord_injective
#print axioms ObservationBoundary.Meta.MatchBounds.codeWord_injective
#check @ObservationBoundary.Meta.MatchBounds.codeWord_overlap
#print axioms ObservationBoundary.Meta.MatchBounds.codeWord_overlap
#check @ObservationBoundary.Meta.MatchBounds.Piece
#print axioms ObservationBoundary.Meta.MatchBounds.Piece
#check @ObservationBoundary.Meta.MatchBounds.Piece.word
#print axioms ObservationBoundary.Meta.MatchBounds.Piece.word
#check @ObservationBoundary.Meta.MatchBounds.piecesWord
#print axioms ObservationBoundary.Meta.MatchBounds.piecesWord
#check @ObservationBoundary.Meta.MatchBounds.decoded
#print axioms ObservationBoundary.Meta.MatchBounds.decoded
#check @ObservationBoundary.Meta.MatchBounds.Aligned
#print axioms ObservationBoundary.Meta.MatchBounds.Aligned
#check @ObservationBoundary.Meta.MatchBounds.piecesWord_append
#print axioms ObservationBoundary.Meta.MatchBounds.piecesWord_append
#check @ObservationBoundary.Meta.MatchBounds.piecesWord_cons
#print axioms ObservationBoundary.Meta.MatchBounds.piecesWord_cons
#check @ObservationBoundary.Meta.MatchBounds.Piece.word_ne_nil
#print axioms ObservationBoundary.Meta.MatchBounds.Piece.word_ne_nil
#check @ObservationBoundary.Meta.MatchBounds.map_fst_piecesWord_inr
#print axioms ObservationBoundary.Meta.MatchBounds.map_fst_piecesWord_inr
#check @ObservationBoundary.Meta.MatchBounds.mem_heights_piecesWord_inr
#print axioms ObservationBoundary.Meta.MatchBounds.mem_heights_piecesWord_inr
#check @ObservationBoundary.Meta.MatchBounds.piecesWord_inr_const
#print axioms ObservationBoundary.Meta.MatchBounds.piecesWord_inr_const
#check @ObservationBoundary.Meta.MatchBounds.length_piecesWord_inr
#print axioms ObservationBoundary.Meta.MatchBounds.length_piecesWord_inr
#check @ObservationBoundary.Meta.MatchBounds.MStep.code
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.code
#check @ObservationBoundary.Meta.MatchBounds.exists_aligned_start
#print axioms ObservationBoundary.Meta.MatchBounds.exists_aligned_start
#check @ObservationBoundary.Meta.MatchBounds.prefix_of_length_piecesWord
#print axioms ObservationBoundary.Meta.MatchBounds.prefix_of_length_piecesWord
#check @ObservationBoundary.Meta.MatchBounds.Aligned.split
#print axioms ObservationBoundary.Meta.MatchBounds.Aligned.split
#check @ObservationBoundary.Meta.MatchBounds.Aligned.replace
#print axioms ObservationBoundary.Meta.MatchBounds.Aligned.replace
#check @ObservationBoundary.Meta.MatchBounds.Aligned.step
#print axioms ObservationBoundary.Meta.MatchBounds.Aligned.step
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_codeRule
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_codeRule
#check @ObservationBoundary.Meta.MatchBounds.tileBound
#print axioms ObservationBoundary.Meta.MatchBounds.tileBound
#check @ObservationBoundary.Meta.MatchBounds.codedTileRules
#print axioms ObservationBoundary.Meta.MatchBounds.codedTileRules
#check @ObservationBoundary.Meta.MatchBounds.tileBound_spec
#print axioms ObservationBoundary.Meta.MatchBounds.tileBound_spec
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_codedTileRules
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_codedTileRules
#check @ObservationBoundary.Meta.MatchBounds.primrec_codeWord
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_codeWord
#check @ObservationBoundary.Meta.MatchBounds.primrec_codedTileRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_codedTileRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_bool
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_matchBounded_bool
#check @ObservationBoundary.Meta.MatchBounds.TStep
#print axioms ObservationBoundary.Meta.MatchBounds.TStep
#check @ObservationBoundary.Meta.MatchBounds.TopBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.TopBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.TopBounded
#print axioms ObservationBoundary.Meta.MatchBounds.TopBounded
#check @ObservationBoundary.Meta.MatchBounds.Machine
#print axioms ObservationBoundary.Meta.MatchBounds.Machine
#check @ObservationBoundary.Meta.MatchBounds.Config
#print axioms ObservationBoundary.Meta.MatchBounds.Config
#check @ObservationBoundary.Meta.MatchBounds.Machine.next
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.next
#check @ObservationBoundary.Meta.MatchBounds.Machine.Mortal
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.Mortal
#check @ObservationBoundary.Meta.MatchBounds.mem_of_lookup_eq_some
#print axioms ObservationBoundary.Meta.MatchBounds.mem_of_lookup_eq_some
#check @ObservationBoundary.Meta.MatchBounds.lookup_eq_none_of_forall_ne
#print axioms ObservationBoundary.Meta.MatchBounds.lookup_eq_none_of_forall_ne
#check @ObservationBoundary.Meta.MatchBounds.Machine.bound
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.bound
#check @ObservationBoundary.Meta.MatchBounds.Machine.lt_bound_of_mem
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.lt_bound_of_mem
#check @ObservationBoundary.Meta.MatchBounds.clamp
#print axioms ObservationBoundary.Meta.MatchBounds.clamp
#check @ObservationBoundary.Meta.MatchBounds.clamp_mem_range
#print axioms ObservationBoundary.Meta.MatchBounds.clamp_mem_range
#check @ObservationBoundary.Meta.MatchBounds.clamp_eq_of_lt
#print axioms ObservationBoundary.Meta.MatchBounds.clamp_eq_of_lt
#check @ObservationBoundary.Meta.MatchBounds.lookup_clamp
#print axioms ObservationBoundary.Meta.MatchBounds.lookup_clamp
#check @ObservationBoundary.Meta.MatchBounds.normConfig
#print axioms ObservationBoundary.Meta.MatchBounds.normConfig
#check @ObservationBoundary.Meta.MatchBounds.next_normConfig
#print axioms ObservationBoundary.Meta.MatchBounds.next_normConfig
#check @ObservationBoundary.Meta.MatchBounds.iterNext
#print axioms ObservationBoundary.Meta.MatchBounds.iterNext
#check @ObservationBoundary.Meta.MatchBounds.iterNext_succ_right
#print axioms ObservationBoundary.Meta.MatchBounds.iterNext_succ_right
#check @ObservationBoundary.Meta.MatchBounds.iterNext_of_steps
#print axioms ObservationBoundary.Meta.MatchBounds.iterNext_of_steps
#check @ObservationBoundary.Meta.MatchBounds.iterNext_congr
#print axioms ObservationBoundary.Meta.MatchBounds.iterNext_congr
#check @ObservationBoundary.Meta.MatchBounds.Machine.Mortal.exists_run_bound
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.Mortal.exists_run_bound
#check @ObservationBoundary.Meta.MatchBounds.stSym
#print axioms ObservationBoundary.Meta.MatchBounds.stSym
#check @ObservationBoundary.Meta.MatchBounds.leftSym
#print axioms ObservationBoundary.Meta.MatchBounds.leftSym
#check @ObservationBoundary.Meta.MatchBounds.rightSym
#print axioms ObservationBoundary.Meta.MatchBounds.rightSym
#check @ObservationBoundary.Meta.MatchBounds.Machine.letters
#print axioms ObservationBoundary.Meta.MatchBounds.Machine.letters
#check @ObservationBoundary.Meta.MatchBounds.mem_letters_of_lookup
#print axioms ObservationBoundary.Meta.MatchBounds.mem_letters_of_lookup
#check @ObservationBoundary.Meta.MatchBounds.entryRules
#print axioms ObservationBoundary.Meta.MatchBounds.entryRules
#check @ObservationBoundary.Meta.MatchBounds.machineRules
#print axioms ObservationBoundary.Meta.MatchBounds.machineRules
#check @ObservationBoundary.Meta.MatchBounds.mem_machineRules_iff
#print axioms ObservationBoundary.Meta.MatchBounds.mem_machineRules_iff
#check @ObservationBoundary.Meta.MatchBounds.machineRules_length_eq
#print axioms ObservationBoundary.Meta.MatchBounds.machineRules_length_eq
#check @ObservationBoundary.Meta.MatchBounds.BlockKind
#print axioms ObservationBoundary.Meta.MatchBounds.BlockKind
#check @ObservationBoundary.Meta.MatchBounds.Block
#print axioms ObservationBoundary.Meta.MatchBounds.Block
#check @ObservationBoundary.Meta.MatchBounds.Block.toWord
#print axioms ObservationBoundary.Meta.MatchBounds.Block.toWord
#check @ObservationBoundary.Meta.MatchBounds.Block.kind
#print axioms ObservationBoundary.Meta.MatchBounds.Block.kind
#check @ObservationBoundary.Meta.MatchBounds.Block.WF
#print axioms ObservationBoundary.Meta.MatchBounds.Block.WF
#check @ObservationBoundary.Meta.MatchBounds.Block.toWord_ne_nil
#print axioms ObservationBoundary.Meta.MatchBounds.Block.toWord_ne_nil
#check @ObservationBoundary.Meta.MatchBounds.AdjKind
#print axioms ObservationBoundary.Meta.MatchBounds.AdjKind
#check @ObservationBoundary.Meta.MatchBounds.ValidKinds
#print axioms ObservationBoundary.Meta.MatchBounds.ValidKinds
#check @ObservationBoundary.Meta.MatchBounds.ValidKinds.not_active_inertR
#print axioms ObservationBoundary.Meta.MatchBounds.ValidKinds.not_active_inertR
#check @ObservationBoundary.Meta.MatchBounds.ValidKinds.not_inertL_active
#print axioms ObservationBoundary.Meta.MatchBounds.ValidKinds.not_inertL_active
#check @ObservationBoundary.Meta.MatchBounds.Block.kind_eq_inertR_of_head
#print axioms ObservationBoundary.Meta.MatchBounds.Block.kind_eq_inertR_of_head
#check @ObservationBoundary.Meta.MatchBounds.Block.kind_eq_inertL_of_last
#print axioms ObservationBoundary.Meta.MatchBounds.Block.kind_eq_inertL_of_last
#check @ObservationBoundary.Meta.MatchBounds.split_at_mid
#print axioms ObservationBoundary.Meta.MatchBounds.split_at_mid
#check @ObservationBoundary.Meta.MatchBounds.Block.not_state_of_inert
#print axioms ObservationBoundary.Meta.MatchBounds.Block.not_state_of_inert
#check @ObservationBoundary.Meta.MatchBounds.locate_state_in_blocks
#print axioms ObservationBoundary.Meta.MatchBounds.locate_state_in_blocks
#check @ObservationBoundary.Meta.MatchBounds.nthZero
#print axioms ObservationBoundary.Meta.MatchBounds.nthZero
#check @ObservationBoundary.Meta.MatchBounds.nthZero_append_cons
#print axioms ObservationBoundary.Meta.MatchBounds.nthZero_append_cons
#check @ObservationBoundary.Meta.MatchBounds.nthZero_append_cons_congr
#print axioms ObservationBoundary.Meta.MatchBounds.nthZero_append_cons_congr
#check @ObservationBoundary.Meta.MatchBounds.blockConfig
#print axioms ObservationBoundary.Meta.MatchBounds.blockConfig
#check @ObservationBoundary.Meta.MatchBounds.next_blockConfig_right
#print axioms ObservationBoundary.Meta.MatchBounds.next_blockConfig_right
#check @ObservationBoundary.Meta.MatchBounds.next_blockConfig_left
#print axioms ObservationBoundary.Meta.MatchBounds.next_blockConfig_left
#check @ObservationBoundary.Meta.MatchBounds.Block.Valid
#print axioms ObservationBoundary.Meta.MatchBounds.Block.Valid
#check @ObservationBoundary.Meta.MatchBounds.Block.Valid.wf
#print axioms ObservationBoundary.Meta.MatchBounds.Block.Valid.wf
#check @ObservationBoundary.Meta.MatchBounds.Block.Zero
#print axioms ObservationBoundary.Meta.MatchBounds.Block.Zero
#check @ObservationBoundary.Meta.MatchBounds.Block.Zero.valid
#print axioms ObservationBoundary.Meta.MatchBounds.Block.Zero.valid
#check @ObservationBoundary.Meta.MatchBounds.takeRightInert
#print axioms ObservationBoundary.Meta.MatchBounds.takeRightInert
#check @ObservationBoundary.Meta.MatchBounds.ValidKinds.tail
#print axioms ObservationBoundary.Meta.MatchBounds.ValidKinds.tail
#check @ObservationBoundary.Meta.MatchBounds.takeRightInert_spec
#print axioms ObservationBoundary.Meta.MatchBounds.takeRightInert_spec
#check @ObservationBoundary.Meta.MatchBounds.consStartSym
#print axioms ObservationBoundary.Meta.MatchBounds.consStartSym
#check @ObservationBoundary.Meta.MatchBounds.consStartSym_spec
#print axioms ObservationBoundary.Meta.MatchBounds.consStartSym_spec
#check @ObservationBoundary.Meta.MatchBounds.parseStart
#print axioms ObservationBoundary.Meta.MatchBounds.parseStart
#check @ObservationBoundary.Meta.MatchBounds.parseStart_spec
#print axioms ObservationBoundary.Meta.MatchBounds.parseStart_spec
#check @ObservationBoundary.Meta.MatchBounds.not_head_rightSym_after_active
#print axioms ObservationBoundary.Meta.MatchBounds.not_head_rightSym_after_active
#check @ObservationBoundary.Meta.MatchBounds.not_last_leftSym_before_active
#print axioms ObservationBoundary.Meta.MatchBounds.not_last_leftSym_before_active
#check @ObservationBoundary.Meta.MatchBounds.step_blocks
#print axioms ObservationBoundary.Meta.MatchBounds.step_blocks
#check @ObservationBoundary.Meta.MatchBounds.topBoundedBy_of_mortal
#print axioms ObservationBoundary.Meta.MatchBounds.topBoundedBy_of_mortal
#check @ObservationBoundary.Meta.MatchBounds.topBounded_of_mortal
#print axioms ObservationBoundary.Meta.MatchBounds.topBounded_of_mortal
#check @ObservationBoundary.Meta.MatchBounds.mirrorUnion
#print axioms ObservationBoundary.Meta.MatchBounds.mirrorUnion
#check @ObservationBoundary.Meta.MatchBounds.lookup_mirrorUnion_even
#print axioms ObservationBoundary.Meta.MatchBounds.lookup_mirrorUnion_even
#check @ObservationBoundary.Meta.MatchBounds.lookup_mirrorUnion_odd
#print axioms ObservationBoundary.Meta.MatchBounds.lookup_mirrorUnion_odd
#check @ObservationBoundary.Meta.MatchBounds.evenConfig
#print axioms ObservationBoundary.Meta.MatchBounds.evenConfig
#check @ObservationBoundary.Meta.MatchBounds.oddConfig
#print axioms ObservationBoundary.Meta.MatchBounds.oddConfig
#check @ObservationBoundary.Meta.MatchBounds.evenConfig_injective
#print axioms ObservationBoundary.Meta.MatchBounds.evenConfig_injective
#check @ObservationBoundary.Meta.MatchBounds.oddConfig_injective
#print axioms ObservationBoundary.Meta.MatchBounds.oddConfig_injective
#check @ObservationBoundary.Meta.MatchBounds.next_evenConfig
#print axioms ObservationBoundary.Meta.MatchBounds.next_evenConfig
#check @ObservationBoundary.Meta.MatchBounds.next_oddConfig
#print axioms ObservationBoundary.Meta.MatchBounds.next_oddConfig
#check @ObservationBoundary.Meta.MatchBounds.mirrorUnion_step_parity
#print axioms ObservationBoundary.Meta.MatchBounds.mirrorUnion_step_parity
#check @ObservationBoundary.Meta.MatchBounds.mirrorUnion_mortal_iff
#print axioms ObservationBoundary.Meta.MatchBounds.mirrorUnion_mortal_iff
#check @ObservationBoundary.Meta.MatchBounds.pos_le_succ_of_next
#print axioms ObservationBoundary.Meta.MatchBounds.pos_le_succ_of_next
#check @ObservationBoundary.Meta.MatchBounds.pos_add_le_of_run
#print axioms ObservationBoundary.Meta.MatchBounds.pos_add_le_of_run
#check @ObservationBoundary.Meta.MatchBounds.lastLe
#print axioms ObservationBoundary.Meta.MatchBounds.lastLe
#check @ObservationBoundary.Meta.MatchBounds.lastLe_spec
#print axioms ObservationBoundary.Meta.MatchBounds.lastLe_spec
#check @ObservationBoundary.Meta.MatchBounds.exists_nonleft_run
#print axioms ObservationBoundary.Meta.MatchBounds.exists_nonleft_run
#check @ObservationBoundary.Meta.MatchBounds.range_succ_cons
#print axioms ObservationBoundary.Meta.MatchBounds.range_succ_cons
#check @ObservationBoundary.Meta.MatchBounds.map_fst_eq_cons
#print axioms ObservationBoundary.Meta.MatchBounds.map_fst_eq_cons
#check @ObservationBoundary.Meta.MatchBounds.map_fst_eq_snoc
#print axioms ObservationBoundary.Meta.MatchBounds.map_fst_eq_snoc
#check @ObservationBoundary.Meta.MatchBounds.cellWeight
#print axioms ObservationBoundary.Meta.MatchBounds.cellWeight
#check @ObservationBoundary.Meta.MatchBounds.topWeight
#print axioms ObservationBoundary.Meta.MatchBounds.topWeight
#check @ObservationBoundary.Meta.MatchBounds.topWeight_nil
#print axioms ObservationBoundary.Meta.MatchBounds.topWeight_nil
#check @ObservationBoundary.Meta.MatchBounds.topWeight_cons
#print axioms ObservationBoundary.Meta.MatchBounds.topWeight_cons
#check @ObservationBoundary.Meta.MatchBounds.topWeight_append
#print axioms ObservationBoundary.Meta.MatchBounds.topWeight_append
#check @ObservationBoundary.Meta.MatchBounds.cellWeight_step
#print axioms ObservationBoundary.Meta.MatchBounds.cellWeight_step
#check @ObservationBoundary.Meta.MatchBounds.runStartWord
#print axioms ObservationBoundary.Meta.MatchBounds.runStartWord
#check @ObservationBoundary.Meta.MatchBounds.RunWord
#print axioms ObservationBoundary.Meta.MatchBounds.RunWord
#check @ObservationBoundary.Meta.MatchBounds.RunWord.pref
#print axioms ObservationBoundary.Meta.MatchBounds.RunWord.pref
#check @ObservationBoundary.Meta.MatchBounds.RunWord.init
#print axioms ObservationBoundary.Meta.MatchBounds.RunWord.init
#check @ObservationBoundary.Meta.MatchBounds.RunWord.step
#print axioms ObservationBoundary.Meta.MatchBounds.RunWord.step
#check @ObservationBoundary.Meta.MatchBounds.run_steps_le_four_pow
#print axioms ObservationBoundary.Meta.MatchBounds.run_steps_le_four_pow
#check @ObservationBoundary.Meta.MatchBounds.not_topBounded_mirrorUnion
#print axioms ObservationBoundary.Meta.MatchBounds.not_topBounded_mirrorUnion
#check @ObservationBoundary.Meta.MatchBounds.primrec_list₂
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_list₂
#check @ObservationBoundary.Meta.MatchBounds.primrec_list₃
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_list₃
#check @ObservationBoundary.Meta.MatchBounds.primrec_stSym
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_stSym
#check @ObservationBoundary.Meta.MatchBounds.primrec_leftSym
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_leftSym
#check @ObservationBoundary.Meta.MatchBounds.primrec_rightSym
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_rightSym
#check @ObservationBoundary.Meta.MatchBounds.primrec_mirrorUnion
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_mirrorUnion
#check @ObservationBoundary.Meta.MatchBounds.primrec_letters
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_letters
#check @ObservationBoundary.Meta.MatchBounds.primrec_entryRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_entryRules
#check @ObservationBoundary.Meta.MatchBounds.lookup_decEq_eq
#print axioms ObservationBoundary.Meta.MatchBounds.lookup_decEq_eq
#check @ObservationBoundary.Meta.MatchBounds.primrec_machineRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_machineRules
#check @ObservationBoundary.Meta.MatchBounds.mirrorRules
#print axioms ObservationBoundary.Meta.MatchBounds.mirrorRules
#check @ObservationBoundary.Meta.MatchBounds.primrec_mirrorRules
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_mirrorRules
#check @ObservationBoundary.Meta.MatchBounds.mortal_iff_topBounded_mirrorRules
#print axioms ObservationBoundary.Meta.MatchBounds.mortal_iff_topBounded_mirrorRules
#check @ObservationBoundary.Meta.MatchBounds.not_computable_topBounded
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_topBounded
#check @ObservationBoundary.Meta.MatchBounds.Confluent
#print axioms ObservationBoundary.Meta.MatchBounds.Confluent
#check @ObservationBoundary.Meta.MatchBounds.NoOverlaps
#print axioms ObservationBoundary.Meta.MatchBounds.NoOverlaps
#check @ObservationBoundary.Meta.MatchBounds.FourWayDeterministic
#print axioms ObservationBoundary.Meta.MatchBounds.FourWayDeterministic
#check @ObservationBoundary.Meta.MatchBounds.pairsBefore
#print axioms ObservationBoundary.Meta.MatchBounds.pairsBefore
#check @ObservationBoundary.Meta.MatchBounds.pairsBefore_exchange
#print axioms ObservationBoundary.Meta.MatchBounds.pairsBefore_exchange
#check @ObservationBoundary.Meta.MatchBounds.terminates_of_exchange
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_of_exchange
#check @ObservationBoundary.Meta.MatchBounds.terminates_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_tileRules
#check @ObservationBoundary.Meta.MatchBounds.terminates_inverse_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_inverse_tileRules
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_two
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_two
#check @ObservationBoundary.Meta.MatchBounds.diamond_of_noOverlaps
#print axioms ObservationBoundary.Meta.MatchBounds.diamond_of_noOverlaps
#check @ObservationBoundary.Meta.MatchBounds.confluent_of_noOverlaps
#print axioms ObservationBoundary.Meta.MatchBounds.confluent_of_noOverlaps
#check @ObservationBoundary.Meta.MatchBounds.noOverlaps_of_pairs
#print axioms ObservationBoundary.Meta.MatchBounds.noOverlaps_of_pairs
#check @ObservationBoundary.Meta.MatchBounds.noOverlaps_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.noOverlaps_tileRules
#check @ObservationBoundary.Meta.MatchBounds.noOverlaps_inverse_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.noOverlaps_inverse_tileRules
#check @ObservationBoundary.Meta.MatchBounds.inverse_pairSystem
#print axioms ObservationBoundary.Meta.MatchBounds.inverse_pairSystem
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_noOverlaps
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_noOverlaps
#check @ObservationBoundary.Meta.MatchBounds.terminates_of_measure
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_of_measure
#check @ObservationBoundary.Meta.MatchBounds.inversions
#print axioms ObservationBoundary.Meta.MatchBounds.inversions
#check @ObservationBoundary.Meta.MatchBounds.inversions_append
#print axioms ObservationBoundary.Meta.MatchBounds.inversions_append
#check @ObservationBoundary.Meta.MatchBounds.inversions_exchange
#print axioms ObservationBoundary.Meta.MatchBounds.inversions_exchange
#check @ObservationBoundary.Meta.MatchBounds.letterSides
#print axioms ObservationBoundary.Meta.MatchBounds.letterSides
#check @ObservationBoundary.Meta.MatchBounds.terminates_tripleRules
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_tripleRules
#check @ObservationBoundary.Meta.MatchBounds.Step.mono
#print axioms ObservationBoundary.Meta.MatchBounds.Step.mono
#check @ObservationBoundary.Meta.MatchBounds.Step.exists_mstep
#print axioms ObservationBoundary.Meta.MatchBounds.Step.exists_mstep
#check @ObservationBoundary.Meta.MatchBounds.MStep.word_step
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.word_step
#check @ObservationBoundary.Meta.MatchBounds.terminates_codeRule
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_codeRule
#check @ObservationBoundary.Meta.MatchBounds.terminates_codedTileRules
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_codedTileRules
#check @ObservationBoundary.Meta.MatchBounds.undecidableOn_univ_iff
#print axioms ObservationBoundary.Meta.MatchBounds.undecidableOn_univ_iff
#check @ObservationBoundary.Meta.MatchBounds.undecidableOn_of_tiles
#print axioms ObservationBoundary.Meta.MatchBounds.undecidableOn_of_tiles
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_three
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_three
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_bool
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_undecidableOn_bool
#check @ObservationBoundary.Meta.MatchBounds.rePred_exists_nat
#print axioms ObservationBoundary.Meta.MatchBounds.rePred_exists_nat
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_complete
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_complete
#check @ObservationBoundary.Meta.MatchBounds.no_computable_bound
#print axioms ObservationBoundary.Meta.MatchBounds.no_computable_bound
#check @ObservationBoundary.Meta.MatchBounds.left_ne_nil_of_mem_asLists
#print axioms ObservationBoundary.Meta.MatchBounds.left_ne_nil_of_mem_asLists
#check @ObservationBoundary.Meta.MatchBounds.barrier_cycles_lists
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_cycles_lists
#check @ObservationBoundary.Meta.MatchBounds.barrier_linear_lists
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_linear_lists
#check @ObservationBoundary.Meta.MatchBounds.changeBounded_inverse_iff
#print axioms ObservationBoundary.Meta.MatchBounds.changeBounded_inverse_iff
#check @ObservationBoundary.Meta.MatchBounds.tiles_equivalences
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_equivalences
#check @ObservationBoundary.Meta.MatchBounds.RowEdge
#print axioms ObservationBoundary.Meta.MatchBounds.RowEdge
#check @ObservationBoundary.Meta.MatchBounds.rowLevel
#print axioms ObservationBoundary.Meta.MatchBounds.rowLevel
#check @ObservationBoundary.Meta.MatchBounds.rowLevel_le
#print axioms ObservationBoundary.Meta.MatchBounds.rowLevel_le
#check @ObservationBoundary.Meta.MatchBounds.rowLevel_lt
#print axioms ObservationBoundary.Meta.MatchBounds.rowLevel_lt
#check @ObservationBoundary.Meta.MatchBounds.Carry
#print axioms ObservationBoundary.Meta.MatchBounds.Carry
#check @ObservationBoundary.Meta.MatchBounds.Carry.trans
#print axioms ObservationBoundary.Meta.MatchBounds.Carry.trans
#check @ObservationBoundary.Meta.MatchBounds.carry_tile
#print axioms ObservationBoundary.Meta.MatchBounds.carry_tile
#check @ObservationBoundary.Meta.MatchBounds.exists_carry
#print axioms ObservationBoundary.Meta.MatchBounds.exists_carry
#check @ObservationBoundary.Meta.MatchBounds.topBounded_tileRule_iff
#print axioms ObservationBoundary.Meta.MatchBounds.topBounded_tileRule_iff
#check @ObservationBoundary.Meta.MatchBounds.ruleLetters
#print axioms ObservationBoundary.Meta.MatchBounds.ruleLetters
#check @ObservationBoundary.Meta.MatchBounds.nextLetters
#print axioms ObservationBoundary.Meta.MatchBounds.nextLetters
#check @ObservationBoundary.Meta.MatchBounds.roundLetters
#print axioms ObservationBoundary.Meta.MatchBounds.roundLetters
#check @ObservationBoundary.Meta.MatchBounds.mem_nextLetters
#print axioms ObservationBoundary.Meta.MatchBounds.mem_nextLetters
#check @ObservationBoundary.Meta.MatchBounds.roundLetters_succ
#print axioms ObservationBoundary.Meta.MatchBounds.roundLetters_succ
#check @ObservationBoundary.Meta.MatchBounds.left_mem_ruleLetters
#print axioms ObservationBoundary.Meta.MatchBounds.left_mem_ruleLetters
#check @ObservationBoundary.Meta.MatchBounds.right_mem_ruleLetters
#print axioms ObservationBoundary.Meta.MatchBounds.right_mem_ruleLetters
#check @ObservationBoundary.Meta.MatchBounds.mem_roundLetters_of_level
#print axioms ObservationBoundary.Meta.MatchBounds.mem_roundLetters_of_level
#check @ObservationBoundary.Meta.MatchBounds.ownSystem
#print axioms ObservationBoundary.Meta.MatchBounds.ownSystem
#check @ObservationBoundary.Meta.MatchBounds.mem_level_of_roundLetters
#print axioms ObservationBoundary.Meta.MatchBounds.mem_level_of_roundLetters
#check @ObservationBoundary.Meta.MatchBounds.primrec_forall_mem
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_forall_mem
#check @ObservationBoundary.Meta.MatchBounds.primrec_ruleLetters
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_ruleLetters
#check @ObservationBoundary.Meta.MatchBounds.primrec_nextLetters
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_nextLetters
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_decidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_decidableOn
#check @ObservationBoundary.Meta.MatchBounds.Certifies
#print axioms ObservationBoundary.Meta.MatchBounds.Certifies
#check @ObservationBoundary.Meta.MatchBounds.forall₂_append_split
#print axioms ObservationBoundary.Meta.MatchBounds.forall₂_append_split
#check @ObservationBoundary.Meta.MatchBounds.forall₂_exists_left
#print axioms ObservationBoundary.Meta.MatchBounds.forall₂_exists_left
#check @ObservationBoundary.Meta.MatchBounds.Certifies.above
#print axioms ObservationBoundary.Meta.MatchBounds.Certifies.above
#check @ObservationBoundary.Meta.MatchBounds.Certifies.map_values
#print axioms ObservationBoundary.Meta.MatchBounds.Certifies.map_values
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_certifies
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_certifies
#check @ObservationBoundary.Meta.MatchBounds.certifies_of_steps
#print axioms ObservationBoundary.Meta.MatchBounds.certifies_of_steps
#check @ObservationBoundary.Meta.MatchBounds.exists_least_value
#print axioms ObservationBoundary.Meta.MatchBounds.exists_least_value
#check @ObservationBoundary.Meta.MatchBounds.exists_certifies_iff
#print axioms ObservationBoundary.Meta.MatchBounds.exists_certifies_iff
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_iff_certified
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_iff_certified
#check @ObservationBoundary.Meta.MatchBounds.sum_pow_lt
#print axioms ObservationBoundary.Meta.MatchBounds.sum_pow_lt
#check @ObservationBoundary.Meta.MatchBounds.derives_le_of_certifies
#print axioms ObservationBoundary.Meta.MatchBounds.derives_le_of_certifies
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_topBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_topBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_changeBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.matchBoundedBy_of_changeBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.certified_undecidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.certified_undecidableOn
#check @ObservationBoundary.Meta.MatchBounds.changeBoundedBy_of_matchBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.changeBoundedBy_of_matchBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.exists_halting_index
#print axioms ObservationBoundary.Meta.MatchBounds.exists_halting_index
#check @ObservationBoundary.Meta.MatchBounds.exists_halting_family
#print axioms ObservationBoundary.Meta.MatchBounds.exists_halting_family
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_record
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_record
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_merged
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_merged
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_undecidable_by_observation
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_undecidable_by_observation
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_random_tests
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_random_tests
#check @ObservationBoundary.Meta.MatchBounds.primrec_list_subset
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_list_subset
#check @ObservationBoundary.Meta.MatchBounds.sameMembers
#print axioms ObservationBoundary.Meta.MatchBounds.sameMembers
#check @ObservationBoundary.Meta.MatchBounds.sameMembers_iff
#print axioms ObservationBoundary.Meta.MatchBounds.sameMembers_iff
#check @ObservationBoundary.Meta.MatchBounds.primrec_sameMembers
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_sameMembers
#check @ObservationBoundary.Meta.MatchBounds.avoid_rule_sets
#print axioms ObservationBoundary.Meta.MatchBounds.avoid_rule_sets
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_record_sets
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_record_sets
#check @ObservationBoundary.Meta.MatchBounds.sum_min_diagonals
#print axioms ObservationBoundary.Meta.MatchBounds.sum_min_diagonals
#check @ObservationBoundary.Meta.MatchBounds.card_diagonal_le
#print axioms ObservationBoundary.Meta.MatchBounds.card_diagonal_le
#check @ObservationBoundary.Meta.MatchBounds.derives_le_sharp
#print axioms ObservationBoundary.Meta.MatchBounds.derives_le_sharp
#check @ObservationBoundary.Meta.MatchBounds.exists_derives_sharp
#print axioms ObservationBoundary.Meta.MatchBounds.exists_derives_sharp
#check @ObservationBoundary.Meta.MatchBounds.rectangle
#print axioms ObservationBoundary.Meta.MatchBounds.rectangle
#check @ObservationBoundary.Meta.MatchBounds.tiles_rectangle_of_corners
#print axioms ObservationBoundary.Meta.MatchBounds.tiles_rectangle_of_corners
#check @ObservationBoundary.Meta.MatchBounds.exists_edges_rectangle
#print axioms ObservationBoundary.Meta.MatchBounds.exists_edges_rectangle
#check @ObservationBoundary.Meta.MatchBounds.fill_rectangle
#print axioms ObservationBoundary.Meta.MatchBounds.fill_rectangle
#check @ObservationBoundary.Meta.MatchBounds.Carries.south_or_east
#print axioms ObservationBoundary.Meta.MatchBounds.Carries.south_or_east
#check @ObservationBoundary.Meta.MatchBounds.changeBoundedBy_pred_iff
#print axioms ObservationBoundary.Meta.MatchBounds.changeBoundedBy_pred_iff
#check @ObservationBoundary.Meta.MatchBounds.not_isRegular_reachable_alternating
#print axioms ObservationBoundary.Meta.MatchBounds.not_isRegular_reachable_alternating
#check @ObservationBoundary.Meta.MatchBounds.reachable_alternating_regular_iff
#print axioms ObservationBoundary.Meta.MatchBounds.reachable_alternating_regular_iff
#check @ObservationBoundary.Meta.MatchBounds.isLeast_splitRule
#print axioms ObservationBoundary.Meta.MatchBounds.isLeast_splitRule
#check @ObservationBoundary.Meta.MatchBounds.level_eq_empty_of_matchBoundedBy
#print axioms ObservationBoundary.Meta.MatchBounds.level_eq_empty_of_matchBoundedBy
#check @ObservationBoundary.Meta.MatchBounds.isLeast_rounds
#print axioms ObservationBoundary.Meta.MatchBounds.isLeast_rounds
#check @ObservationBoundary.Meta.MatchBounds.step_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.step_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.terminates_extendPairs
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_extendPairs
#check @ObservationBoundary.Meta.MatchBounds.terminates_pairSystem_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.terminates_pairSystem_tileRules
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_rfc_undecidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_rfc_undecidableOn
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_marked_undecidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_marked_undecidableOn
#check @ObservationBoundary.Meta.MatchBounds.MStep.raise
#print axioms ObservationBoundary.Meta.MatchBounds.MStep.raise
#check @ObservationBoundary.Meta.MatchBounds.reach_ones
#print axioms ObservationBoundary.Meta.MatchBounds.reach_ones
#check @ObservationBoundary.Meta.MatchBounds.succ_le_of_new_rules
#print axioms ObservationBoundary.Meta.MatchBounds.succ_le_of_new_rules
#check @ObservationBoundary.Meta.MatchBounds.isLeast_extended
#print axioms ObservationBoundary.Meta.MatchBounds.isLeast_extended
#check @ObservationBoundary.Meta.MatchBounds.RFC.notMem_extended
#print axioms ObservationBoundary.Meta.MatchBounds.RFC.notMem_extended
#check @ObservationBoundary.Meta.MatchBounds.extended_le_of_notMem
#print axioms ObservationBoundary.Meta.MatchBounds.extended_le_of_notMem
#check @ObservationBoundary.Meta.MatchBounds.isLeast_extended_rfc
#print axioms ObservationBoundary.Meta.MatchBounds.isLeast_extended_rfc
#check @ObservationBoundary.Meta.MatchBounds.isLeast_extended_marked
#print axioms ObservationBoundary.Meta.MatchBounds.isLeast_extended_marked
#check @ObservationBoundary.Meta.MatchBounds.exists_derives_tileRules
#print axioms ObservationBoundary.Meta.MatchBounds.exists_derives_tileRules
#check @ObservationBoundary.Meta.MatchBounds.barrier_subquadratic_lists
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_subquadratic_lists
#check @ObservationBoundary.Meta.MatchBounds.barrier_littleO_lists
#print axioms ObservationBoundary.Meta.MatchBounds.barrier_littleO_lists
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_complete_pairs
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_complete_pairs
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_complete_triples
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_complete_triples
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_complete_bool
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_complete_bool
#check @ObservationBoundary.Meta.MatchBounds.no_computable_bound_of_system
#print axioms ObservationBoundary.Meta.MatchBounds.no_computable_bound_of_system
#check @ObservationBoundary.Meta.MatchBounds.exists_late_bounds
#print axioms ObservationBoundary.Meta.MatchBounds.exists_late_bounds
#check @ObservationBoundary.Meta.MatchBounds.exists_filled
#print axioms ObservationBoundary.Meta.MatchBounds.exists_filled
#check @ObservationBoundary.Meta.MatchBounds.eventually_no_computable_bound
#print axioms ObservationBoundary.Meta.MatchBounds.eventually_no_computable_bound
#check @ObservationBoundary.Meta.MatchBounds.Follows
#print axioms ObservationBoundary.Meta.MatchBounds.Follows
#check @ObservationBoundary.Meta.MatchBounds.Certifies.follows
#print axioms ObservationBoundary.Meta.MatchBounds.Certifies.follows
#check @ObservationBoundary.Meta.MatchBounds.derives_le_of_follows
#print axioms ObservationBoundary.Meta.MatchBounds.derives_le_of_follows
#check @ObservationBoundary.Meta.MatchBounds.follows_not_matchBounded
#print axioms ObservationBoundary.Meta.MatchBounds.follows_not_matchBounded
#check @ObservationBoundary.Meta.MatchBounds.not_computable_follows
#print axioms ObservationBoundary.Meta.MatchBounds.not_computable_follows
#check @ObservationBoundary.Meta.MatchBounds.no_separation_on_terminating
#print axioms ObservationBoundary.Meta.MatchBounds.no_separation_on_terminating
#check @ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_undecidableOn
#print axioms ObservationBoundary.Meta.MatchBounds.terminatesOnCycles_undecidableOn
#check @ObservationBoundary.Meta.MatchBounds.length_codedTileRules
#print axioms ObservationBoundary.Meta.MatchBounds.length_codedTileRules
#check @ObservationBoundary.Meta.MatchBounds.primrec_lengthPreserving
#print axioms ObservationBoundary.Meta.MatchBounds.primrec_lengthPreserving
#check @ObservationBoundary.Meta.MatchBounds.matchBounded_complete_bool_length
#print axioms ObservationBoundary.Meta.MatchBounds.matchBounded_complete_bool_length
#check @ObservationBoundary.Meta.MatchBounds.RaisedFrom
#print axioms ObservationBoundary.Meta.MatchBounds.RaisedFrom
#check @ObservationBoundary.Meta.MatchBounds.Lifted
#print axioms ObservationBoundary.Meta.MatchBounds.Lifted
#check @ObservationBoundary.Meta.MatchBounds.Lifted.letters
#print axioms ObservationBoundary.Meta.MatchBounds.Lifted.letters
#check @ObservationBoundary.Meta.MatchBounds.Lifted.step
#print axioms ObservationBoundary.Meta.MatchBounds.Lifted.step
#check @ObservationBoundary.Meta.MatchBounds.not_matchBounded_of_witness
#print axioms ObservationBoundary.Meta.MatchBounds.not_matchBounded_of_witness
#check @ObservationBoundary.Meta.MatchBounds.LowStep
#print axioms ObservationBoundary.Meta.MatchBounds.LowStep
#check @ObservationBoundary.Meta.MatchBounds.low_context
#print axioms ObservationBoundary.Meta.MatchBounds.low_context
#check @ObservationBoundary.Meta.MatchBounds.walk
#print axioms ObservationBoundary.Meta.MatchBounds.walk
#check @ObservationBoundary.Meta.MatchBounds.walk_append
#print axioms ObservationBoundary.Meta.MatchBounds.walk_append
#check @ObservationBoundary.Meta.MatchBounds.low_cell
#print axioms ObservationBoundary.Meta.MatchBounds.low_cell
#check @ObservationBoundary.Meta.MatchBounds.low_sweep
#print axioms ObservationBoundary.Meta.MatchBounds.low_sweep
#check @ObservationBoundary.Meta.MatchBounds.pathWords
#print axioms ObservationBoundary.Meta.MatchBounds.pathWords
#check @ObservationBoundary.Meta.MatchBounds.pathWords_witness
#print axioms ObservationBoundary.Meta.MatchBounds.pathWords_witness
#check @ObservationBoundary.Meta.MatchBounds.exists_witness_of_tiles
#print axioms ObservationBoundary.Meta.MatchBounds.exists_witness_of_tiles
#check @ObservationBoundary.Meta.MatchBounds.rePred_or
#print axioms ObservationBoundary.Meta.MatchBounds.rePred_or
#check @ObservationBoundary.Meta.MatchBounds.not_rePred_without_witness
#print axioms ObservationBoundary.Meta.MatchBounds.not_rePred_without_witness
#check @ObservationBoundary.Meta.MatchBounds.exists_without_witness
#print axioms ObservationBoundary.Meta.MatchBounds.exists_without_witness
#check @ObservationBoundary.Meta.MatchBounds.eq_of_periodic
#print axioms ObservationBoundary.Meta.MatchBounds.eq_of_periodic
#check @ObservationBoundary.Meta.MatchBounds.walk_eq_of_periodic
#print axioms ObservationBoundary.Meta.MatchBounds.walk_eq_of_periodic
#check @ObservationBoundary.Meta.MatchBounds.pathAutomaton
#print axioms ObservationBoundary.Meta.MatchBounds.pathAutomaton
#check @ObservationBoundary.Meta.MatchBounds.pathAutomaton_evalFrom
#print axioms ObservationBoundary.Meta.MatchBounds.pathAutomaton_evalFrom
#check @ObservationBoundary.Meta.MatchBounds.isRegular_pathWords
#print axioms ObservationBoundary.Meta.MatchBounds.isRegular_pathWords
#check @ObservationBoundary.Meta.MatchBounds.exists_regular_witness_of_periodic
#print axioms ObservationBoundary.Meta.MatchBounds.exists_regular_witness_of_periodic
#print axioms ObservationBoundary.Meta.MatrixTermination.Problem28.hard_color
#print axioms ObservationBoundary.Meta.MatrixTermination.Problem28.avoid_finite

/-! The main results, restated with their full types. -/

section Restated
open Relation ObservationBoundary.Meta.MatchBounds

variable {V H : Type*} {W : Set (Tile V H)}

example (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) => ∃ c, ∀ (w : List ℕ) (v : List (ℕ × ℕ)),
      ReflTransGen (MStep (listSystem R)) (w.map fun a => (a, 0)) v → ∀ a ∈ v, a.2 ≤ c :=
  not_computable_matchBounded berger

example (berger : ¬ ComputablePred TilesPlane) :
    ¬ ∃ f : List ((ℕ × ℕ) × (ℕ × ℕ)) →. Bool, Partrec f ∧
      ∀ R, Terminates (pairSystem R) → ∃ b ∈ f R, (b = true ↔ MatchBounded (pairSystem R)) :=
  matchBounded_undecidableOn_two berger

example (berger : ¬ ComputablePred TilesPlane) :
    ¬ ∃ f : List (Bool × ℕ × ℕ × ℕ) →. Bool, Partrec f ∧
      ∀ R, Terminates (tripleSystem R) → ∃ b ∈ f R, (b = true ↔ MatchBounded (tripleSystem R)) :=
  matchBounded_undecidableOn_three berger

example (c : ℕ) : MatchBoundedBy (TileRule W) c ↔ ¬ Tiles W {p | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ -p.1 - p.2 < (c + 1 : ℕ)} :=
  matchBoundedBy_iff W c

example (hW : W.Finite) : MatchBounded (TileRule W) ↔ ¬ Tiles W Set.univ := matchBounded_iff hW

example (gk : InseparablePeriodic) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → TerminatesOnCycles (listSystem R)) : ¬ ComputablePred C :=
  barrier_cycles_lists gk C h1 h2

example (berger : ¬ ComputablePred TilesPlane) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → ∃ c : ℕ, ∀ (k : ℕ) (w v : List ℕ), Derives (listSystem R) k w v → k ≤ c * w.length) :
    ¬ ComputablePred C :=
  barrier_linear_lists berger C h1 h2

example {w : List (V ⊕ H)} {v : HWord (V ⊕ H)} (h : ReflTransGen (MStep (TileRule W)) (start w) v) :
    ∃ (F : ℤ → ℤ → Option (Tile V H)) (g : ℤ → ℤ → ℕ), Record W w (v.map Prod.fst) F ∧
      (∀ i j, F i j = none → g i j = 0) ∧
      (∀ i j, F i j ≠ none → g i j = 1 + min (g i (j - 1)) (g (i - 1) j)) ∧
      (∀ i j m, m ≤ g i j ↔ Filled F i j m) ∧ HeightsOf g 0 0 v :=
  exists_heights h

example {k : ℕ} {w v : List (V ⊕ H)} (h : Derives (TileRule W) k w v) : k ≤ w.length ^ 2 / 4 :=
  derives_le_quarter h

example (hW : ∀ s, Tiles W (square s)) (n : ℕ) :
    ∃ w v : List (V ⊕ H), w.length = n ∧ Derives (TileRule W) (n ^ 2 / 4) w v :=
  exists_derives_quarter hW n

example {s : ℕ} (hs : ¬ Tiles W (square (s + 1))) {k : ℕ} {w v : List (V ⊕ H)}
    (h : Derives (TileRule W) k w v) : k ≤ s * (w.length - 1) :=
  derives_le_linear hs h

example (hW : W.Finite) (known : MatchBounded (TileRule W) → PreservesRegular (TileRule W)) :
    [¬ Tiles W Set.univ, MatchBounded (TileRule W), ChangeBounded (TileRule W),
      MatchBounded (inverse (TileRule W)), ChangeBounded (inverse (TileRule W)),
      ∃ C : ℕ, ∀ (k : ℕ) (w v : List (V ⊕ H)), Derives (TileRule W) k w v → k ≤ C * w.length,
      PreservesRegular (TileRule W)].TFAE :=
  tiles_equivalences hW known

example (hW : W.Finite) : TerminatesOnCycles (TileRule W) ↔ ¬ TilesPeriodically W := terminatesOnCycles_iff hW

example (lukkarila : UndecidableOn FourWayDeterministic TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (Terminates (pairSystem R) ∧ Confluent (pairSystem R) ∧ NoOverlaps (pairSystem R)) ∧
          Terminates (inverse (pairSystem R)) ∧ Confluent (inverse (pairSystem R)) ∧
            NoOverlaps (inverse (pairSystem R)))
      (fun R => MatchBounded (pairSystem R)) :=
  matchBounded_undecidableOn_noOverlaps lukkarila

example {n : ℕ} {R : List (Fin n) → List (Fin n) → Prop} (hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ [])
    (c : ℕ) : MatchBoundedBy (CodeRule R) c ↔ MatchBoundedBy R c :=
  matchBoundedBy_codeRule hR c

example (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List (List Bool × List Bool) =>
        (∀ p ∈ R, p.1.length = p.2.length) ∧ Terminates fun l r => (l, r) ∈ R)
      (fun R => MatchBounded fun l r => (l, r) ∈ R) :=
  matchBounded_undecidableOn_bool berger

example {c : ℕ} (h : MatchBoundedBy (TileRule W) c) : MatchBoundedBy (SplitRule W) (2 * c) :=
  matchBoundedBy_splitRule h

example {c : ℕ} (h : MatchBoundedBy (SplitRule W) (2 * c + 1)) : MatchBoundedBy (TileRule W) c :=
  matchBoundedBy_of_splitRule h

example : ∃ Q : List (List ℕ × List ℕ) → Prop, ComputablePred Q ∧ ∀ R, (∀ p ∈ R, p.1 ≠ []) →
    ((∀ p ∈ R, p.1.length = 1) ∨ (∀ p ∈ R, p.2.length ≤ 1) ∨ ∃ a, ∀ p ∈ R, ∀ b ∈ p.1 ++ p.2, b = a) →
    (Q R ↔ MatchBounded (listSystem R)) :=
  matchBounded_decidableOn

example {α : Type*} (R : List α → List α → Prop) :
    MatchBoundedOn (Extended R) {w | RFC (Extended R) w} ↔ MatchBounded R :=
  matchBoundedOn_rfc_iff R

example {α : Type*} (R : List α → List α → Prop) :
    MatchBoundedOn (Marked (Extended R)) (markedStarts (Extended R)) ↔ MatchBounded R :=
  matchBoundedOn_marked_iff R

example (hW : W.Finite) :
    TopBounded (TileRule W) ↔ ¬ ∃ v : V, TransGen (fun a b => ∃ t ∈ W, t.west = a ∧ t.east = b) v v :=
  topBounded_tileRule_iff hW

example (hooper : ¬ ComputablePred Machine.Mortal) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) =>
      (∀ p ∈ R, p.1.length = p.2.length) ∧ TopBounded (listSystem R) :=
  not_computable_topBounded hooper

example (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (List ℕ × List ℕ) × ℕ => MatchBoundedBy (listSystem x.1) x.2) :
    REPred (fun R : List (List ℕ × List ℕ) => MatchBounded (listSystem R)) ∧
      ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (List ℕ × List ℕ) => MatchBounded (listSystem R) :=
  matchBounded_complete berger given

example (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), MatchBounded (pairSystem R) ∧
      ∀ c ≤ g R.length, ¬ MatchBoundedBy (pairSystem R) c :=
  no_computable_bound berger given hg

/-! Finite observers. -/

example {α : Type*} {R : List α → List α → Prop} (hR : ∀ l r, R l r → l ≠ []) (c : ℕ) :
    (∃ X : Set (List (α × Fin (c + 1))), (∀ w : List α, ∃ u ∈ X, u.map Prod.fst = w) ∧
      ∀ l r, R l r → ∀ x u y : List (α × Fin (c + 1)), x ++ u ++ y ∈ X → u.map Prod.fst = l →
        ∃ v : List (α × Fin (c + 1)), v.map Prod.fst = r ∧ x ++ v ++ y ∈ X ∧ ∀ b ∈ v, ∃ a ∈ u, a.2 < b.2) ↔
      MatchBoundedBy R c :=
  ⟨fun ⟨X, h1, h2⟩ => (exists_certifies_iff hR c).1 ⟨X, h1, h2⟩,
    fun h => let ⟨X, hX⟩ := (exists_certifies_iff hR c).2 h; ⟨X, hX.1, hX.2⟩⟩

example {α : Type*} {R : List α → List α → Prop} {c : ℕ} {X : Set (List (α × Fin (c + 1)))} (h : Certifies R X)
    {w : List α} {v : List (α × ℕ)} (hv : ReflTransGen (MStep R) (w.map fun a => (a, 0)) v) :
    ∃ u ∈ X, List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 ≤ (b.2 : ℕ)) v u :=
  h.above hv

example {α Q : Type*} [Preorder Q] [Finite Q] {R : List α → List α → Prop} {X : Set (List (α × Q))}
    (h : Certifies R X) : MatchBoundedBy R (Nat.card Q - 1) :=
  matchBoundedBy_of_certifies h

example {α : Type*} {R : List α → List α → Prop} (len : ∀ l r, R l r → l.length = r.length) {c : ℕ}
    (h : ChangeBoundedBy R c) : MatchBoundedBy R c :=
  matchBoundedBy_of_changeBoundedBy len h

example {α : Type*} {R : List α → List α → Prop} {c : ℕ} (h : TopBoundedBy R c) : MatchBoundedBy R c :=
  matchBoundedBy_of_topBoundedBy h

example {α : Type*} {R : List α → List α → Prop} {c g : ℕ} (hg : ∀ l r, R l r → r.length < g)
    {X : Set (List (α × Fin (c + 1)))} (h : Follows R X) (hR : ∀ l r, R l r → l ≠ []) {k : ℕ} {w v : List α}
    (d : Derives R k w v) : k ≤ g ^ c * w.length :=
  derives_le_of_follows hg h hR d

example (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) =>
      (∀ p ∈ R, p.1 ≠ []) ∧ ∃ (c : ℕ) (X : Set (List (ℕ × Fin (c + 1)))), Follows (listSystem R) X :=
  not_computable_follows berger

example (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L) {Y : Type} [Primcodable Y] [Finite Y]
    (q : List (List ℕ × List ℕ) → Y) (hq : Computable q) :
    ∃ y, ∀ (F : List (List (List ℕ × List ℕ))) (S : ℕ → Prop), REPred S →
      ∃ v : ℕ → List (List ℕ × List ℕ), Computable v ∧ ∀ n, q (v n) = y ∧ v n ∉ F ∧
        (∀ p ∈ v n, p.1.length = 2 ∧ p.2.length = 2) ∧ Terminates (listSystem (v n)) ∧
        (MatchBounded (listSystem (v n)) ↔ S n) :=
  matchBounded_record berger q hq

example (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L) {k : ℕ}
    (p : List (List ℕ × List ℕ) → Fin k → ℝ) (range : ∀ R i, 0 ≤ p R i ∧ p R i ≤ 1)
    (approx : List (List ℕ × List ℕ) → ℕ → Fin k → ℕ)
    (computable : Computable fun x : (List (List ℕ × List ℕ) × ℕ) × Fin k => approx x.1.1 x.1.2 x.2)
    (close : ∀ R m i, |p R i * m - approx R m i| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ R R', (∀ q ∈ R, q.1.length = 2 ∧ q.2.length = 2) ∧ (∀ q ∈ R', q.1.length = 2 ∧ q.2.length = 2) ∧
      Terminates (listSystem R) ∧ Terminates (listSystem R') ∧ MatchBounded (listSystem R) ∧
      ¬ MatchBounded (listSystem R') ∧ ∀ i, |p R i - p R' i| < η :=
  matchBounded_random_tests berger p range approx computable close hη

/-! Exact bounds. -/

example (berger : ¬ ComputablePred TilesPlane) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (w v : List ℕ), w.length = n →
      Derives (listSystem R) k w v → (k : ℝ) ≤ ε * n ^ 2) : ¬ ComputablePred C :=
  barrier_littleO_lists berger C h1 h2

example {s : ℕ} (hs : ¬ Tiles W (square (s + 1))) {k : ℕ} {w v : List (V ⊕ H)} (hw : 2 * s ≤ w.length)
    (h : Derives (TileRule W) k w v) : k ≤ s * (w.length - s) :=
  derives_le_sharp hs hw h

example (s : ℕ) : ∃ W : Set (Tile ℕ ℕ), W.Finite ∧ ¬ Tiles W (square (s + 1)) ∧ ∀ n, 2 * s ≤ n →
    ∃ w v : List (ℕ ⊕ ℕ), w.length = n ∧ Derives (TileRule W) (s * (n - s)) w v :=
  exists_derives_sharp s

example {s : ℕ} (hs : 1 ≤ s) (h : ¬ Tiles W (square (s + 1))) :
    ChangeBoundedBy (TileRule W) (2 * s - 1) ↔
      ¬ Tiles W {p | 0 ≤ p.1 ∧ p.1 < (s : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < ((s + 1 : ℕ) : ℤ)} ∧
        ¬ Tiles W {p | 0 ≤ p.1 ∧ p.1 < ((s + 1 : ℕ) : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (s : ℤ)} :=
  changeBoundedBy_pred_iff hs h

example {c : ℕ} (h : IsLeast {b | MatchBoundedBy (TileRule W) b} c) :
    IsLeast {b | MatchBoundedBy (SplitRule W) b} (2 * c) :=
  isLeast_splitRule h

example {α : Type*} [Nonempty α] {R : List α → List α → Prop} {c : ℕ} (h : IsLeast {b | MatchBoundedBy R b} c) :
    IsLeast {b | MatchBoundedBy (Extended R) b} (c + 1) :=
  isLeast_extended h

/-! The size of bounds and sets of raised words. -/

example (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hg : Computable g) :
    ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), MatchBounded (pairSystem R) ∧ ¬ MatchBoundedBy (pairSystem R) (g R) :=
  no_computable_bound_of_system berger given hg

example (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ N₀, ∀ N ≥ N₀, ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), R.Nodup ∧ R.length = N ∧ MatchBounded (pairSystem R) ∧
      ¬ MatchBoundedBy (pairSystem R) (g N) :=
  eventually_no_computable_bound berger given hg

example (h : Tiles W Set.univ) : ∃ L : Set (List (V ⊕ H)), L.Nonempty ∧ [] ∉ L ∧
    ∀ y ∈ L, ∃ x ∈ L, RaisedFrom (TileRule W) 2 x y :=
  exists_witness_of_tiles h

example (h : TilesPeriodically W) : ∃ L : Language (V ⊕ H), L.IsRegular ∧ (∃ w, w ∈ L) ∧ [] ∉ L ∧
    ∀ y ∈ L, ∃ x ∈ L, RaisedFrom (TileRule W) 2 x y :=
  exists_regular_witness_of_periodic h

/-! The closing statements on terminating systems and on length-preserving systems. -/

example (gk : InseparablePeriodic) :
    ¬ ∃ f : List ((ℕ × ℕ) × (ℕ × ℕ)) →. Bool, Partrec f ∧
      ∀ R, Terminates (pairSystem R) → ∃ b ∈ f R,
        (MatchBounded (pairSystem R) → b = true) ∧ (¬ TerminatesOnCycles (pairSystem R) → b = false) :=
  no_separation_on_terminating gk

example (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (List Bool × List Bool) × ℕ =>
      MatchBoundedBy (fun l r => (l, r) ∈ x.1) x.2) :
    REPred (fun R : List (List Bool × List Bool) =>
      (∀ p ∈ R, p.1.length = p.2.length) ∧ MatchBounded fun l r => (l, r) ∈ R) ∧
    ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (List Bool × List Bool) =>
      (∀ q ∈ R, q.1.length = q.2.length) ∧ MatchBounded fun l r => (l, r) ∈ R :=
  matchBounded_complete_bool_length berger given

end Restated
