import ObservationBoundary.Meta.Methods.OrientationClosure.FreeOrdinalCalibration

/-! # FreeOrdinalCalibration reach and axiom check -/

#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_le_natRank
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_le_natRank
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_lt_omega_of_natRank
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_lt_omega_of_natRank
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_add_le_of_relPow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.rank_add_le_of_relPow
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.exists_rank_eq_of_le_rank
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.exists_rank_eq_of_le_rank
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.CtxRev
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.CtxRev
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxRev_isWellFounded
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxRev_isWellFounded
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_le_freeWeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_le_freeWeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_le_qw
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_le_qw
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_lt_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_lt_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_ctxHeight_of_relPow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_ctxHeight_of_relPow
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_two_pow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_two_pow
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_unbounded
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_unbounded
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctx_calibrated_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctx_calibrated_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_ctxHeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_ctxHeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_attains
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctxHeight_attains
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.range_ctxHeight_eq_range_natCast
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.range_ctxHeight_eq_range_natCast
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctx_height_exact_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.ctx_height_exact_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.CallRev
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.CallRev
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callRank_lt
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callRank_lt
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callRev_isWellFounded
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callRev_isWellFounded
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_le
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_le
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_lt_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_lt_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callChain
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callChain
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_callHeight_of_relPow
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.le_callHeight_of_relPow
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_unbounded
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_unbounded
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.call_calibrated_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.call_calibrated_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_callHeight
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_callHeight
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_attains
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.callHeight_attains
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.range_callHeight_eq_range_natCast
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.range_callHeight_eq_range_natCast
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.call_height_exact_omega
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.call_height_exact_omega
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.headRank
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.headRank
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeArgs
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeArgs
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.subEq
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.subEq
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.subGt
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.subGt
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.byPrec
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.byPrec
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.recArg
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.FreeMPO.recArg
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_recurZero
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_recurZero
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_recurSucc
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_recurSucc
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_orients_rootStep
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpo_orients_rootStep
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freePayloadOrd
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freePayloadOrd
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_eq_veblen
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_eq_veblen
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_limit
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_limit
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_fixed
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_fixed
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.one_lt_freeMpoOrd
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.one_lt_freeMpoOrd
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_succ
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_succ
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.pair_lt_freeMpoOrd_wrap
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.pair_lt_freeMpoOrd_wrap
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.triple_lt_freeMpoOrd_recur
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.triple_lt_freeMpoOrd_recur
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_arg_lt
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_arg_lt
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freePayloadOrd_lt
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freePayloadOrd_lt
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_of_byPrec
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_of_byPrec
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_strict_of_mpo
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_strict_of_mpo
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_isSuccLimit
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_isSuccLimit
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_fixed
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_fixed
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_lt_veblen_four
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_lt_veblen_four
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_veblen_four
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_lt_veblen_four
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.recurTower
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.recurTower
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iterate_le_freeMpoOrd_tower
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iterate_le_freeMpoOrd_tower
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_zero_eq_nfp
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.veblen_four_zero_eq_nfp
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_cofinal
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.freeMpoOrd_cofinal
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_freeMpoOrd
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.iSup_freeMpoOrd
#check @ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.mpo_calibration
#print axioms ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration.mpo_calibration

namespace OrientationClosureFreeOrdinalCalibrationReach

open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.FreeOrdinalCalibration
open scoped Ordinal

/-! The natural-number statements of the module before the generalization are instances of the
general statements. -/

example : (∀ t : FreeTerm Nat, ctxHeight t < ω) ∧ ∀ n : Nat, ∃ t : FreeTerm Nat, (n : Ordinal) ≤ ctxHeight t :=
  ctx_calibrated_omega

example : ⨆ t : FreeTerm Nat, ctxHeight t = ω :=
  iSup_ctxHeight

example : (∀ t : FreeTerm Nat, callHeight t < ω) ∧ ∀ n : Nat, ∃ t : FreeTerm Nat, (n : Ordinal) ≤ callHeight t :=
  call_calibrated_omega

/-! Check at natural-number variables, literally: every finite height is attained. -/

example : ∀ n : Nat, ∃ t : FreeTerm Nat, ctxHeight t = n :=
  ctxHeight_attains

example : ∀ n : Nat, ∃ t : FreeTerm Nat, callHeight t = n :=
  callHeight_attains

/-! Non-vacuity at other variable types: closed terms and a variable type in universe one. -/

example : ∀ n : Nat, ∃ t : FreeTerm Empty, ctxHeight t = n :=
  ctxHeight_attains

example : ∀ n : Nat, ∃ t : FreeTerm (ULift.{1} Bool), callHeight t = n :=
  callHeight_attains

example : ⨆ t : FreeTerm (ULift.{1} Bool), ctxHeight t = ω :=
  iSup_ctxHeight

example : (3 : Ordinal) ∈ Set.range (ctxHeight (ν := Bool)) := by
  rw [range_ctxHeight_eq_range_natCast]
  exact ⟨3, by norm_num⟩

end OrientationClosureFreeOrdinalCalibrationReach
