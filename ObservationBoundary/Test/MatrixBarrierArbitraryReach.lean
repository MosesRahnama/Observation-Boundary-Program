import ObservationBoundary.Meta.MatrixBarrierArbitrary

namespace MatrixBarrierArbitraryReach

open ObservationBoundary
open ObservationBoundary.Trace
open ObservationBoundary.StepDuplicating
open ObservationBoundary.CompositionalImpossibility

namespace Support

@[simp] def scalarVec (n : Nat) : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MatrixVec 1 :=
  fun _ => n

@[simp] def oneMatrix : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix 1 where
  coeff _ _ := 1

def simpleSizeMatrixMeasure :
    ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MatrixArbitraryMeasure ko7Schema 1 where
  eval := fun t _ => simpleSize_ACM.eval t
  weight := scalarVec 1
  base_vec := scalarVec 0
  succ_bias := scalarVec 1
  succ_mat := oneMatrix
  wrap_bias := scalarVec 1
  wrap_left := oneMatrix
  wrap_right := oneMatrix
  recur_bias := scalarVec 1
  recur_base := oneMatrix
  recur_step := oneMatrix
  recur_counter := oneMatrix
  succ_scale := 1
  wrap_left_scale := 1
  wrap_right_scale := 1
  recur_base_scale := 1
  recur_step_scale := 1
  recur_counter_scale := 1
  eval_base := by
    funext i
    fin_cases i
    simp [scalarVec, ko7Schema, simpleSize_ACM]
  eval_succ := by
    intro t
    funext i
    fin_cases i
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.vecAdd,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.act,
      ko7Schema, simpleSize_ACM]
  eval_wrap := by
    intro x y
    funext i
    fin_cases i
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.vecAdd,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.act,
      ko7Schema, simpleSize_ACM, Nat.add_assoc]
  eval_recur := by
    intro b s n
    funext i
    fin_cases i
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.vecAdd,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.act,
      ko7Schema, simpleSize_ACM, Nat.add_assoc]
  h_succ_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_wrap_left_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_wrap_right_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_recur_base_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_recur_step_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_recur_counter_respects := by
    intro j
    fin_cases j
    simp [scalarVec, oneMatrix,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MixedMatrix.weightedColumn]
  h_wrap_left_pos := by decide
  h_wrap_right_pos := by decide

def scalarOrder
    (u v : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MatrixVec 1) : Prop :=
  ObservationBoundary.StepDuplicating.StepDuplicatingSchema.matrixScalarize simpleSizeMatrixMeasure.weight u <
    ObservationBoundary.StepDuplicating.StepDuplicatingSchema.matrixScalarize simpleSizeMatrixMeasure.weight v

def scalarDominance :
    ObservationBoundary.StepDuplicating.StepDuplicatingSchema.MatrixScalarDominance
      simpleSizeMatrixMeasure.weight scalarOrder where
  nonstrict := by
    intro u v h
    exact Nat.le_of_lt h

lemma simpleSizeMatrixMeasure_unbounded :
    ObservationBoundary.StepDuplicating.StepDuplicatingSchema.HasUnboundedScalarizedRange
      simpleSizeMatrixMeasure := by
  intro k
  refine ⟨appIter k, ?_⟩
  simpa [simpleSizeMatrixMeasure, scalarVec,
      ObservationBoundary.StepDuplicating.StepDuplicatingSchema.matrixScalarize] using
    eval_appIter_ge simpleSize_ACM k

end Support

example :
    ¬ (∀ (b s n : Trace),
      Support.scalarOrder
        (Support.simpleSizeMatrixMeasure.eval (app s (recΔ b s n)))
        (Support.simpleSizeMatrixMeasure.eval (recΔ b s (delta n)))) := by
  exact
    StepDuplicatingSchema.no_matrixArbitrary_orients_dup_step_of_scalar_dominance_pump
      (S := ko7Schema)
      Support.simpleSizeMatrixMeasure
      Support.scalarDominance
      Support.simpleSizeMatrixMeasure_unbounded

example :
    ¬ StepDuplicatingSchema.GlobalOrients
        ko7System
        Support.simpleSizeMatrixMeasure.eval
        Support.scalarOrder := by
  exact
    ObservationBoundary.MatrixBarrierArbitrary.no_global_step_orientation_matrixArbitrary_of_scalar_dominance_pump
      Support.simpleSizeMatrixMeasure
      Support.scalarDominance
      Support.simpleSizeMatrixMeasure_unbounded

end MatrixBarrierArbitraryReach
