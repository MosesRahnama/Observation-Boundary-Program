import ObservationBoundary.Meta.ToolSearchFragmentCoverage_ResidualBoundary

namespace ToolSearchFragmentCoverageExactnessReach

#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_nodup
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_length
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.residualToolSearchFamilies_nodup
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.residualToolSearchFamilies_length
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_directScalar_filter
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_extendedDirect_filter
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_matrixProjection_filter
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.theoremBackedToolSearchFamilies_complete_exact
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.residualToolSearchFamilies_complete_exact
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.direct_scalar_family_group_catalog
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.extended_direct_family_group_catalog
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.matrix_projection_family_group_catalog
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.tool_search_group_partition_catalog
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.ToolSearchFragmentExactInventory
#check ObservationBoundary.ToolSearchFragmentCoverageExactness.tool_search_fragment_exact_inventory

#check ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary.ToolSearchResidualBoundaryCatalog
#check ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary.covered_tool_search_families_have_status_and_certificate
#check ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary.residual_tool_search_families_have_residual_status
#check ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary.tool_search_residual_boundary_catalog
#check ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary.tool_search_exact_inventory_implies_boundary_catalog

open ObservationBoundary.ToolSearchFragmentCoverage
open ObservationBoundary.ToolSearchFragmentCoverageStatus
open ObservationBoundary.ToolSearchFragmentCoverageListAudit
open ObservationBoundary.ToolSearchFragmentCoverageExactness
open ObservationBoundary.ToolSearchFragmentCoverageResidualBoundary

example : theoremBackedToolSearchFamilies.length = 14 := by
  exact theoremBackedToolSearchFamilies_length

example : residualToolSearchFamilies.length = 2 := by
  exact residualToolSearchFamilies_length

example :
    theoremBackedToolSearchFamilies.filter (fun family =>
      decide (ObservationBoundary.ToolSearchFragmentCoveragePerFamily.toolSearchFragmentGroup family =
        ObservationBoundary.ToolSearchFragmentCoveragePerFamily.ToolSearchFragmentGroup.directScalar)) =
      [ ToolSearchFragmentFamily.directAdditive
      , ToolSearchFragmentFamily.directAffine
      , ToolSearchFragmentFamily.directQuadratic
      , ToolSearchFragmentFamily.directMultilinear
      , ToolSearchFragmentFamily.directPolynomial
      ] := by
  exact theoremBackedToolSearchFamilies_directScalar_filter

example :
    ToolSearchFragmentFamily.extendedMaxPlus ∈ theoremBackedToolSearchFamilies := by
  exact theoremBackedToolSearchFamilies_complete _

example :
    (ToolSearchFragmentFamily.matrixArcticRowSum ∈ theoremBackedToolSearchFamilies
      ∧ ObservationBoundary.ToolSearchFragmentCoveragePerFamily.toolSearchFragmentGroup
          ToolSearchFragmentFamily.matrixArcticRowSum
        = ObservationBoundary.ToolSearchFragmentCoveragePerFamily.ToolSearchFragmentGroup.matrixProjection) := by
  exact
    (matrix_projection_family_group_catalog ToolSearchFragmentFamily.matrixArcticRowSum).2
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

example {Sys : ObservationBoundary.StepDuplicating.StepDuplicatingSchema.StepDuplicatingSystem} :
    ToolSearchResidualBoundaryCatalog Sys := by
  exact tool_search_exact_inventory_implies_boundary_catalog (Sys := Sys)
    tool_search_fragment_exact_inventory

example :
    residualFragmentFamilyStatus ResidualFragmentFamily.unrestrictedMatrixClasses
      = CoverageStatus.residualExclusion := by
  exact residual_tool_search_families_have_residual_status _
    (residualToolSearchFamilies_complete _)

example :
    ToolSearchFragmentFamily.matrixTropicalRowSum ∈ theoremBackedToolSearchFamilies ↔
      ToolSearchFragmentFamily.matrixTropicalRowSum = .directAdditive
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .directAffine
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .directQuadratic
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .directMultilinear
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .directPolynomial
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .extendedCrossQuadratic
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .extendedMaxPlus
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .extendedWPOPolynomial
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixFixedRow
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixRowSum
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixArcticFixedRow
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixArcticRowSum
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixTropicalFixedRow
      ∨ ToolSearchFragmentFamily.matrixTropicalRowSum = .matrixTropicalRowSum := by
  exact theoremBackedToolSearchFamilies_complete_exact _

end ToolSearchFragmentCoverageExactnessReach
