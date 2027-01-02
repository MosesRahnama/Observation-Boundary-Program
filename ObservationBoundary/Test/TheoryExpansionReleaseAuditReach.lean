import ObservationBoundary.Meta.TheoryExpansionReleaseAudit

/-!
# Reachability check: TheoryExpansionReleaseAudit

Asserts that the release-audit names resolve and project through the public surface.
-/

namespace TheoryExpansionReleaseAuditReach

open ObservationBoundary.StepDuplicating
open ObservationBoundary.StepDuplicating.RecursiveFamilyBoundaryCloseoutCatalog

#check @ObservationBoundary.TheoryExpansionReleaseAudit
#check ObservationBoundary.theoryExpansionReleaseAudit
#check ObservationBoundary.theoryExpansionReleaseAudit_projects_closeout
#check ObservationBoundary.theoryExpansionReleaseAudit_row_count
#check ObservationBoundary.theoryExpansionReleaseAudit_all_rows_theoremBacked
#check ObservationBoundary.theoryExpansion_release_ready

/-- Sanity: the public release-audit object is reachable. -/
example : ObservationBoundary.TheoryExpansionReleaseAudit :=
  ObservationBoundary.theoryExpansionReleaseAudit

/-- Sanity: the release audit preserves the closeout marker. -/
example :
    (recursiveFamily_boundary_closeout_catalog.length = 11 ∧
        recursiveFamily_boundary_closeout_catalog.Nodup ∧
        (∀ row : RecursiveFamilyBoundaryCloseoutRow,
          row ∈ recursiveFamily_boundary_closeout_catalog)) ∧
      (∀ row : RecursiveFamilyBoundaryCloseoutRow,
        recursiveFamily_boundary_closeout_row_projects_existing_surface row) :=
  ObservationBoundary.theoryExpansionReleaseAudit_projects_closeout

/-- Sanity: the release-level marker is reachable. -/
example :
    (recursiveFamily_boundary_closeout_catalog.length = 11 ∧
        recursiveFamily_boundary_closeout_catalog.Nodup ∧
        (∀ row : RecursiveFamilyBoundaryCloseoutRow,
          row ∈ recursiveFamily_boundary_closeout_catalog)) ∧
      (∀ row : RecursiveFamilyBoundaryCloseoutRow,
        recursiveFamily_boundary_closeout_row_projects_existing_surface row) :=
  ObservationBoundary.theoryExpansion_release_ready

/-- Sanity: the release audit preserves the exact row count. -/
example : recursiveFamily_boundary_closeout_catalog.length = 11 :=
  ObservationBoundary.theoryExpansionReleaseAudit_row_count

/-- Sanity: all release-audit rows are theorem-backed. -/
example :
    ∀ row ∈ recursiveFamily_boundary_closeout_catalog,
      RecursiveFamilyBoundaryCloseoutRow.status row =
        RecursiveFamilyBoundaryCloseoutRow.Status.theoremBacked :=
  ObservationBoundary.theoryExpansionReleaseAudit_all_rows_theoremBacked

/-- Sanity: the audit record uses the canonical closeout surface. -/
example :
    ObservationBoundary.theoryExpansionReleaseAudit.closeoutSurface =
      ObservationBoundary.theoryExpansionCloseoutSurface :=
  ObservationBoundary.theoryExpansionReleaseAudit.closeoutSurfaceExact

end TheoryExpansionReleaseAuditReach
