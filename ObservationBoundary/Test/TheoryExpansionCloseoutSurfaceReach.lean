import ObservationBoundary.Meta.TheoryExpansionCloseoutSurface

/-!
# Reachability check: TheoryExpansionCloseoutSurface

Asserts that the final public theory-expansion names resolve and route through the surface.
-/

namespace TheoryExpansionCloseoutSurfaceReach

open ObservationBoundary.StepDuplicating
open ObservationBoundary.StepDuplicating.RecursiveFamilyBoundaryCloseoutCatalog

#check @ObservationBoundary.TheoryExpansionCloseoutSurface
#check ObservationBoundary.theoryExpansionCloseoutSurface
#check ObservationBoundary.theoryExpansionCloseoutSurface_projects_phaseG
#check ObservationBoundary.theoryExpansionCloseoutSurface_exact
#check ObservationBoundary.theoryExpansion_public_closeout_ready

/-- Sanity: the public surface object is reachable. -/
example : ObservationBoundary.TheoryExpansionCloseoutSurface :=
  ObservationBoundary.theoryExpansionCloseoutSurface

/-- Sanity: the public readiness theorem exposes the Phase G closeout theorem. -/
example :
    (recursiveFamily_boundary_closeout_catalog.length = 11 ∧
        recursiveFamily_boundary_closeout_catalog.Nodup ∧
        (∀ row : RecursiveFamilyBoundaryCloseoutRow,
          row ∈ recursiveFamily_boundary_closeout_catalog)) ∧
      (∀ row : RecursiveFamilyBoundaryCloseoutRow,
        recursiveFamily_boundary_closeout_row_projects_existing_surface row) :=
  ObservationBoundary.theoryExpansion_public_closeout_ready

/-- Sanity: the canonical surface is exactly the Phase G-backed record. -/
example :
    ObservationBoundary.theoryExpansionCloseoutSurface =
      { phaseGCatalog := recursiveFamily_boundary_closeout_catalog
        phaseGClosed := phaseG_recursiveFamily_boundary_closeout_closed } :=
  ObservationBoundary.theoryExpansionCloseoutSurface_exact

/-- Sanity: the public surface retains the exact Phase G catalog. -/
example :
    ObservationBoundary.theoryExpansionCloseoutSurface.phaseGCatalog =
      recursiveFamily_boundary_closeout_catalog :=
  rfl

/-- Sanity: the readiness theorem preserves the exact Phase G row count. -/
example : recursiveFamily_boundary_closeout_catalog.length = 11 :=
  ObservationBoundary.theoryExpansion_public_closeout_ready.1.1

end TheoryExpansionCloseoutSurfaceReach
