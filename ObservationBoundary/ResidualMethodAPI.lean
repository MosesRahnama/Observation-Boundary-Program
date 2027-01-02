import ObservationBoundary.Meta.ResidualMethodClosureCatalog
import ObservationBoundary.Meta.MatrixResidualClosureCatalog
import ObservationBoundary.Meta.FBI_FinalCatalog
import ObservationBoundary.Meta.GenericDPMethodBoundary
import ObservationBoundary.Meta.SemanticMethodBoundary
import ObservationBoundary.Meta.NonlinearDirectBoundary
import ObservationBoundary.Meta.W1MethodCarrier
import ObservationBoundary.Meta.PolynomialPayloadObserver

/-!
# Residual Method API

This module is a thin stable import boundary for the residual-method
surface. It re-exports the current certificate objects without duplicating
proof content or widening the root API.
-/

namespace ObservationBoundary.ResidualMethodAPI

/-- Stable API alias for the residual catalog row carrier. -/
abbrev ResidualMethodClosureCatalogRow : Type :=
  ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureCatalogRow

/-- Stable API alias for the residual catalog status vocabulary. -/
abbrev ResidualMethodClosureStatus : Type :=
  ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus

/-- Stable API alias for the exact residual catalog surface. -/
abbrev ResidualMethodClosureCatalogSurface : Prop :=
  ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureCatalogSurface

/-- Stable API alias for universal row support in the closed residual catalog. -/
abbrev ResidualMethodUniversalSupport : Prop :=
  ∀ row : ResidualMethodClosureCatalogRow,
    ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureCatalogSupported row

/-- Stable API alias for universal terminal status in the closed residual catalog. -/
abbrev ResidualMethodUniversalTerminalStatus : Prop :=
  ∀ row : ResidualMethodClosureCatalogRow,
    let status :=
      ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCatalogRowStatus row
    status = ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus.blocked ∨
      status = ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus.closedByLeanTheorem ∨
      status = ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus.reducedToExistingTheorem ∨
      status = ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus.licensedEscape ∨
      status = ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureStatus.certifiedSuccess

/-- Stable API alias for the residual closure certificate. -/
abbrev ResidualMethodClosureCertificate : Prop :=
  ObservationBoundary.ResidualMethodClosureCatalog.ResidualMethodClosureCertificate

/-- Stable API entrypoint for the residual closure certificate. -/
theorem residualMethodClosureCertificate : ResidualMethodClosureCertificate :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate

/-- Stable API entrypoint for the exact residual catalog surface. -/
theorem residualMethodClosureCatalog : ResidualMethodClosureCatalogSurface :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate_projects_catalog

/-- Stable API entrypoint for universal row support. -/
theorem residualMethodClosureAllRowsSupported :
    ResidualMethodUniversalSupport :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate_projects_allRowsSupported

/-- Stable API entrypoint for universal terminal status. -/
theorem residualMethodClosureAllRowsTerminal :
    ResidualMethodUniversalTerminalStatus :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate_projects_allRowsTerminal

/-- Stable API projection from the residual certificate to universal support. -/
abbrev residualMethodClosureCertificateProjectsAllRowsSupported :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate_projects_allRowsSupported

/-- Stable API projection from the residual certificate to universal terminal status. -/
abbrev residualMethodClosureCertificateProjectsAllRowsTerminal :=
  ObservationBoundary.ResidualMethodClosureCatalog.residualMethodClosureCertificate_projects_allRowsTerminal

/-- Stable API alias for the matrix residual closure certificate. -/
abbrev MatrixResidualClosureCertificate : Prop :=
  ObservationBoundary.MatrixResidualClosureCatalog.MatrixResidualClosureCertificate

/-- Stable API entrypoint for the matrix residual closure certificate. -/
theorem matrixResidualClosureCertificate : MatrixResidualClosureCertificate :=
  ObservationBoundary.MatrixResidualClosureCatalog.matrixResidualClosureCertificate

/-- Stable API projection from the matrix residual certificate to the final catalog. -/
abbrev matrixResidualClosureCertificateProjectsFinalCatalog :=
  ObservationBoundary.MatrixResidualClosureCatalog.matrixResidualClosureCertificate_projects_finalCatalog

/-- Stable API projection from the matrix residual certificate to the status catalog. -/
abbrev matrixResidualClosureCertificateProjectsStatusCatalog :=
  ObservationBoundary.MatrixResidualClosureCatalog.matrixResidualClosureCertificate_projects_statusCatalog

/-- Stable API alias for the FBI final catalog certificate. -/
abbrev FBIFinalCatalogCertificate : Prop :=
  ObservationBoundary.FBIFinalCatalog.FBIFinalCatalogCertificate

/-- Stable API entrypoint for the FBI final catalog certificate. -/
theorem fbiFinalCatalogCertificate : FBIFinalCatalogCertificate :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate

/-- Stable API projection from the FBI final certificate to the route-status catalog. -/
abbrev fbiFinalCatalogCertificateProjectsRouteStatusCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate_projects_route_status_catalog

/-- Stable API projection from the FBI final certificate to the residual boundary. -/
abbrev fbiFinalCatalogCertificateProjectsResidualBoundary :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate_projects_residual_boundary

/-- Stable API projection from the FBI final certificate to the non-claim catalog. -/
abbrev fbiFinalCatalogCertificateProjectsNonClaimCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate_projects_no_outside_catalog_method

/-- Stable API alias for the generic DP boundary certificate. -/
abbrev GenericDPBoundaryCertificate : Prop :=
  ObservationBoundary.GenericDPMethodBoundary.GenericDPBoundaryCertificate

/-- Stable API entrypoint for the generic DP boundary certificate. -/
theorem genericDPBoundaryCertificate : GenericDPBoundaryCertificate :=
  ObservationBoundary.GenericDPMethodBoundary.genericDPBoundaryCertificate_exact

/-- Stable API projection from the generic DP boundary certificate to its catalog. -/
abbrev genericDPBoundaryCertificateProjectsCatalog :=
  ObservationBoundary.GenericDPMethodBoundary.genericDPBoundaryCertificate_projects_catalog

/-- Stable API projection from the generic DP boundary certificate to its non-W0 witness. -/
abbrev genericDPBoundaryCertificateProjectsNonW0 :=
  ObservationBoundary.GenericDPMethodBoundary.genericDPBoundaryCertificate_projects_nonW0

/-- Stable API alias for the semantic method boundary certificate. -/
abbrev SemanticMethodBoundaryCertificate : Prop :=
  ObservationBoundary.SemanticMethodBoundary.SemanticMethodBoundaryCertificate

/-- Stable API entrypoint for the semantic method boundary certificate. -/
theorem semanticMethodBoundaryCertificate : SemanticMethodBoundaryCertificate :=
  ObservationBoundary.SemanticMethodBoundary.semanticMethodBoundaryCertificate_exact

/-- Stable API projection from the semantic boundary certificate to its catalog. -/
abbrev semanticMethodBoundaryCertificateProjectsCatalog :=
  ObservationBoundary.SemanticMethodBoundary.semanticMethodBoundaryCertificate_projects_catalog

/-- Stable API projection from the semantic boundary certificate to its imported-not-W0 witness. -/
abbrev semanticMethodBoundaryCertificateProjectsImportedNotW0 :=
  ObservationBoundary.SemanticMethodBoundary.semanticMethodBoundaryCertificate_projects_importedNotW0

/-- Stable API alias for the nonlinear direct boundary certificate. -/
abbrev NonlinearDirectBoundaryCertificate : Prop :=
  ObservationBoundary.NonlinearDirectBoundary.NonlinearDirectBoundaryCertificate

/-- Stable API entrypoint for the nonlinear direct boundary certificate. -/
theorem nonlinearDirectBoundaryCertificate : NonlinearDirectBoundaryCertificate :=
  ObservationBoundary.NonlinearDirectBoundary.nonlinear_direct_boundary_certificate

/-- Stable API projection from the nonlinear direct certificate to its status catalog. -/
abbrev nonlinearDirectBoundaryCertificateProjectsStatusCatalog :=
  ObservationBoundary.NonlinearDirectBoundary.nonlinear_direct_boundary_certificate_projects_status_catalog

/-- Stable API projection from the nonlinear direct certificate to its projection catalog. -/
abbrev nonlinearDirectBoundaryCertificateProjectsProjectionCatalog :=
  ObservationBoundary.NonlinearDirectBoundary.nonlinear_direct_boundary_certificate_projects_projection_catalog

/-- Stable API alias for the W1 method carrier certificate. -/
abbrev W1MethodCarrierCertificate : Prop :=
  ObservationBoundary.W1MethodCarrier.W1MethodCarrierCertificate

/-- Stable API entrypoint for the W1 method carrier certificate. -/
theorem w1MethodCarrierCertificate : W1MethodCarrierCertificate :=
  ObservationBoundary.W1MethodCarrier.w1MethodCarrierCertificate_exact

/-- Stable API projection from the W1 carrier certificate to its catalog. -/
abbrev w1MethodCarrierCertificateProjectsCatalog :=
  ObservationBoundary.W1MethodCarrier.w1MethodCarrierCertificate_projects_catalog

/-- Stable API projection from the W1 carrier certificate to its necessity witness. -/
abbrev w1MethodCarrierCertificateProjectsNecessity
    {row : ObservationBoundary.W1MethodCarrier.W1MethodRow}
    (h : ObservationBoundary.W1MethodCarrier.W1MethodRowSupported row) :=
  ObservationBoundary.W1MethodCarrier.w1MethodCarrierCertificate_projects_necessity (row := row) h

/-- Stable API projection from the W1 carrier certificate to its separation witness. -/
abbrev w1MethodCarrierCertificateProjectsSeparation :=
  ObservationBoundary.W1MethodCarrier.w1MethodCarrierCertificate_projects_separation

end ObservationBoundary.ResidualMethodAPI
