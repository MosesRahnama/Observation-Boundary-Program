import ObservationBoundary.ResidualMethodAPI

/-!
# FBI final-catalog root reach gate

This gate reaches the catalog through `ObservationBoundary.ResidualMethodAPI`, the integrated root
that directly imports `Meta/FBI_FinalCatalog.lean`.
Reaching the catalog through its primary direct root is the stronger check: it
fails if the module is ever dropped from that root's import list.

The catalog surface below uses the live certificate fields and the
direction-indexed route/status catalog with its directional anchors. External
TTT2 FBI remains MAYBE and that fact is gated.
-/

namespace FBIFinalCatalogRootReach

/-! ## Live final-catalog surface -/

#check @ObservationBoundary.FBIFinalCatalog.FBIFinalRouteStatusCatalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_final_route_status_catalog
#check @ObservationBoundary.FBIFinalCatalog.FBIResidualAdequacyBoundaryCatalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_residual_adequacy_boundary_catalog
#check @ObservationBoundary.FBIFinalCatalog.FBIAdequacyBoundaryCatalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_adequacy_boundary_catalog
#check @ObservationBoundary.FBIFinalCatalog.FBIClosureCatalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_closure_catalog
#check @ObservationBoundary.FBIFinalCatalog.FBIFinalCatalogCertificate
#check @ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate

#print axioms ObservationBoundary.FBIFinalCatalog.fbi_final_route_status_catalog
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_residual_adequacy_boundary_catalog
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_adequacy_boundary_catalog
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_closure_catalog
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate

/-! ## Direction-indexed route/status catalog -/

#check @ObservationBoundary.FBIFinalCatalog.FBIDirectionalRouteRow
#check @ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows
#check @ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_length
#check @ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_nodup
#check @ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_complete
#check @ObservationBoundary.FBIFinalCatalog.fbiDirectionalRow_legacy_projection
#check @ObservationBoundary.FBIFinalCatalog.FBIDirectionalRouteStatusCatalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_directional_route_status_catalog
#check @ObservationBoundary.FBIFinalCatalog.fbi_forward_directional_coverage
#check @ObservationBoundary.FBIFinalCatalog.fbi_backward_directional_coverage
#check @ObservationBoundary.FBIFinalCatalog.FBIDirectionalCatalogCertificate
#check @ObservationBoundary.FBIFinalCatalog.fbi_directional_catalog_certificate

#print axioms ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_length
#print axioms ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_nodup
#print axioms ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_complete
#print axioms ObservationBoundary.FBIFinalCatalog.fbiDirectionalRow_legacy_projection
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_directional_route_status_catalog
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_forward_directional_coverage
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_backward_directional_coverage
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_directional_catalog_certificate

/-! ## External TTT2 FBI status stays MAYBE -/

#check @ObservationBoundary.FBIFinalCatalog.FBIExternalToolStatus
#check @ObservationBoundary.FBIFinalCatalog.fbi_external_ttt2_status_is_maybe
#check @ObservationBoundary.FBIFinalCatalog.fbi_external_ttt2_status_ne_certifiedYes

#print axioms ObservationBoundary.FBIFinalCatalog.fbi_external_ttt2_status_is_maybe
#print axioms ObservationBoundary.FBIFinalCatalog.fbi_external_ttt2_status_ne_certifiedYes

/-! ## Certificate projections reached through the integrated root -/

example : ObservationBoundary.FBIFinalCatalog.FBIFinalRouteStatusCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate.routeStatusCatalog

example : ObservationBoundary.FBIFinalCatalog.FBIResidualAdequacyBoundaryCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate.residualAdequacyBoundary

example : ObservationBoundary.FBIFinalCatalog.FBIAdequacyBoundaryCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate.adequacyBoundary

example : ObservationBoundary.FBIFinalCatalog.FBIClosureCatalog :=
  ObservationBoundary.FBIFinalCatalog.fbi_final_catalog_certificate.closureCatalog

/-- The twelve direction-indexed rows are reachable through the integrated
root and carry their exact count. -/
example : ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows.length = 12 :=
  ObservationBoundary.FBIFinalCatalog.fbiDirectionalRouteRows_length

end FBIFinalCatalogRootReach
