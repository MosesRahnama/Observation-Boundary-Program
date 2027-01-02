import ObservationBoundary.Meta.RDRSConditionalTypedAtlas
import ObservationBoundary.Meta.RDRSSemanticStructuralAtlas

/-!
# RDRS Transformation-Method Atlas (compatibility shim)

Transformation, conditional, and constrained-methods row: semantic labeling /
predictive labeling / root labeling / self-labeling, CTRS operational
termination, 2D DP framework, integer term rewriting, LCTRS / higher-order
LCTRS, categorical / topos niche.

This module exists as a stable import path for the historical file name.
The conditional / constrained / higher-order content landed inside the
conditional-typed atlas; the semantic-labeling and topos rows landed inside
the semantic / structural atlas under the `importTransformation` and
`schemaInterfaceMismatch` mechanisms.

Supersession map:

  semantic / predictive / root / self labeling
                                        -> ObservationBoundary.RDRSSemanticStructuralAtlas
                                           (mechanism `importTransformation`)
  CTRS operational termination, quasi-decreasing classification
                                        -> ObservationBoundary.RDRSConditionalTypedAtlas
                                           (`operationalTerminationCTRS`,
                                            `twoDDPForCTRS`)
  integer term rewriting, LCTRS, higher-order LCTRS
                                        -> ObservationBoundary.RDRSConditionalTypedAtlas
                                           (`integerTermRewriting`, `lctrs`,
                                            `higherOrderLCTRS`)
  categorical / topos niche row         -> ObservationBoundary.RDRSSemanticStructuralAtlas
                                           (mechanism `schemaInterfaceMismatch`)

The closure marker `rdrs_conditional_typed_layer_closed` is exposed by
`ObservationBoundary.RDRSConditionalTypedAtlas`; the semantic-row closure marker
`rdrs_semantic_structural_layer_closed` is exposed by
`ObservationBoundary.RDRSSemanticStructuralAtlas`. No `sorry`, `axiom`,
`native_decide`, `@[csimp]`, `unsafe`, `partial`, or `opaque` is introduced.
-/

set_option autoImplicit false

namespace ObservationBoundary.RDRSTransformationMethodAtlas

def supersededBy : List String :=
  ["ObservationBoundary.RDRSConditionalTypedAtlas",
   "ObservationBoundary.RDRSSemanticStructuralAtlas"]

theorem rdrs_transformation_method_atlas_shim_marker :
    supersededBy.length = 2 ∧ supersededBy.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [supersededBy, List.Nodup]

end ObservationBoundary.RDRSTransformationMethodAtlas
