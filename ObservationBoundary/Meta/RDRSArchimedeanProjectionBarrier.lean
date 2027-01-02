import ObservationBoundary.Meta.RDRSAlgebraicInterpretationAtlas
import ObservationBoundary.Meta.RDRSSemanticStructuralAtlas

/-!
# RDRS Archimedean-Projection Barrier (compatibility shim)

Archimedean-algebra and tuple-boundary row: the polynomial / matrix / arctic /
tropical scalar-projection barrier package plus the strict-monotone-algebra
Archimedean barrier.

This module exists as a stable import path for the historical file name.
The 11 algebraic-projection rows
(`linearPolyQ`, `linearPolyR`, `negativeCoefficientPolynomial`,
 `maxPolynomial`, `nonlinearHigherDegreePolynomial`, `multilinearInterpretation`,
 `matrixNScalarProjection`, `matrixQRScalarProjection`, `arcticScalarProjection`,
 `tropicalScalarProjection`, `triangularMatrix`)
landed inside the algebraic-interpretation atlas. The strict-monotone algebra
Archimedean barrier landed inside the semantic / structural atlas under the
`pumpSInfinity` mechanism.

Supersession map:

  polynomial / matrix / arctic / tropical scalar-projection barriers
                                        -> ObservationBoundary.RDRSAlgebraicInterpretationAtlas
                                           (closure marker
                                            `rdrs_algebraic_interpretation_layer_closed`)
  strict-monotone algebra Archimedean barrier (pump-S infinity)
                                        -> ObservationBoundary.RDRSSemanticStructuralAtlas
                                           (mechanism `pumpSInfinity`; closure
                                            marker
                                            `rdrs_semantic_structural_layer_closed`)

No `sorry`, `axiom`, `native_decide`, `@[csimp]`, `unsafe`, `partial`, or
`opaque` is introduced.
-/

set_option autoImplicit false

namespace ObservationBoundary.RDRSArchimedeanProjectionBarrier

def supersededBy : List String :=
  ["ObservationBoundary.RDRSAlgebraicInterpretationAtlas",
   "ObservationBoundary.RDRSSemanticStructuralAtlas"]

theorem rdrs_archimedean_projection_barrier_shim_marker :
    supersededBy.length = 2 ∧ supersededBy.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [supersededBy, List.Nodup]

end ObservationBoundary.RDRSArchimedeanProjectionBarrier
