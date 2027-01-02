import ObservationBoundary.Meta.RDRSPathOrderDichotomy
import ObservationBoundary.Meta.RDRSAlgebraicInterpretationAtlas

/-!
# RDRS Ordinal-Scalarization Boundary (compatibility shim)

WPO and ordinal-classification row: the Cichon/Lepper ordinal-non-universality
caveat and the simple-termination order-type barrier framed as a positive
classification (not impossibility).

This module exists as a stable import path for the historical file name.
The Cichon slow-growing caveat and the simple-termination order-type row are
both rows of the path-order dichotomy atlas; the polynomial-KBO ordinal-lift
row is a row of the algebraic-interpretation atlas. This shim re-exports
both modules.

Supersession map:

  Cichon slow-growing caveat            -> ObservationBoundary.RDRSPathOrderDichotomy
                                           (`cichonSlowGrowing`)
  simple-termination order-type barrier
                                        -> ObservationBoundary.RDRSPathOrderDichotomy
                                           (`simpleTerminationOrderType`)
  polynomial-KBO / WPO ordinal lift     -> ObservationBoundary.RDRSAlgebraicInterpretationAtlas
                                           (`polynomialKBO`, `PolynomialKBOHyp`)

No `sorry`, `axiom`, `native_decide`, `@[csimp]`, `unsafe`, `partial`, or
`opaque` is introduced.
-/

set_option autoImplicit false

namespace ObservationBoundary.RDRSOrdinalScalarizationBoundary

def supersededBy : List String :=
  ["ObservationBoundary.RDRSPathOrderDichotomy",
   "ObservationBoundary.RDRSAlgebraicInterpretationAtlas"]

theorem rdrs_ordinal_scalarization_boundary_shim_marker :
    supersededBy.length = 2 ∧ supersededBy.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [supersededBy, List.Nodup]

end ObservationBoundary.RDRSOrdinalScalarizationBoundary
