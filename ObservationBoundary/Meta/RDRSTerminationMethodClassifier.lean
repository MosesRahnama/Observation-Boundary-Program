import ObservationBoundary.Meta.RDRSMethodCertificateClassifier
import ObservationBoundary.Meta.RDRSTerminationMethodAtlas

/-!
# RDRS Termination-Method Classifier (compatibility shim)

Classifier and decidability-surface row: the decidability table
from the atlas, the syntactic classifier over method rows, the separation
between row classification and true method-search decidability, and the
engine-facing status vocabulary.

This module exists as a stable import path for the historical file name.
The decidability surface for the atlas (decidable equality, status enum,
row identity) landed inside `ObservationBoundary.RDRSTerminationMethodAtlas`. The
priority-classifier surface over the normalized-certificate syntax landed
inside `ObservationBoundary.RDRSMethodCertificateClassifier`. Both modules are
imported here so downstream code that wrote
`import ObservationBoundary.Meta.RDRSTerminationMethodClassifier` resolves.

Supersession map:

  decidability table over the atlas rows
                                        -> ObservationBoundary.RDRSTerminationMethodAtlas
  syntactic classifier (priority order over normalized certificates)
                                        -> ObservationBoundary.RDRSMethodCertificateClassifier
  engine-facing status vocabulary
                                        -> ObservationBoundary.RDRSTerminationMethodUniverse
                                           (re-exported transitively via the
                                            atlas import)

No `sorry`, `axiom`, `native_decide`, `@[csimp]`, `unsafe`, `partial`, or
`opaque` is introduced.
-/

set_option autoImplicit false

namespace ObservationBoundary.RDRSTerminationMethodClassifier

def supersededBy : List String :=
  ["ObservationBoundary.RDRSMethodCertificateClassifier",
   "ObservationBoundary.RDRSTerminationMethodAtlas"]

theorem rdrs_termination_method_classifier_shim_marker :
    supersededBy.length = 2 ∧ supersededBy.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [supersededBy, List.Nodup]

end ObservationBoundary.RDRSTerminationMethodClassifier
