# A characterization of polynomial derivational complexity

[Paper](Rahnama_RTA_107.pdf) · [Source](Rahnama_RTA_107.tex) · [RTA Problem 107](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/107.html)

A fixed number of colors and a fixed number of position coordinates determine the coefficient and degree. On seeing a variable the observer records one common marker.

| Result | Proof |
| --- | --- |
| Theorem 1, semantic equivalence for a fixed coefficient and degree | [TupleMarks.lean](TupleMarks.lean), `coefficient_iff`, `sound`, `complete` |
| Lemma 2, observation of steps and finite runs | `subst_subst`, `step_subst`, `fixed`, `size_fixed`, `observed_iff`, `runs_observed`, `observed_runs` |
| A path uses one mark per step | `used_plus_left`, `source_bound`, [ObserverRanks.lean](https://github.com/MosesRahnama/Observation-Boundary-Program/blob/main/ObservationBoundary/Meta/Methods/OrientationClosure/ObserverRanks.lean), `natFactoredRank_bounds_observed_paths` |
| Lemma 3 and finite logical syntax of Theorem 1 | Paper, Section 3, with the reduction certificate and Fagin's theorem |
| Corollary 4, least counts on observed trees | `least_marks`, `marks_iff`, with the arity and list minima in the paper |
| Failure of the canonical marking test | `clipped`, `clip_spec`, `prefix_run`, `clip_failure`, `clip_iff` |
| Theorem 5, finite sets in monotone algebras | [LocalAlgebra.lean](https://github.com/MosesRahnama/Observation-Boundary-Program/blob/main/ObservationBoundary/Meta/MatrixReview/LocalAlgebra.lean), `Incidence.sound`, `degree_rank`, `incidence_complete`, `degree_iff`, `polynomial_iff`, and `TupleMarks.incidence_iff` |
| Diagonal rule, all arities and mixed constants | [DiagonalExample.lean](https://github.com/MosesRahnama/Observation-Boundary-Program/blob/main/ObservationBoundary/Meta/MatrixReview/DiagonalExample.lean), `finite_marks`, `accepted`, `linear`, `no_matrix` |
| Theorem 6, the four-rule family, monadic set queries and natural matrices | Paper, Section 5. [Finite replay](replay.py) compares finite words and tests insertion of closed walks. |

The repository pins Lean 4.22.0-rc4. The following commands run from the repository root after the Mathlib dependencies are available.

```sh
lake build ObservationBoundary.Meta.MatrixReview.DiagonalExample ObservationBoundary.Meta.Methods.OrientationClosure.ObserverRanks
lake env lean RTA-Program/107/TupleMarks.lean
python RTA-Program/107/replay.py
```

The first command includes the imported [fixed-dimension definitions](https://github.com/MosesRahnama/Observation-Boundary-Program/blob/main/ObservationBoundary/Meta/MatrixTermination/FixedDimension.lean) and the algebra module. Two passes of pdfLaTeX build the paper in this directory.
