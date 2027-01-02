# Observation-Boundary Program

Lean 4 proofs for the papers of Moses Rahnama. [Proof explorer](https://mosesrahnama.github.io/Observation-Boundary-Program/)

**Commercial use requires a paid license. Academic use is free.** Terms: [LICENSE](LICENSE). Contact: [info@minaanalytics.com](mailto:info@minaanalytics.com)

## Papers

1. **The Orientation Boundary for Step-Duplicating Recursors: A Machine-Checked Structural Theory of Termination Proofs.**

   [Paper](https://arxiv.org/abs/2512.00081) · [Claims and Lean proofs](1.ORIENTATION_BOUNDARY_CLAIM_INDEX.md)

2. **Observer Determinacy of Termination Certificates: Sufficient Statistics, Blackwell Comparison, and Simple Projections for Step-Duplicating Recursion.**

   [Paper](https://arxiv.org/abs/2604.22844) · [Claims and Lean proofs](2.OPERATIONAL_INEXPRESSIBILITY_CLAIM_INDEX.md)

3. **Confluence on the Normalizing Core: Normal Forms Without Termination or Global Normalization.**

   [Paper](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7037939) · [Claims and Lean proofs](3.CONFLUENCE_ON_THE_NORMALIZING_CORE_CLAIM_INDEX.md)

4. **A Counterexample to Lemma 64 of the Kahrs and Smith Proof for RTA-79.**

   [Paper](https://arxiv.org/abs/2611.37976) · [Lean proof, in its own repository](https://github.com/MosesRahnama/RTA-79-Proof-Counterexample)

5. **The Primitive Recursor Test: Construction-Recognition Gap and Representation-Shift Failure in Formal Reasoning.**

   [Paper](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7647678) · [Sessions, data and code, in their own repository](https://github.com/MosesRahnama/The-Primitive-Recursor-Test)

6. **The Observation-Boundary Algebra: Entangled Merged Pairs and a Universal Licensed Transformer.**

   [Paper](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7640059) · [Claims and Lean proofs](6.OBSERVATION_BOUNDARY_ALGEBRA_CLAIM_INDEX.md)

7. **Orientation by Matrix Interpretations Is Undecidable.**

   [Paper](https://doi.org/10.5281/zenodo.25742020) · [Claims and Lean proofs](7.MATRIX_INTERPRETATIONS_CLAIM_INDEX.md)

   Theorem 7.19 answers the existence question in RTA Open Problem 28. No algorithm decides whether an exponential interpretation over the natural numbers orients two string rewriting rules. This holds even for terminating pairs over a fixed finite alphabet.

   [Arithmetic proof](ObservationBoundary/Meta/MatrixTermination/FixedAlphabet28.lean) · [Proof by observation](ObservationBoundary/Meta/MatrixTermination/Problem28Observer.lean) · [Lean checks](ObservationBoundary/Test/MatrixTerminationReach.lean)

8. **Inhabited and Decidable Levels of the Matrix Termination Hierarchy.**

   [Paper](https://doi.org/10.5281/zenodo.25835232) · [Claims and Lean proofs](8.MATRIX_HIERARCHY_CLAIM_INDEX.md)

<!-- -->

9. **Match-Boundedness of String Rewriting Systems Is Undecidable.**

   [Paper](https://doi.org/10.5281/zenodo.25883865) · [Claims and Lean proofs](9.MATCH_BOUNDS_CLAIM_INDEX.md) · [Lean checks](ObservationBoundary/Test/MatchBoundsReach.lean)

<!-- -->

10. **A negative answer to RTA Problem 79.**

   [Claims and Lean proofs](10.RTA_79_CLAIM_INDEX.md) · [Four rules](ObservationBoundary/Meta/UniqueNormalization/Problem79Counterexample.lean) · [Lean checks](ObservationBoundary/Test/Problem79CounterexampleReach.lean)

Earlier versions of the papers print the former names, `The-Orientation-Boundary` for the repository and `OperatorKO7` for the library.

## Build

[Lean 4.22.0-rc4](lean-toolchain), from the repository root:

```sh
lake exe cache get
lake build
```

[Reproducibility](Artifacts/REPRODUCIBILITY.md)

## Citation and license

[CITATION.cff](CITATION.cff) · [LICENSE](LICENSE)

Moses Rahnama · [moses@minaanalytics.com](mailto:moses@minaanalytics.com)<br>
Mina Analytics · [info@minaanalytics.com](mailto:info@minaanalytics.com)
