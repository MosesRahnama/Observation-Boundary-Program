# A negative answer to RTA Problem 49

[Paper](Rahnama_RTA_49.pdf) · [Source](Rahnama_RTA_49.tex) · [Problem](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/49.html)

[An earlier answer by sntntHb](https://github.com/Okidoki9903/unsolved-science/pull/5045) covers both readings of Problem 49. It was public on 23 December 2026. The construction here uses rules that each shorten a word by one symbol. It also determines the shortest failure at every cutoff and rules out finite convergent presentations by strictly shortening word rules.

Theorem 4 adds a family of two size-decreasing rules. For any prescribed k the run is infinite for a cutoff d if and only if d ≥ k, including k = 0.

From AC → C and CDD → DC, ordinary completion adds one rule at each positive overlap depth and stops after d additions under a cutoff d.

| Paper result | Evidence |
| --- | --- |
| Theorem 1, possible overlaps and no collapse | [OverlapDepth.lean](OverlapDepth.lean), `overlap_iff`, `reduced`, `normal_rhs` |
| Normalization and the sole pending pair | `pair_inner`, `pair_outer`, `only_outer`, `only_inner`, `pending_iff` |
| Theorem 1, rule generation, stage transition and both runs | `adds_iff`, `extend_iff`, `answer` |
| Reduction order, queue fairness, unary interpretation, Proposition 2 Corollary 3 and Theorem 4 | Written proofs in the paper |
| Independent finite replay | [replay.py](replay.py), cutoffs 0 through 32 and shortest failures through cutoff 6 |

The command `lean OverlapDepth.lean` checks the word proof using Lean 4.22.0-rc4 and Std. The command `python replay.py` runs the independent finite tests with standard Python. The file `Rahnama_RTA_49.tex` compiles with two passes of pdfLaTeX.
