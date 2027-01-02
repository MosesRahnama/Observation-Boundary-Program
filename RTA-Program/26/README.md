# A negative answer to RTA Problem 26

[Paper](Rahnama_RTA_26.pdf) · [Source](Rahnama_RTA_26.tex) · [Problem](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/26.html)

[Dershowitz, 1981, p. 457](https://www.cs.tau.ac.il/~nachum/papers/LNCS/TerminationLinear.pdf#page=10) gives the two rules and the loop. Theorem 1 checks both degree conditions. Theorem 2 gives a confluent example, and Theorem 3 bounds the length for one degree.

The rules b → a and F(a,b,x) → F(x,x,x) have decreasing redexes and a two-step loop.

| Paper result | Evidence |
| --- | --- |
| Theorem 1, detection of rule instances | [DecreasingRedexes.lean](DecreasingRedexes.lean), `grade_iff`, `contracted`, `atPos_iff` |
| Theorem 1, individual positions under contraction | `origin`, `Residual`, `Created`, `transport` |
| Theorem 1, both degree conditions | `residual_grade`, `created_lt` |
| Theorem 1, cycle and negative answer | `infinite_run`, `answer` |
| Theorems 2 and 3, Propositions 4 and 5 | Written proofs in the paper |
| Independent finite examples | [replay.py](replay.py) checks both cycles and redex positions on two finite collections of terms |

The command `lean DecreasingRedexes.lean` checks the main example in Lean 4.22.0-rc4 with Std. The command `python replay.py` runs the finite tests with standard Python. Two pdfLaTeX passes build the paper.
