# Surjective pairing is not conservative over every lambda theory

[Paper](Rahnama_RTA_5.pdf) · [Source](Rahnama_RTA_5.tex) · [Problem](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/5.html)

The second part of RTA Problem 5 has a negative answer, for lambda theories and for extensions of Combinatory Logic. New constants with a system of equations are conservative over every lambda theory if and only if the system has a solution by terms.

| Paper result | Declarations in [SurjectivePairing.lean](SurjectivePairing.lean) |
| --- | --- |
| Theorem 1, both halves of the displayed statement | `Pairing.not_conservative` |
| Lemma 2 | `Cj.to_T`, `Al.to_T`, `Al.sub`, `Al.trans`, `Al.step` |
| Proposition 3 | `church_rosser`, `J.trans`, `T.to_J` |
| Corollary 4 | `red_of_T_var`, `consistent`, `conj_of_T` |
| Lemma 5 | `Split.conj`, `split_I` |
| Lemma 6 | `no_pairing`, `no_split_r` |
| Theorem 7, one constant and one equation | `criterion` |
| Corollary 8 | `not_conservative_rec`, `no_pairing_beta` |
| Theorem 9 | `CombLogic.not_conservative`, `no_instances` |
| Consistency of the extensions by surjective pairing | Written proofs in the paper |

The command `lean SurjectivePairing.lean` checks the proofs with Lean 4.22.0-rc4 and no library. The file `Rahnama_RTA_5.tex` compiles with two passes of pdfLaTeX.
