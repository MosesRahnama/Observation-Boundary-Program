# Surjective pairing is not conservative over every lambda theory

[Paper](Rahnama_RTA_5.pdf) · [Source](Rahnama_RTA_5.tex) · [Problem](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/5.html)

The second part of RTA Problem 5 has a negative answer. The lambda theory of the trace law Ω(g ∘ f) = Ω(f ∘ g) is consistent. Surjective pairing over it proves Ω I = Ω r, and the theory itself does not.

| Paper result | Declarations in [TraceLaw.lean](TraceLaw.lean) |
| --- | --- |
| Theorem 1, both halves of the displayed statement | `not_conservative` |
| Lemma 2 | `Cj.to_T`, `Al.to_T`, `Al.sub`, `Al.trans`, `Al.step` |
| Proposition 3 | `church_rosser`, `J.trans`, `T.to_J` |
| Corollary 4 | `red_of_T_var`, `consistent`, `conj_of_T` |
| Lemma 5 | `Split.conj`, `split_I` |
| Lemma 6 | `red_ren`, `no_split_r` |
| Consistency of the extension by surjective pairing, remark on Combinatory Logic | Written proofs in the paper |

The command `lean TraceLaw.lean` checks the proof with Lean 4.22.0-rc4 and no library. The file `Rahnama_RTA_5.tex` compiles with two passes of pdfLaTeX.
