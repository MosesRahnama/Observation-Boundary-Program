# Termination-preserving relations and RTA Problem 29

[Paper](Rahnama_RTA_29.pdf) · [Source](Rahnama_RTA_29.tex) · [Problem](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/29.html)

The [earlier answer of 23 December 2026](https://github.com/Okidoki9903/unsolved-science/pull/5050) treats signatures with a ground term and the question without invariance. The present proof covers signatures without constants. It also gives a syntactic test for the exceptions to strict subterm descent.

| Claim | File | Declarations |
| --- | --- | --- |
| Theorem 1, fixed signature | [TermSeparation.lean](TermSeparation.lean) | `greatest`, `greatest_bare`, `bare_test` |
| Theorem 1, ground test and failure without invariance | [TerminationPreservers.lean](TerminationPreservers.lean) | `greatest_ground`, `universal_test`, `no_greatest` |
| Lemmas 2 and 3 | TerminationPreservers.lean | `proper_safe`, `safe_ne`, `forbidden`, `reverse_ground` |
| Lemma 4, the coding substitution and the reverse rule | TermSeparation.lean | `seed_color`, `codes`, `evaluate_root`, `rule_sn`, `separation` |
| Finite colors, Proposition 5, Corollary 6, Proposition 7, renaming and encompassment examples | [Paper](Rahnama_RTA_29.pdf) | Written proofs |

The first file uses Lean 4.22.0-rc4 and Std. The second imports the first. The following commands check both in the paper directory under a POSIX shell.

```sh
lean -o TerminationPreservers.olean TerminationPreservers.lean
LEAN_PATH=. lean TermSeparation.lean
python replay.py
```

In PowerShell, `$env:LEAN_PATH = (Get-Location).Path` before `lean TermSeparation.lean` supplies the same import directory. The replay compares Proposition 5 with a finite enumeration of ground instances.
