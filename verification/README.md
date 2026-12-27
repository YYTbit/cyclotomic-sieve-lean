# Local checks

[axioms.txt](axioms.txt) is the Lean output for the nine public theorems in [Solution.lean](../Solution.lean). [modules.txt](modules.txt) contains checks of the underlying declarations. The proof build was checked from an empty project output directory with Lean 4.36.0 and a local copy of the pinned Mathlib dependency. The local Lake run used its existing dependency cache. These logs do not certify an external Comparator or registry run.

The statement-only target [Challenge](../Challenge.lean) is intentionally separate. Its placeholders produce warnings when that target is built. The proof target does not import it. A reader can compare the statements and definitions in the two files side by side and inspect the proofs in the imported modules.

[check_finite.py](check_finite.py) checks the three character witnesses and finds minimum covers by exhaustive search in the field of order 19. A triple can be normalized to {0, 1, t} using a translation and multiplication by a nonzero scalar. A minimum cover has distinct shifts. Translating a cover lets us take one shift to be zero. Six copies have at most eighteen points, so the search starts at seven. [finite.txt](finite.txt) is the complete output for the seventeen normalized parameters. The exhaustive check supplements the formal proof. The Lean proof uses its own certificates.
