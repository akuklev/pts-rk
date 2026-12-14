# A finite-diagram internal consistency proof for PTS-rk

[Read the paper](PTSrk_internal-consistency.pdf) · [LaTeX source](PTSrk_internal-consistency.tex) · [Theorem 1 in Rocq](../docs/direct-r-handoff/verification/constructive-window/DirectStatement.v) · [Download the certificate](../docs/direct-r-handoff/verification/direct-window/witness.bin)

Theorem 1 constructs a closed annotated PTS-rk term $t$ and its type $K$. For every proof number and trace that the original checker accepts as a derivation of falsity, the construction gives a closed term of type $K → ⊥$. Applying it to the same $t$ gives a closed term of type $⊥$. The accompanying certificate contains both $t$ (915 bytes) and $K$ (1,015 bytes). Section 7 gives the independent byte-check command using the [archived verifier](../normsubst-typechecker/archive/base255/typechecker.wat). The [migration tool](../normsubst-typechecker/etc/migrate-base255.py) converts the attached certificate for the current verifier. [Formalization](../docs/direct-r-handoff/verification/constructive-window/README.md)

## Rebuild the paper

From the repository root, run

```sh
bash internal-consistency/build.sh
```

The build requires Python 3, LuaLaTeX, latexmk, Biber, minted and the packages used by the paper’s class and preamble. It checks 34 verbatim Rocq extracts before typesetting. It then verifies all 107 badge links to 106 source declarations and reads the source and certificate attachment back from the finished PDF. The script prints the temporary build directory containing the log.

## Earlier edition

The [archived H/R paper](archive/h-r/Internal-consistency.pdf) and its [LaTeX source](archive/h-r/Internal-consistency.tex) present the earlier proof through set theory and arithmetic. Use `bash internal-consistency/build.sh --archived` to rebuild that edition. [Archived proof and build notes](archive/h-r/README.md)
