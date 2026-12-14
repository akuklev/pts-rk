# Typechecker for pointfree PTSrk

## Shared package and introduction

On 29 November 2026 the checker and its helpers both compiled as `ptsrk.pointfree`. The abstract and the extracted source give 170 non-empty production lines. The PDF displays the revised sentences in order in §1.2, and uses the spelling *pointfree* throughout. All 26 highlighted listings, three embedded sources and 11 bibliography links passed inspection. [Current paper](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

Using the toolchain and compiled reference theories recorded below, these commands exited 0 from the repository root.

~~~sh
export TMPDIR=/private/tmp/pts-pointfree-note.qR0TQM
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
src=pointfree-kotlin/Typechecker.lkt
paper=pointfree-kotlin/Typechecker-for-pointfree-PTSrk
bash pointfree-kotlin/check.sh
bash pointfree-kotlin/build-paper.sh
litkt -o "$TMPDIR/standalone" "$src"
cmp pointfree-kotlin/Typechecker.kt "$TMPDIR/standalone/Typechecker.kt"
cmp "$paper.tex" "$TMPDIR/standalone/Typechecker.tex"
texlua "$qa/check-pdf.lua" "$paper.pdf" pointfree
python3 "$qa/check-compact.py" "$src" "$paper.pdf"
python3 "$qa/compare-wire.py" "$TMPDIR/pointfree-kotlin-check.AqFVtj/pointfree.jar" "$TMPDIR/wire"
~~~

All 16 JVM tests passed. Rocq checked 396 goals, identical byte for byte to the preceding edition’s 792 equations. Both readers agreed on all 5,220 inputs. The README example compiled as a separate client with `import ptsrk.pointfree.*` and ran against a JAR built from the PDF’s Kotlin attachments. The publication and standalone builds both passed the layout and reference checks. The published PDF’s SHA-256 is `00aff60b5a5719ed46e7f5604d610608cafa2c31bea54366c7260aa7366264e3`. Logs are in `$TMPDIR/kernel.log`, `$TMPDIR/paper.log`, `$TMPDIR/standalone.log` and `$TMPDIR/wire.log`.

## Initial pointfree edition

Verified on 29 November 2026 at repository revision `2990dd5527`, with Kotlin/JVM 2.4.0, JBR 21.0.8, Rocq 9.2, LuaHBTeX 1.24.0 and Biber 2.21. The production checker and its 66 axiom schemes occupy 171 non-empty Kotlin lines. [Development](../../../../pointfree-kotlin/README.md)

### Executable checker

From the repository root, with the Kotlin compiler, JUnit cache and compiled PTSrk theories identified in the [previous verification](../hilbert-kotlin-2026-11-29/CHECKS.md#compact-literate-kotlin-and-the-evaluation-api), the following commands exited 0.

~~~sh
audit=/private/tmp/pts-pointfree.t3nvu3
export TMPDIR="$audit"
export PTSRK_ROCQ_THEORIES=/private/tmp/hilbert-kotlin.s1hv2t/reference-build/default/theories
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
bash pointfree-kotlin/check.sh
run="$audit/pointfree-kotlin-check.SrNtRJ"
python3 "$qa/compare-wire.py" "$run/pointfree.jar" "$audit/wire"
~~~

Eight checker tests and eight reader tests passed, including the 35,651,573-byte stream with a 24 MiB heap. Rocq compiled all 396 generated goals. They compare the same 792 normal forms and scheme instances as the preceding verification. Rewriting each previously checked catalogue projection to its defining family projection at context size zero reproduced the entire new goal file byte for byte. Its SHA-256 is `b018ef96deae683eb8b8d1a4b3c272c08b189db1ad97f96c5215f445714c4d51`.

The independent readers agreed on 590 accepted and 4,630 rejected certificates, including the normal forms of the subject and type for every accepted case. The output SHA-256 is `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`. The run logs are `$audit/kernel.log` and `$audit/wire.log`.

### Publication

Using the same Literate Kotlin checkout and publisher environment, these commands exited 0.

~~~sh
src=pointfree-kotlin/Typechecker.lkt
paper=pointfree-kotlin/Typechecker-for-pointfree-PTSrk
bash pointfree-kotlin/build-paper.sh
litkt -o "$audit/standalone" "$src"
cmp pointfree-kotlin/Typechecker.kt "$audit/standalone/Typechecker.kt"
cmp "$paper.tex" "$audit/standalone/Typechecker.tex"
texlua "$qa/check-pdf.lua" "$paper.pdf" pointfree
python3 "$qa/check-compact.py" "$src" "$paper.pdf"
~~~

Both PDFs passed the same title, metadata, bookmark and source-link checks. The 11-page paper preserves the three-author byline, all 10 linked references and all 27 highlighted, unnumbered listings. The requested sentence is visible in §1.2 on page 1. The three embedded files match their sources byte for byte. Compiling the extracted checker and helpers, then compiling the README example separately against that JAR and running it, succeeded. The published PDF’s SHA-256 is `0714cca2d5c2272de9dea019fa1c5fe96ed7870930a3740c9156277fbcf7b324`. The build logs are `$audit/paper.log` and `$audit/standalone.log`.
