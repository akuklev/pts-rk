# Kotlin Hilbert checker and literate paper

## Compact Literate Kotlin and the evaluation API

The notation reference was `~/air/Literate_Kotlin/papers/pdf/kotlin_literate.pdf`, §§1.1–1.3. The new checker has 171 non-empty production lines. It uses default arguments for readback depth and typing context. The JVM tests exercise the explicit sort check for a judgement’s proposed type, a product domain and a product codomain.

The shared extractor in the local Literate Kotlin checkout now lowers indented multi-statement `when` arms and trailing messages on preconditions. Its TeX path hides document syntax while preserving genuine annotations and fenced examples. Regression cases include explicit lambda arms, an off-side fold, a one-space continuation, optional lookup and lazy messages. The edits were applied to the existing local publisher files. Both repositories retain their previous heads.

Using the Kotlin/JVM, Rocq and TeX versions and paths recorded below, these commands exited 0 from the indicated checkouts. `py` points to the existing publisher environment with Pygments and PyMuPDF.

~~~sh
audit=/private/tmp/pts-literate-layout.VoKqOd
pub="$HOME/air/Literate_Kotlin"
py=/private/tmp/literate-kotlin.SlagGK/venv/bin/python
export PYTHONPATH="$pub" PYTHONDONTWRITEBYTECODE=1 LITERATE_KOTLIN_DIR="$pub"
export TMPDIR="$audit"
export JAVA_HOME="$HOME/Library/Java/JavaVirtualMachines/jbr-21.0.8/Contents/Home"
export KOTLINC="$HOME/Applications/IntelliJ IDEA.app/Contents/plugins/Kotlin/kotlinc/bin/kotlinc"
export MAVEN_REPO_LOCAL=/private/tmp/hilbert-kotlin-core.yc6Ltp/kernel-test-maven
export ROCQ="$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq"
export HILBERT_ROCQ_THEORIES=/private/tmp/hilbert-kotlin.s1hv2t/reference-build/default/theories
export TEXMFCACHE=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache TEXMFVAR=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/Normalization-and-typechecking-for-Hilbert-PTS-rk-in-Kotlin
(cd "$pub" && "$py" -m unittest discover -s tests -v)
bash hilbert-kotlin/check.sh
python3 "$qa/compare-wire.py" "$audit/hilbert-kotlin-check.in5kqf/hilbert.jar" "$audit/wire"
mkdir -p "$audit/tex-tmp"
export TMPDIR="$audit/tex-tmp"
bash hilbert-kotlin/build-paper.sh
"$py" -m literate_kotlin.cli -o "$audit/litkt" hilbert-kotlin/Hilbert.lkt
cmp "$audit/litkt/Hilbert.kt" hilbert-kotlin/Hilbert.kt
cmp "$audit/litkt/Hilbert.tex" "$paper.tex"
texlua "$qa/check-pdf.lua" "$paper.pdf" literate
"$py" "$qa/check-compact.py" hilbert-kotlin/Hilbert.lkt "$paper.pdf"
~~~

Twenty extractor tests and sixteen Kotlin tests passed, including the 35,651,573-byte input with a 24 MiB heap. The two readers agreed on all 5,220 certificates and both normal forms for the 590 accepted ones. Rocq checked the 396 catalogue subject/type pairs. The generated goals have SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. The PDF’s three attachments matched their sources and compiled with the README client. The client and the eight kernel tests also ran from that compilation.

Both project and standalone PDFs passed the metadata and bibliography checks. The [layout check](check-compact.py) compared the visible code with all 27 manuscript listings, checked the absence of line numbers in the margin, found all eight test annotations and measured the three byline names on a single baseline. Seven pages contain highlighted code. The concurrent trial of the two publication commands exited 1 with latexmk reporting that Biber had not produced its log. A separate Biber run succeeded, and sequential publication with a fresh temporary directory passed both checks. Logs are `$audit/extractor-final.log`, `$audit/check.log`, `$audit/wire.log`, `$audit/weave.log` and `$audit/litkt-final.log`.

| Output | SHA-256 |
| --- | --- |
| Literate manuscript | `38570cafe415334ff5bb0cd0429051a003991404b948321275bd6730c859b265` |
| Extracted Kotlin | `28fdbd791e212efaf51785f8dce070fe319fcc65872c032a693a5d1d74da1cbd` |
| Helpers | `2270e9a26868fe6c911a9cf56289dbcab3f81556ae73e6bd58672228bd98a683` |
| Generated LaTeX | `8f829e5350d8c19570fa91444f129ed087f18c80aa4a99bd64c325107c5341cd` |
| Distributed PDF | `3789ada6d1771236abc9edc083707722f3a4550f0c7b7d46f9a1c050fedf82ae` |

## Literate Kotlin and the original wire format

On `main` at `2990dd5527` the source is `hilbert-kotlin/Hilbert.lkt`. The tools came from the supplied `~/air/Literate_Kotlin` working tree. Its checked-out revision was `9951116`, with the publisher package present as local files. Kotlin/JVM 2.4.0, JBR 21.0.8, JUnit 4.13.2, Hamcrest 1.3, Rocq 9.2, rustc 1.67.1, Python 3.13, Pygments 2.19.2, Pandoc 3.10, LuaLaTeX, latexmk 4.88 and Biber 2.21 were used.

~~~sh
audit=/private/tmp/hilbert-lkt.3QKrVn
export TMPDIR="$audit"
export KOTLINC="$HOME/Applications/IntelliJ IDEA.app/Contents/plugins/Kotlin/kotlinc/bin/kotlinc"
export JAVA_HOME="$HOME/Library/Java/JavaVirtualMachines/jbr-21.0.8/Contents/Home"
export ROCQ="$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq"
export HILBERT_ROCQ_THEORIES=/private/tmp/hilbert-kotlin.s1hv2t/reference-build/default/theories
export MAVEN_REPO_LOCAL=/private/tmp/hilbert-kotlin-core.yc6Ltp/kernel-test-maven
export TEXMFCACHE=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache
export TEXMFVAR="$TEXMFCACHE"
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/Normalization-and-typechecking-for-Hilbert-PTS-rk-in-Kotlin
bash hilbert-kotlin/check.sh
python3 "$qa/compare-wire.py" "$audit/hilbert-kotlin-check.oaYBYf/hilbert.jar" "$audit/comparison"
bash hilbert-kotlin/build-paper.sh
texlua "$qa/check-pdf.lua" "$paper.pdf" literate
for format in txtwrite:txt ppmraw:ppm; do
    gs -q -dBATCH -dNOPAUSE -dSAFER -r96 -dTextAlphaBits=1 -dGraphicsAlphaBits=1 \
        -sDEVICE="${format%:*}" -sOutputFile="$audit/final-pages/p-%02d.${format#*:}" "$paper.pdf"
done
python3 "$qa/check-listings.py" "$paper.tex" "$audit/final-pages"
~~~

The sixteen annotated tests passed, eight for the kernel and eight for the reader. The large certificate contained 35,651,573 bytes and verified with `-Xmx24m`. The generated 396 Rocq goals checked both the subject and declared type with the original declarations. The established logical load-path remapping warning was the only Rocq diagnostic. The wire comparison accepted 590 cases and rejected 4,630. For each accepted case it compared both annotated normal forms. Inputs covered every catalogue row, every ordered pair of rank-zero leaves, malformed instructions, asymmetric digits, carry through strings of 255s and ranks of up to 128 bytes. [Executable comparison](compare-wire.py)

The independent native publisher command `python3 -m literate_kotlin.cli -o "$audit/litkt" hilbert-kotlin/Hilbert.lkt` reproduced the distributed Kotlin and LaTeX byte for byte. Its PDF and the project-built PDF passed the author metadata, introduction bookmarks and ten linked bibliography entries. The distributed paper has 27 listings with 308 consecutively numbered manuscript lines on eight highlighted pages. PDFKit extracted all ten rewrite arrows. All three attachments matched the originals byte for byte. Compiling the PDF attachments with the README client and running the kernel tests succeeded.

The first TeX trial exited 12 after loading Unicode mathematics before AMS symbols. Subsequent checks caught an overly escaped citation pattern, extra length digits appended by the PDF extraction script and missing references from a direct publisher run. Loading AMS symbols first, matching the source citations, using only the stream payload and resolving the bibliography on the TeX input path fixed them. The final commands exited 0. Logs are `$audit/check-final.log`, `$audit/compatibility.log` and `$audit/hilbert-kotlin-paper.dI0cUo/Hilbert.log`.

| Output | SHA-256 |
| --- | --- |
| `Hilbert.lkt` | `663d8f2cff001fdffe97bc698e60c3cd41dbdb5f543e5cb67e9aee0fff385f7c` |
| `Hilbert.kt` | `0a88e8261c7eede16d17195a09d1cecad31a432ce7cb9e66f91b1b7415ae840b` |
| `Helpers.kt` | `6803f19c4ed3c33b2dc34fe7eceb16d66da340559fc0bb4faf5ad6a46dea8fc2` |
| Generated LaTeX | `3634ef75f09ba4c26bdb08f47287ae26074460e6031e011d1415a56457fb3f18` |
| Distributed PDF | `29771d822c8422afe63f2ce727db88828bd92614bae08c7b1627d4ba15a37940` |
| `KotlinCatalogue.v` | `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce` |
| Wire comparison outcomes | `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f` |

## The single-file Hilbert checker and its annotated tests

The [current Kotlin development](../../../../hilbert-kotlin/README.md) consists of `Hilbert.kt` and `Decoder.kt`. Each contains its own `kotlin.test.Test` class. The 66-scheme catalogue is part of the first file. Both the manuscript listings and the PDF attachment reconstruct that complete file independently of the certificate reader.

On local `main` at `2990dd552`, with Kotlin/JVM 2.4.0, JBR 21.0.8, JUnit 4.13.2 and Rocq 9.2, the following commands exited 0. The Kotlin, Rocq and TeX paths are the ones recorded in the earlier checks below.

~~~sh
audit=/private/tmp/hilbert-kotlin-core.yc6Ltp
export TMPDIR="$audit" MAVEN_REPO_LOCAL="$audit/maven"
bash hilbert-kotlin/check.sh
MAVEN_REPO_LOCAL="$audit/kernel-test-maven" bash hilbert-kotlin/check.sh --kernel-only
python3 hilbert-kotlin/literate.py --count
bash hilbert-kotlin/build-paper.sh
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/Normalization-and-typechecking-for-Hilbert-PTS-rk-in-Kotlin
texlua "$qa/check-pdf.lua" "$paper.pdf" kernel
python3 "$qa/check-listings.py" "$paper.tex" "$audit/pages"
texlua hilbert-kotlin/extract-pdf.lua "$paper.pdf" "$audit/from-pdf"
~~~

The full run compiled the checker and decoder separately with warnings as errors. JUnit discovered eight tests in each class. Both suites covered the 4,489 ordered rank-zero applications. The decoder read the 35,651,573-byte fixture under `-Xmx24m`. The kernel-only run used no CBOR JARs. Rocq compiled the regenerated 396 subject/type pairs in both runs. The comparison source retained SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. Logs are in `$audit/accept.log` (completed 21:02:38 CET) and `$audit/kernel-only.log`. During development the first compilation rejected a test enum name that collided with the imported `Part.Family`. The test enum is named `Axioms` in all accepted builds.

The independent count was 184 non-empty production lines in `Hilbert.kt`. A test-only change left the count at 184, an added production line raised it to 185, and the manuscript check rejected an incorrect abstract count. The 13-page PDF has 20 listings covering all 358 physical source lines, ten highlighted pages, three author records, the three required introduction subsections and nine linked references. Its SHA-256 is `896a5b107463b555306af46f11b881d248953821527719df188f61d9e081133d`. Build and rendering evidence is in `$audit/hilbert-kotlin-paper.Xzvd2O/weave.log` (completed 21:03:01 CET) and `$audit/pdf-qa.log`.

The sole attachment was byte-identical to `Hilbert.kt`. In `$audit/from-pdf`, the following commands compiled the attachment, ran the eight kernel tests and compiled the README example as a separate Kotlin module. Each exited 0. Here `testcp` contains the compiler’s `kotlin-test` and `kotlin-test-junit` JARs, JUnit 4.13.2 and Hamcrest Core 1.3.

~~~sh
"$KOTLINC" -Werror -cp "$testcp" Hilbert.kt -include-runtime -d kernel.jar
"$JAVA_HOME/bin/java" -Dhilbert.rocq="$PWD/FromPdf.v" -cp "kernel.jar:$testcp" org.junit.runner.JUnitCore hilbert.rewrite.HilbertTest
"$KOTLINC" -Werror -cp "kernel.jar:$testcp" Example.kt -d example.jar
"$JAVA_HOME/bin/java" -ea -cp "kernel.jar:example.jar:$testcp" ExampleKt
cmp FromPdf.v "$audit/hilbert-kotlin-check.LKxMf5/KotlinCatalogue.v"
~~~

## Original Kotlin checker

29 November 2026. Shared checkout on `main` at `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`. The development occupies `hilbert-kotlin/`. The directory contains 125 lines of checker, 98 lines of executable catalogue and 162 lines of unit tests and comparison code. [Manuscript and build instructions](../../../../hilbert-kotlin/README.md)

## Kotlin and Rocq

Kotlin/JVM 2.4.0, JBR 21.0.8+9, Rocq 9.2.0 and OCaml 4.14.2. The following paths and commands identify the verification run. Each command exited 0.

~~~sh
audit=/private/tmp/hilbert-kotlin.s1hv2t
export TMPDIR="$audit"
export JAVA_HOME=/Users/akuklev/Library/Java/JavaVirtualMachines/jbr-21.0.8/Contents/Home
export KOTLINC='/Users/akuklev/Applications/IntelliJ IDEA.app/Contents/plugins/Kotlin/kotlinc/bin/kotlinc'
export ROCQ=/Users/akuklev/.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq
mkdir -p "$audit/reference"
git archive 2990dd5527a4f6fad99f72a3fceb97a96f1209bd dune-project theories vendor tools/check-rocq-dev.sh | tar -xf - -C "$audit/reference"
PTSRK_DEV_BUILD_DIR="$audit/reference-build" PTSRK_DEV_LOG_DIR="$audit/rocq-build-logs" \
    bash "$audit/reference/tools/check-rocq-dev.sh" theories/CombinatoryLogic-rk/CatalogueHilbert.vo
export HILBERT_ROCQ_THEORIES="$audit/reference-build/default/theories"
bash hilbert-kotlin/check.sh
~~~

The reference dependency built in 14 seconds. Its Dune invocation, start, end, output and exit are under `$audit/rocq-build-logs/run.iIbBo9/`. The extracted Kotlin sources compiled with `-Werror`. The tests cover dependent result types, β-conversion under binders, the η boundary, invalid inputs, a 64-digit rank, a 4,096-deep certificate, and both public application entry points on all 67² ordered pairs of rank-zero leaves. The generated `KotlinCatalogue.v` has 396 pairs of literal equalities, each proved by `split; reflexivity` against the reference declarations. Rocq reported its usual logical load-path remapping. This is a finite implementation comparison. [Test output](native.log)

## PDF

LuaTeX 1.24.0, TeX Live 2026, latexmk 4.88, Biber 2.21, Pygments 2.19.2 and Ghostscript 10.07.0. The first weave stopped on the bundled Kotlin lexer's handling of unnamed companion objects. The initial link inspection also found that the bibliography style omitted external title links for conference proceedings. The final lexer and field-format rules passed. The standalone build used a copy of the 13 development files and the eight Markdown runtime files from revision `a96529e73f31e20c97e795678aee1b252a1a7e5f`. [Paper build](paper.log)

~~~sh
export TEXMFCACHE=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache TEXMFVAR=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache
bash hilbert-kotlin/build-paper.sh
mkdir -p "$audit/standalone" "$audit/pinned-markdown"
cp -R hilbert-kotlin "$audit/standalone/"
git archive a96529e73f31e20c97e795678aee1b252a1a7e5f latex/markdown.cls latex/markdown.sty latex/markdown | tar -xf - -C "$audit/pinned-markdown"
(cd "$audit/standalone/hilbert-kotlin" && KOTLIN_MARKDOWN_DIR="$audit/pinned-markdown/latex" bash build-paper.sh)
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/Hilbert-PTS-rk-Kotlin
texlua "$qa/check-pdf.lua" "$paper.pdf"
mkdir -p "$audit/published-visual"
for format in txtwrite:txt ppmraw:ppm; do
    gs -q -dBATCH -dNOPAUSE -r82 -dTextAlphaBits=1 -dGraphicsAlphaBits=1 \
        -sDEVICE="${format%:*}" -sOutputFile="$audit/published-visual/page-%02d.${format#*:}" "$paper.pdf"
done
python3 "$qa/check-listings.py" "$paper.tex" "$audit/published-visual"
~~~

The initial PDF has 15 pages and 27 listings. All 385 numbered source lines were present, and each of the 11 listing pages had at least four syntax colors. The bookmarks for §§1.1–1.3, three author metadata records, ORCID and email links, all nine internal citations and all nine bibliography source URLs passed. Its SHA-256 is `e37077116c6910163c58b1205a71e84bc7ea7cb72fcb04e98297874d4d0f5840`.

The three PDF attachments matched the source files byte for byte. They were also compiled as two distinct Kotlin modules, one for the public library and one for the tests and the README example. Both entry points ran. The comparison file regenerated by the PDF client was byte-identical to the one emitted from the manuscript sources and compiled in Rocq.

~~~sh
out="$audit/final-attachments"
texlua hilbert-kotlin/extract-pdf.lua "$paper.pdf" "$out"
(
    cd "$out"
    "$KOTLINC" -Werror Hilbert.kt Catalogue.kt -d checked-library.jar
    "$KOTLINC" -Werror -classpath checked-library.jar Checks.kt "$audit/Example.kt" -include-runtime -d suite.jar
    "$JAVA_HOME/bin/java" -cp suite.jar:checked-library.jar ExampleKt
    "$JAVA_HOME/bin/java" -cp suite.jar:checked-library.jar hilbert.ChecksKt KotlinCatalogue.v
    cmp KotlinCatalogue.v "$audit/hilbert-kotlin-check.HUD8G9/KotlinCatalogue.v"
    lib=$HILBERT_ROCQ_THEORIES
    "$ROCQ" compile -q -Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
        -Q "$lib/Interpretation_of_R" Interpretation_of_R -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity KotlinCatalogue.v
)
~~~

## Binder instantiation clarification

The revised paper distinguishes the higher-order call `open(u)` from matching a first-order combinator rule. A Kotlin/JVM client compiled with `-Werror` checked that K₀,₀ U₀ U₀ reads back with the outer variable at index 1, that supplying U₇ and U₀ selects U₇, and that I₀ U₇ has classifier Π(x:U₇).U₇. The client and paper build exited 0. The revised PDF has 15 pages, three byte-identical source attachments, 385 visibly numbered lines and nine linked references. SHA-256 is `94c675784c66751ee6765ae7e8c5dc8bd530d84334227630b32ff5e73cfad00d`.

~~~sh
audit=/private/tmp/hilbert-kotlin-binding.VgIWNl
"$KOTLINC" -Werror hilbert-kotlin/Hilbert.kt hilbert-kotlin/Catalogue.kt "$audit/Binding.kt" -include-runtime -d "$audit/binding.jar"
"$JAVA_HOME/bin/java" -jar "$audit/binding.jar"
TMPDIR="$audit" bash hilbert-kotlin/build-paper.sh
texlua "$qa/check-pdf.lua" "$paper.pdf"
python3 "$qa/check-listings.py" "$paper.tex" "$audit/pages"
~~~

## First-order rewrites and CBOR

The separate `hilbert-kotlin/rewrite/` edition was verified on 29 November 2026 with Kotlin/JVM 2.4.0, JBR 21.0.8+9, kotlinx.serialization 1.11.0, Rocq 9.2 with OCaml 4.14.2, LuaHBTeX 1.24.0 and Biber 2.21. The first compile with `-Werror` identified a missing CBOR experimental-API opt-in in the test source. Adding the file-level opt-in fixed it. The following acceptance commands exited 0. Use the compiler and JDK variables above.

~~~sh
audit=/private/tmp/hilbert-kotlin-rewrite.Rh0FY8
export TMPDIR="$audit"
export HILBERT_ROCQ_THEORIES=/private/tmp/hilbert-kotlin.s1hv2t/reference-build/default/theories
export TEXMFCACHE=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache
export TEXMFVAR="$TEXMFCACHE"
bash hilbert-kotlin/check.sh rewrite
bash hilbert-kotlin/check.sh
cmp "$audit/hilbert-kotlin-check.soLHtY/KotlinRewrite.v" "$audit/hilbert-kotlin-check.pEmOeA/KotlinCatalogue.v"
bash hilbert-kotlin/build-paper.sh rewrite
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/rewrite/Hilbert-PTS-rk-Rewrite
texlua "$qa/check-pdf.lua" "$paper.pdf" rewrite
mkdir -p "$audit/final-pages"
for format in txtwrite:txt ppmraw:ppm; do
    gs -q -dBATCH -dNOPAUSE -dSAFER -r96 -dTextAlphaBits=1 -dGraphicsAlphaBits=1 \
        -sDEVICE="${format%:*}" -sOutputFile="$audit/final-pages/page-%02d.${format#*:}" "$paper.pdf"
done
python3 "$qa/check-listings.py" "$paper.tex" "$audit/final-pages"
~~~

Both Kotlin editions passed all 4,489 ordered rank-zero applications. The rewrite tests also checked the direct projections under two binders, the dependent result of S, the β/η boundary, rank and stack validation, a 512-bit rank with a 513-bit classifier and a 4,096-deep input. Both extracted programs emitted the same Rocq file, SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. Rocq checked 396 pairs against the compiled reference catalogue with its usual logical load-path remapping. Raw results are in `$audit/verify.log`, `$audit/reference-smoke.log` and `$audit/hilbert-kotlin-paper.3PZRww/weave.log`.

The new PDF SHA-256 is `6ab84bb7c16eee09913dadc0fa272157aedfbca392aba9caaf7e1ec3d24637e7`. The 15 pages contain 21 listings and 403 visibly numbered source lines. Eleven pages contain highlighted code in four or five observed syntax colors. All three author records, the three introduction bookmarks, nine bibliography links and three source attachments passed. A separate client built from the README ran against a library compiled from the PDF attachments.

~~~sh
out="$audit/pdf-files"
mkdir -p "$out"
texlua hilbert-kotlin/extract-pdf.lua "$paper.pdf" "$out"
base="$HOME/.m2/repository/org/jetbrains/kotlinx/kotlinx-serialization"
runtime="$base-core-jvm/1.11.0/kotlinx-serialization-core-jvm-1.11.0.jar:$base-cbor-jvm/1.11.0/kotlinx-serialization-cbor-jvm-1.11.0.jar"
plugin="$(dirname "$KOTLINC")/../lib/kotlinx-serialization-compiler-plugin.jar"
"$KOTLINC" -Werror hilbert-kotlin/{Hilbert,Catalogue}.kt -d "$audit/original.jar"
"$KOTLINC" -Werror -Xplugin="$plugin" -cp "$runtime" "$out"/{Hilbert,Catalogue}.kt -d "$out/first-order.jar"
awk '/^~~~kotlin$/{p=1;next} p && /^~~~$/{exit} p' hilbert-kotlin/rewrite/README.md > "$audit/Example.kt"
"$KOTLINC" -Werror -cp "$out/first-order.jar:$runtime" "$audit/Example.kt" -include-runtime -d "$out/public-client.jar"
"$JAVA_HOME/bin/java" -cp "$out/public-client.jar:$out/first-order.jar:$runtime" ExampleKt
wc -c "$audit/original.jar" "$out/first-order.jar"
~~~

The two library JARs are 33,505 and 41,971 bytes, excluding the standard library. The additional CBOR JAR is 71,588 bytes and the core JAR is 404,509 bytes. [Current implementation and build instructions](../../../../hilbert-kotlin/README.md)
