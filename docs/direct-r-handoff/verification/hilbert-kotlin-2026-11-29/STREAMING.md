# Streaming CBOR verification in Kotlin

29 November 2026 on local `main` at `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`. Kotlin/JVM 2.4.0, JBR 21.0.8+9, Rocq 9.2 with OCaml 4.14.2, LuaHBTeX 1.24.0, Biber 2.21 and Ghostscript 10.07.0. The application uses `com.upokecenter:cbor:4.5.6`, `numbers:1.8.2` and `datautilities:1.1.0`. The initial sandbox request for the dependency manifest could not resolve Maven Central. The permitted fetches supplied the pinned release JARs in the temporary audit directory. The implementation and test compilations passed with warnings as errors. [Current sources and paper](../../../../hilbert-kotlin/README.md)

## Single Kotlin implementation with checked judgement formation

The sole source tree is [hilbert-kotlin](../../../../hilbert-kotlin/README.md). Its four regular Kotlin files and the paper build from the root of that directory. The default commands below supersede the edition arguments and paths recorded in the earlier runs.

On 29 November 2026, using the JDK, Kotlin, Rocq and LuaLaTeX environment recorded below, all of these commands exited 0.

~~~sh
audit=/private/tmp/hilbert-kotlin-nat.rJK1S2
export TMPDIR="$audit"
export MAVEN_REPO_LOCAL=/private/tmp/hilbert-kotlin-stream.NP8g1D/maven
bash hilbert-kotlin/check.sh
bash hilbert-kotlin/build-paper.sh
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/Hilbert-PTS-rk-Kotlin
texlua "$qa/check-pdf.lua" "$paper.pdf" nat
mkdir -p "$audit/render" "$audit/client"
for format in txtwrite:txt ppmraw:ppm; do
    gs -q -dBATCH -dNOPAUSE -dSAFER -r96 -dTextAlphaBits=1 -dGraphicsAlphaBits=1 \
        -sDEVICE="${format%:*}" -sOutputFile="$audit/render/page-%02d.${format#*:}" "$paper.pdf"
done
python3 "$qa/check-listings.py" "$paper.tex" "$audit/render"
texlua hilbert-kotlin/extract-pdf.lua "$paper.pdf" "$audit/client"
~~~

Kotlin/JVM 2.4.0 on JBR 21.0.8 compiled the 245 production lines and 247 test lines with warnings as errors. The tests covered all 4,489 ordered rank-zero leaf applications, direct calls to the public judgement constructor, malformed dependent types, mutation of caller-owned lists, zero, the maximum rank, input overflow and computed successors at the bound. The large fixture had $2^{21}$ leaves and 35,651,573 bytes. Both runs of the fixture checked the normal subject and type under a 25,165,824-byte heap cap.

Rocq 9.2 checked the 396 subject/type pairs in `$audit/hilbert-kotlin-check.nVECMe/KotlinCatalogue.v`, SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. The comparison file is byte-identical to the preceding streaming run. The check log completed at 20:41:30 CET in `$audit/final-check.log`. The paper log completed at 20:41:52 CET in `$audit/hilbert-kotlin-paper.FRVPur/weave.log`.

The PDF has 17 pages, 26 listings with all 492 visible source lines, twelve highlighted pages and eleven linked references. The author records and the three subsections of the introduction passed the PDF inspection. The PDF SHA-256 is `c2914f1d5a87331c24bd339977de0ed98d95c6ec4dff04d3f6f2721302ec3f0d`. The four attachments matched the distributed files byte for byte. An independent Kotlin module compiled the README example and all tests against a library built from the three attached production sources.

~~~sh
cd "$audit/client"
"$KOTLINC" -Werror -cp "$classpath" Hilbert.kt Decoding.kt Catalogue.kt -d library.jar
"$KOTLINC" -Werror -cp "library.jar:$classpath" Example.kt Checks.kt -include-runtime -d client.jar
"$JAVA_HOME/bin/java" -cp "client.jar:library.jar:$classpath" ExampleKt product.cbor
"$JAVA_HOME/bin/java" -cp "client.jar:library.jar:$classpath" hilbert.rewrite.ChecksKt Client.v
"$JAVA_HOME/bin/java" -Xmx24m -cp "client.jar:library.jar:$classpath" hilbert.rewrite.ChecksKt --space-check
cmp Client.v "$audit/hilbert-kotlin-check.nVECMe/KotlinCatalogue.v"
~~~

Here `classpath` names the three pinned CBOR JARs. The results are in `$audit/client.log` and `$audit/pdf-check.log`. The kernel and catalogue also compiled without CBOR.

## Direct judgements and separate readers

The streaming edition now returns the checked subject and its type as one `Judgement`. A caller reads the normal type with `j.type.normal()`. The 47-line checker and 118-line catalogue compile together with the JDK and Kotlin alone. Reading a CBOR sequence adds 38 lines in `Decoding.kt`. The two-column edition shares the same two kernel files and implements its exportable certificate in its own 63-line `Decoding.kt`. The earlier measurements below describe the previous revision.

The verification directory was `/private/tmp/hilbert-kotlin-judgement.ne1avh`. With the Kotlin, JDK, Rocq and TeX environment recorded below, the following commands all exited 0 on 29 November 2026.

~~~sh
audit=/private/tmp/hilbert-kotlin-judgement.ne1avh
export TMPDIR="$audit"
cache=/private/tmp/hilbert-kotlin-stream.NP8g1D
MAVEN_REPO_LOCAL="$cache/maven" bash hilbert-kotlin/check.sh streaming
bash hilbert-kotlin/check.sh rewrite
bash hilbert-kotlin/build-paper.sh streaming
bash hilbert-kotlin/build-paper.sh rewrite
cmp "$audit/hilbert-kotlin-check.Li8HHV/KotlinStreaming.v" "$audit/hilbert-kotlin-check.0OADAY/KotlinRewrite.v"
~~~

The Kotlin checks exercised all 4,489 ordered applications, the result of verification after its input was closed and overwritten, and the equal judgements for the distinct certificates `I₀ U₀ U₇` and `U₇`. Streaming verification again processed 33,570,805 bytes under a 25,165,824-byte Java heap cap. Rocq 9.2 checked both comparison files, each with 396 subject/type pairs and SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. The run logs are `$audit/streaming_check.log` and `$audit/rewrite_check.log`; the paper logs are `$audit/hilbert-kotlin-paper.raTTbx/weave.log` and `$audit/hilbert-kotlin-paper.oyXFv6/weave.log`.

Both PDFs have 15 pages and embed all four source files byte for byte. The `check-pdf.lua` and Ghostscript/`check-listings.py` checks below were run for both editions. Streaming has 416 visible lines across 22 listings and eleven linked references. Two-column has 407 visible lines across 21 listings and nine linked references. Both have eleven pages of highlighted source. The streaming PDF SHA-256 is `e51af51c6f8478620dd85bbf260ad3e348dcf0b749e0944cd1ce21858a094c48`. The two-column PDF SHA-256 is `74ad6c6a1804f16826b46679603062ee441ea12f3ca5f01ec8840213849b99ae`. Source extraction also matched all three attachments of the earlier higher-order paper.

An external Kotlin module compiled and ran the README example and both test modes from the four streaming PDF attachments. In `$audit/client`, with `classpath` set to the three pinned CBOR JARs, the commands were

~~~sh
"$KOTLINC" -Werror -cp "$classpath" Hilbert.kt Catalogue.kt Decoding.kt -d library.jar
"$KOTLINC" -Werror -cp "library.jar:$classpath" Checks.kt Example.kt -include-runtime -d client.jar
"$JAVA_HOME/bin/java" -cp "client.jar:library.jar:$classpath" ExampleKt product.cbor
"$JAVA_HOME/bin/java" -cp "client.jar:library.jar:$classpath" hilbert.rewrite.ChecksKt FromPdf.v
"$JAVA_HOME/bin/java" -Xmx24m -cp "client.jar:library.jar:$classpath" hilbert.rewrite.ChecksKt --space-check
cmp FromPdf.v "$audit/hilbert-kotlin-check.Li8HHV/KotlinStreaming.v"
~~~

All exited 0. The bytecode inspection in `$audit/client/api.txt` reports exactly two instance fields on `Judgement`, `value` and `type`, both of type `Value`. The public `Value.normal()` returns `Normal`. The streaming sources contain no `Entry` alias and the library includes no `Term` class.

## Original streaming edition, native and Rocq checks

~~~sh
audit=/private/tmp/hilbert-kotlin-stream.NP8g1D
export TMPDIR="$audit"
export JAVA_HOME=/Users/akuklev/Library/Java/JavaVirtualMachines/jbr-21.0.8/Contents/Home
export KOTLINC='/Users/akuklev/Applications/IntelliJ IDEA.app/Contents/plugins/Kotlin/kotlinc/bin/kotlinc'
export ROCQ=/Users/akuklev/.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq
export HILBERT_ROCQ_THEORIES=/private/tmp/hilbert-kotlin.s1hv2t/reference-build/default/theories
MAVEN_REPO_LOCAL="$audit/maven" bash hilbert-kotlin/check.sh streaming
bash hilbert-kotlin/check.sh rewrite
cmp "$audit/hilbert-kotlin-check.XAyUyY/KotlinStreaming.v" "$audit/hilbert-kotlin-check.EjYFHe/KotlinRewrite.v"
~~~

All three commands exited 0. The final streaming Rocq object completed at 19:47:45 CET. Logs are in `$audit/final-check.log` and `$audit/previous-check.log`. Both editions emitted the same 396 subject/type comparisons, SHA-256 `a2e89da25c90bd5cdb4fcd9f405ec3189d301917c9fce479944ac9b679d899ce`. Rocq checked the 792 displayed equalities by reflexivity with its usual logical load-path remapping. All 4,489 ordered rank-zero applications were checked through the stream, replay and construction APIs.

The tests cover numeric CBOR decoding including high-bit bignums, a malformed tail, input and output buffer ownership, dependent S and K capture, and 4,096 nested identities. A one-shot source raises an exception on its second read. The semantic checker rejected its first opcode, an impossible application, after one read. A second JVM ran the included `--space-check` with `-Xmx24m`. It generated a balanced ten-level typed K tree directly to disk, streamed the 33,570,805-byte file and checked both normal forms. The reported heap cap was 25,165,824 bytes. Inspection with `javap -private` found one instance field on `Term` (encoded chunks) and two on `Judgement` (subject and classifier). The measurement concerns Java heap for this input family.

## Paper and independent client

~~~sh
export TEXMFCACHE=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache TEXMFVAR=/private/tmp/pts-hilbert-paper.zkxEKD/tex-cache
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
paper=hilbert-kotlin/streaming/Hilbert-PTS-rk-Streaming
bash hilbert-kotlin/build-paper.sh streaming
texlua "$qa/check-pdf.lua" "$paper.pdf" streaming
mkdir -p "$audit/pages" "$audit/client"
for format in txtwrite:txt ppmraw:ppm; do
    gs -q -dBATCH -dNOPAUSE -dSAFER -r96 -dTextAlphaBits=1 -dGraphicsAlphaBits=1 \
        -sDEVICE="${format%:*}" -sOutputFile="$audit/pages/page-%02d.${format#*:}" "$paper.pdf"
done
python3 "$qa/check-listings.py" "$paper.tex" "$audit/pages"
texlua hilbert-kotlin/extract-pdf.lua "$paper.pdf" "$audit/client"
~~~

The weaver's final PDF completed at 19:48:13 CET and all checks exited 0. Its SHA-256 is `97a6c5dd83c5a47b6065e215f504fcfe31ec864e4dc487164be48aec0c6d26ad`. The 16 pages contain 23 listings, 453 visible lines, twelve highlighted pages, three author records and eleven linked references. The three attachments matched the distributed Kotlin files. The build log is at `$audit/hilbert-kotlin-paper.0HLHi8/weave.log`.

~~~sh
classpath="$audit/cbor-4.5.6.jar:$audit/numbers-1.8.2.jar:$audit/datautilities-1.1.0.jar"
awk '/^~~~kotlin$/{p=1;next} p && /^~~~$/{exit} p' hilbert-kotlin/streaming/README.md > "$audit/client/Example.kt"
cd "$audit/client"
python3 -c 'from pathlib import Path; Path("product.cbor").write_bytes(bytes.fromhex("0200000100000d0001000000"))'
"$KOTLINC" -Werror -cp "$classpath" Hilbert.kt Catalogue.kt -d checker.jar
"$KOTLINC" -Werror -cp "checker.jar:$classpath" Checks.kt Example.kt -include-runtime -d client.jar
"$JAVA_HOME/bin/java" -cp "client.jar:checker.jar:$classpath" ExampleKt product.cbor
"$JAVA_HOME/bin/java" -cp "client.jar:checker.jar:$classpath" hilbert.rewrite.ChecksKt FromPdf.v
"$JAVA_HOME/bin/java" -Xmx24m -cp "client.jar:checker.jar:$classpath" hilbert.rewrite.ChecksKt --space-check
cmp FromPdf.v "$audit/hilbert-kotlin-check.XAyUyY/KotlinStreaming.v"
~~~

The independently compiled PDF client, both test modes and the comparison exited 0. The production JAR is 36,250 bytes, excluding runtimes.
