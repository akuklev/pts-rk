# Evaluation and judgement revisions

The local working trees are `pts-rk` at `2990dd5527` and `Literate_Kotlin` at `9951116ab7`. The extracted kernel and catalogue occupy 169 non-empty production lines. The PDF, source and README use `j.term.eval()` and `j.type.eval()`. [Paper](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf) · [Literate source](../../../../pointfree-kotlin/Typechecker.lkt)

## Display spacing and imports

Removing the paragraph break before each display lets TeX use the final line of its lead-in to set the spacing. Both examples are on page 2. The measurements use the lower edge of the last prose line and the upper edge of the first equation line, in PDF points. [Measurement script](measure-spacing.py)

| Section | Previous PDF | Revised PDF |
| --- | ---: | ---: |
| 1.3 | 18.81 | 8.32 |
| 2.2 | 17.21 | 9.28 |

On page 3 the two import statements share a listing. Their baselines are 10.46 points apart, and the explanatory sentence is the next line of prose. The two PDFs produced by the project and the standalone publisher passed the checks for 25 complete unnumbered listings, three author records and 11 linked references.

## Executable checks

The checks used Kotlin/JVM 2.4.0 on JBR 21.0.8, Rocq 9.2, LuaHBTeX 1.24.0 and Biber 2.21. With the compiler, Maven cache and reference theories set as in the preceding verification, the following commands exited 0. The standalone run reproduced the project’s Kotlin and LaTeX byte for byte. [Environment](../pointfree-kotlin-2026-11-29/CHECKS.md)

~~~sh
export TMPDIR=/private/tmp/pts-pointfree-eval.mSkKCi
export LITERATE_KOTLIN_DIR="$HOME/air/Literate_Kotlin"
export PYTHONPATH="$LITERATE_KOTLIN_DIR" PYTHONDONTWRITEBYTECODE=1
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
record=docs/direct-r-handoff/verification/pointfree-kotlin-2026-11-30
src=pointfree-kotlin/Typechecker.lkt
paper=pointfree-kotlin/Typechecker-for-pointfree-PTSrk
python3 -m unittest discover -s "$LITERATE_KOTLIN_DIR/tests"
bash pointfree-kotlin/check.sh
bash pointfree-kotlin/build-paper.sh
litkt -o "$TMPDIR/standalone-accepted" "$src"
cmp pointfree-kotlin/Typechecker.kt "$TMPDIR/standalone-accepted/Typechecker.kt"
cmp "$paper.tex" "$TMPDIR/standalone-accepted/Typechecker.tex"
texlua "$qa/check-pdf.lua" "$paper.pdf" pointfree
python3 "$qa/check-compact.py" "$src" "$paper.pdf"
python3 "$record/measure-spacing.py" "$TMPDIR/original/Typechecker-for-pointfree-PTSrk.pdf" "$paper.pdf"
run="$TMPDIR/pointfree-kotlin-check.jDMMn3"
python3 "$qa/compare-wire.py" "$run/pointfree.jar" "$TMPDIR/wire-accepted" --eval
~~~

All 23 extractor tests and 16 Kotlin tests passed. The initial postfix-call test exited 1 because its expected string omitted a space before the parameter’s colon. The corrected expectation matches the extractor’s preserved whitespace. The Kotlin formation tests check the new universe requirement and message, and exercise an unbound variable through the Elvis error branch. The reader still reports malformed certificates with `IllegalArgumentException`.

Rocq verified all 396 subject/type pairs. The generated goals match the preceding edition byte for byte, with SHA-256 `b018ef96deae683eb8b8d1a4b3c272c08b189db1ad97f96c5215f445714c4d51`. Both binary readers agreed on 590 accepted and 4,630 rejected certificates and on both normal forms of every accepted certificate. The three PDF attachments match their sources. A separate compilation of the README client ran against the JAR built from the attached Kotlin files.

The PDF from this revision had SHA-256 `ae59fd5067649bfc401db8e64f93aafa74c5c3fe67b606ee45e593327b670f87`. Logs are in `$TMPDIR/extractor-installed.log`, `$TMPDIR/kernel-accepted.log`, `$TMPDIR/paper-accepted.log`, `$TMPDIR/standalone-accepted.log` and `$TMPDIR/wire-accepted.log`.

## Section 4 catalogue provenance

Bunder and Dekkers give the two closure rules in Definition 7.3 and the counts in Section 7. Their 17 constant shapes give a total of 65. The reference PTSrk catalogue has 18 constant shapes. Its `exposure` sends `K12` to `K13`, and `CatalogueEconomy.derives_iff` proves that deleting `K13` preserves every pointfree judgement. [Published paper](https://lmcs.episciences.org/839/pdf#page=10) · [Exposure](../../../../theories/CombinatoryLogic-rk/ConstantCatalogue.v) · [Economy theorem](../../../../theories/CombinatoryLogic-rk/CatalogueEconomy.v)

Rocq 9.2 (OCaml 4.14.2) compiled the reference modules from revision `2990dd5527` in a fresh build directory. The four family sources, `Core`, `Hilbert`, `CatalogueHilbert`, `CatalogueFreshening` and `CatalogueEconomy` matched their live copies byte for byte. The shape check forgets only rank values, proves that neither successor shape depends on those values, and computes 14 rounds from the four core schemes. The result contains exactly 66 entries and includes the shape of every catalogue label. The targeted recursive kernel check passed. The ten individual `Print Assumptions` reports for shape generation, row typing, closure, soundness and economy all printed `Closed under the global context`. [Shape check](CatalogueShapes.v) · [Declared types and exposures](../../../../theories/CombinatoryLogic-rk/CatalogueHilbert.v) · [Sort freshening](../../../../theories/CombinatoryLogic-rk/CatalogueFreshening.v)

The end-to-end Agda theorem is quantified over the original closed subject and classifier. The archived fresh Agda 2.8.0 check ran in safe mode with Cubical v0.9 and ignored existing interfaces. It covered all 876 project modules and finished with exit 0 and no warnings. All 876 source hashes match the present tree, including the three files and 486 dependencies in the separate completeness manifest. [Theorem](../../../../theories/CombinatoryLogic-rk/agda/NativeLiteralCompleteness.agda) · [Full acceptance](../combinatory-deduction-2026-10-29/agda876/audit.json) · [Completeness manifest](../combinatory-deduction-2026-10-29/catalogue-bridge/frozen-literal-completeness3.json)

To repeat the shape check from the repository root with the pinned Rocq toolchain, use a fresh temporary directory. The Kotlin and paper commands use the environment documented above.

~~~sh
work=$(mktemp -d)
mkdir "$work/certificate"
export PTSRK_DEV_BUILD_DIR="$work/rocq-build" PTSRK_DEV_LOG_DIR="$work/rocq-logs"
bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/{CatalogueFreshening,CatalogueEconomy}.vo
lib="$work/rocq-build/default/theories"
cp docs/direct-r-handoff/verification/pointfree-kotlin-2026-11-30/CatalogueShapes.v "$work/certificate/"
paths=(-Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory
       -Q "$lib/Interpretation_of_R" Interpretation_of_R
       -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity -Q "$work/certificate" PointfreeNote)
rocq compile -q "${paths[@]}" "$work/certificate/CatalogueShapes.v"
rocq check -silent -o "${paths[@]}" PointfreeNote.CatalogueShapes PTSrk.Combinatory.CatalogueFreshening PTSrk.Combinatory.CatalogueEconomy
PTSRK_ROCQ_THEORIES="$lib" bash pointfree-kotlin/check.sh
bash pointfree-kotlin/build-paper.sh
~~~

All 16 Kotlin tests passed, and Rocq checked 396 pairs of subjects and types (792 equations). The recursive assumption inventory contains the same single inherited dependent functional extensionality axiom as the pristine audit, with no unsafe declarations. [Pristine inventory comparison](../combinatory-deduction-2026-10-29/arithmetic-acceptance/RESULT.txt)

The catalogue-provenance PDF had SHA-256 `d47b558bbbcf85b1f1727e81aab4fe6e688cc479a9116b341ac174db4914e5de`. The revised text appears on pages 4–5 and the 65/66 count on page 7. The 11-page PDF passed the checks for all 25 unnumbered listings, 14 distinct linked sources and three byte-identical attachments. Its extracted Kotlin file had SHA-256 `04f913337098d2226085eeecbe14827fd3a08eb1a13b73fbf7f7cef0cc2c74aa`. This run’s logs are under `/private/tmp/pts-pointfree-catalogue.KjSNhd/`, including `rocq-build.log`, `rocq-check.log`, `rocq-inventory.log`, `assumptions.log`, `kotlin-full.log` and `paper-final.log`.

## Value records and immutable lists

Section 3 uses the bare `data` syntax from page 1 of the published value-types paper. Its archived PDF in `Literate_Kotlin/papers/published/` has SHA-256 `77ec6d1c2fde834ca594292ae9aa0852a6b3663b2a9f74cbc40c51c41520b7c2`. The paper’s extension permits a later alternative when the sum ends with `...`. The extractor preserves that marker in the published file. The separate `--jvm-records` option emits ordinary declarations for execution. The ordinary Kotlin compiler rejected the published declarations with exit 1 as expected. [Value-type proposal](https://akuklev.github.io/kotlin/kotlin_purity.pdf) · [Literate manuscript](../../../../pointfree-kotlin/Typechecker.lkt)

The installed extractor passed 26 tests, including both declaration forms, optional natural arguments, closed sums, the position of the ellipsis and trailing builder lambdas. The initial staging run lacked the `tools.paper_inlines` module used by two existing highlighter tests. The complete tools tree and the installed checkout both passed.

Both Kotlin suites passed all 16 tests with Kotlin/JVM 2.4.0, JRE 21.0.8 and immutable collections 0.4.0. The README client compiled and ran. A separate client passed mutable lists to the neutral head, normal head, rule and row instantiator. All four calls failed static typechecking at the intended parameter. Replacing a persistent operand left the previously checked judgement intact. Rocq checked 396 subject/type pairs. On the 5,220-input wire corpus both implementations accepted 590 and rejected 4,630, with identical term and type normal forms (results SHA-256 `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`).

The PDF has 11 pages, 24 complete unnumbered listings, 16 linked sources and three attachments that match their files. Section 1.2 spells out “typed lambda calculus”. Standalone `litkt` reproduced the published Kotlin and LaTeX byte for byte. The extracted checker has 171 non-empty production lines and SHA-256 `771754b2d3de7b3998c9df59e9e7158ae84bf052ff06941683af584d636cc117`. Before the wording edit, the PDF had SHA-256 `105924d040fe29709b17b065dc942b706bc41ee6dc3bd10c5c98075d502ff380`. Logs for this run are in `/private/tmp/pts-kotlin-records.FHtEah/`, including `extractor-live.log`, `canonical-kotlinc.log`, `mutable-input.log`, `kotlin-final.log`, `paper-final.log`, `standalone.log` and `wire-final.log`. [PDF](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

~~~sh
export LITERATE_KOTLIN_DIR="$HOME/air/Literate_Kotlin"
export PYTHONPATH="$LITERATE_KOTLIN_DIR" PYTHONDONTWRITEBYTECODE=1
python3 -m unittest discover -s "$LITERATE_KOTLIN_DIR/tests"
python3 pointfree-kotlin/literate.py --check
PTSRK_ROCQ_THEORIES="$lib" bash pointfree-kotlin/check.sh
bash pointfree-kotlin/build-paper.sh
qa=docs/direct-r-handoff/verification/hilbert-kotlin-2026-11-29
pdf=pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf
python3 "$qa/check-compact.py" pointfree-kotlin/Typechecker.lkt "$pdf"
texlua pointfree-kotlin/check-references.lua "$pdf" pointfree-kotlin/Typechecker.lkt pointfree-kotlin/references.bib
export CLASSPATH="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/org/jetbrains/kotlinx/kotlinx-collections-immutable-jvm/0.4.0/kotlinx-collections-immutable-jvm-0.4.0.jar"
python3 "$qa/compare-wire.py" "$run/pointfree.jar" "$TMPDIR/wire" --eval
~~~

Here `lib` is the compiled theories directory above, and `run` is the verification directory printed by the current `check.sh` run.

The §3.1 wording rebuild passed with exit 0. Page 3 begins the subsection with “Predefined Nat”. The three source attachments match their files. That PDF had SHA-256 `58c1d045e84dfe7c2bc9e69c8099f1cd8b6d60af880845226e4430186527c591`. The build log is `/private/tmp/pts-kotlin-wording.j8lDSk/build.log`.

The introduction rebuild passed with exit 0. Page 2 places the definition of the catalogue, its typing axioms and the citation to Bunder and Dekkers, Definition 7.3, before the product example in §1.3. The extracted Kotlin matches the previous edition, all three attachments match their sources and all 24 printed listings passed the comparison. The PDF has SHA-256 `6f59b92b92d4dc9e6d24f90ecaff708bfdc7d192c26c560550ba0a90233ffa52`. The build log is `/private/tmp/pts-catalogue-intro.AkbuHg/build.log`.

## Singleton data types and collection defaults

The official extraction reports 167 non-empty production lines, including the catalogue. It retains `data` for all three singleton sums and the single `collections.immutable.Default.*` import. For the JVM build, the shared extractor expands that import against Kotlinx immutable collections 0.4.0 and supplies a persistent `Iterable.map`. The 29 extractor tests passed. A wheel built offline with `python3 -m pip wheel --no-deps --no-build-isolation --no-index` reproduced the JVM source and companion runtime byte for byte.

Kotlin/JVM 2.4.0 on JRE 21.0.8 passed all 16 checker and reader tests. Rocq 9.2 checked 396 subject/type pairs (792 equalities). The README example and a separate client using the list, set and map aliases, persistent updates and singleton order compiled with `-Werror` and ran. A negative client supplied mutable lists to `List<Int>` and to `Term.Neutral`. The compiler exited 1 with both expected type mismatches. Both checkers agreed on the term and type normal forms for 590 accepted certificates and rejected the other 4,630. The result digest is `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`.

The rebuilt 11-page PDF contains all 23 unnumbered listings, 16 working citation targets and three byte-identical source attachments. The new import and `data Binder` appear on page 3, `data Part` on page 5 and `data Axioms` on page 7. The published checker SHA-256 is `3a73bc2a8c3348de7065802a46b11b5eb101493954b3dbbe43db5341b8849524`. The PDF SHA-256 is `185c9650d9684a9212b72474cccd93de59debeaefe071510df9f3bf3b6ad62f7`. [PDF](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

The commands in the previous section replay the extractor tests, JVM and Rocq checks, PDF checks and wire comparison. This run used the local extractor at `~/air/Literate_Kotlin` and the compiled reference theories at `/private/tmp/pts-pointfree-catalogue.KjSNhd/rocq-build/default/theories`. All final checks exited 0. Their logs are under `/private/tmp/pts-immutable-defaults.6iN2VG/` in `extractor-live.log`, `kotlin-final.log`, `client-final.log`, `wire-final.log`, `paper-final.log` and `pdf-final.log`.

## Sort in both term types

The extracted checker differs from the previous one only in the renamed constructor. The JVM build contains both `Term.Sort` and `NormalTerm.Sort`. With the same Kotlin and Rocq toolchain, `bash pointfree-kotlin/check.sh` passed all 16 tests and 396 subject/type comparisons. `bash pointfree-kotlin/build-paper.sh` and the listing check passed. The 11-page PDF shows the two declarations and the evaluation rule, and all three attachments match their sources. The checker SHA-256 is `5a65e451bb8947e3d247595713cbe2259d73f13adf0d520029a83b85145f2c5f` and the PDF SHA-256 is `eaa950b21fb3556e2f4ae913a2873bd12be94fd5e887e2f75be96c4631ad1d43`. Logs are `kotlin.log`, `paper.log` and `listings.log` in `/private/tmp/pts-kotlin-sort.Vy5ikM/`.

## Collection sizes as naturals

The manuscript and published Kotlin use collection sizes directly at all four former conversion sites. The reader’s safe lookup accepts an unbounded index and compares it directly with the machine size. The JVM extractor widens sizes in natural-number positions, including comparisons in either order. A compiled client tested a size also used as a native index and exercised $2^{64}$ as an out-of-bounds index, a spine cursor and a row arity.

`python3 -m unittest discover -s tests` in `~/air/Literate_Kotlin` passed 31 tests. With the toolchain and reference theories above, `bash pointfree-kotlin/check.sh` passed 16 tests and Rocq checked all 396 subject/type pairs. The independent wire comparison accepted 590 certificates and rejected 4,630 with results digest `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`. The compiler, PDF build and final audit commands exited 0. The 11-page PDF contains all 23 complete unnumbered listings and three byte-identical source attachments. The checker SHA-256 is `c566beded1e3ba73277d8a643e918a7e57650f86c7de8cd783f759284a54393a` and the PDF SHA-256 is `d4d7ab8fd7297464e48a17cc930420242c6862c118c7b63c5516c49d21fd59bb`. Logs are `extractor-final.log`, `kotlin-final.log`, `client.log`, `wire.log`, `paper-final.log` and `listings.log` under `/private/tmp/pts-kotlin-nat-size.l8AaZe/`.

## Immutable list arguments and tilde strings

The published checker uses `List` for immutable inputs and `listOf()` for every empty list default. The judgement test supplies an immutable slice to a neutral and to both spines. A compiled client made 20,000 successive appends to a 499,980-element slice without reading its prefix. It also checked indexing, slicing, structural equality, bulk concatenation and the existing persistent collection overloads. A second client supplied mutable lists at six checker entry points. Compilation exited 1 with the expected type mismatches.

Pygments 2.21.0 classified all eleven tilde messages as `String.Other`. The previous PDF used `#008000` for both these tokens and keywords. An inspection of the rebuilt PDF’s glyphs found all eleven messages in oblique DejaVu Sans Mono in the quoted-string color `#BA2121`. The interpolation in the rank error retains its bold green keyword. The compact listing audit verified all 23 snippets in the 11-page PDF. All 16 citation targets and three source attachments passed their checks. [PDF](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

With the same toolchain and reference theories as above, `python3 -m unittest discover -s tests` in the shared extractor passed 32 tests. `bash pointfree-kotlin/check.sh` passed 16 Kotlin tests and 396 Rocq subject/type comparisons. The independent wire comparison matched all 5,220 cases with results digest `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`. `bash pointfree-kotlin/build-paper.sh` exited 0. The checker SHA-256 is `3426f789b1d9021c774155592bbefdd1b1878d871e7f427d26743108a944f027` and the PDF SHA-256 is `81dd1f8397c304b4781ca46bc4ca6b92046b749a8e1653e7a9700b4f34987cfa`. Logs are `extractor-final.log`, `kotlin-final.log`, `view-client-final.log`, `mutable-client.log`, `wire.log`, `paper-final.log` and `pdf-final.log` under `/private/tmp/pts-kotlin-lists-strings.i9eDDt/`.

## Catalogue counts and variadic ranks

The JVM suite passed all 16 tests, including a call to the identity fixture at rank $2^{64}+1$ and rejection of a negative rank through the same entry point. Rocq checked all 396 subject/type pairs. The independent wire comparison agreed on 590 accepted and 4,630 rejected certificates with result digest `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`. The shared extractor passed 35 tests. A separate Kotlin/JVM 2.4.0 compile probe exited 1 with the expected diagnostics for variadic parameters of an inline value class.

The 11-page PDF contains 23 complete listings, 14 linked works and three source attachments matching the local files. On page 5 the `rule` and `at` parameter names both start at 117.45 pt. The source, published Kotlin and JVM projection preserve their respective parameter columns. A glyph check confirmed single spacing on the isolated `is Sort` and `is Spine` arms and on the `val x` assignment. Page 3 ends the imports paragraph with “test assertions.” The checker SHA-256 is `cb02b1b08bc017f6408813185529858b71ad37ff64baf8711ee2564eeab6cc80` and the PDF SHA-256 is `2a6c7e985d8d88de985cb8697c99a785709d5c946cf28e7875b7c305f3f40fe0`. [PDF](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

The commands in the value-record section replay the extractor, Kotlin, Rocq, PDF and wire checks. All final checks exited 0. Logs are in `/private/tmp/pts-kotlin-catalogue-naturals.e2P34s/` under `extractor-final.log`, `kotlin-final.log`, `paper-final.log`, `wire.log`, `layout.log`, `listings.log`, `refs.log` and `vararg-probe.log`.

## Trailing strings in the Kotlin unit tests

With the toolchain above, `python3 -m unittest discover -s "$LITERATE_KOTLIN_DIR/tests"` passed 37 tests. The two new tests cover trailing-string lambdas, assignments and branches. `bash pointfree-kotlin/check.sh` passed all 16 Kotlin tests and Rocq checked 396 goals, each comparing a subject and its type. The generated `KotlinCatalogue.v` matches the previous run byte for byte, with SHA-256 `b018ef96deae683eb8b8d1a4b3c272c08b189db1ad97f96c5215f445714c4d51`. The 167 production lines of the Kotlin checker and catalogue also match the preceding edition byte for byte.

`bash pointfree-kotlin/build-paper.sh` rebuilt the 11-page PDF. The listing and citation checks in the value-record section verified 24 complete unnumbered listings and 14 linked works. The three embedded sources match their files. Pages 9–10 show the tilde folds, module initializer and scheme builder. The literal parts of the printed folds and Rocq commands use oblique DejaVu Sans Mono in `#BA2121`. The PDF SHA-256 is `7c19ab3dd0b0f4cf48e50b19df9395b6347e558a577331ad234e9349276142fa`. Logs are in `/private/tmp/pts-kotlin-test-strings.7T56C3/` under `extractor-final.log`, `kotlin-final.log`, `comparison.log`, `paper-final.log`, `listings-final.log`, `refs-final.log` and `pdf-final.log`. All final commands exited 0. [PDF](../../../../pointfree-kotlin/Typechecker-for-pointfree-PTSrk.pdf)

## Three editions on upstream PR 5

GitHub confirmed the open PR at `b2473affac8bff6abee80c2a2865acc091b641e5`, fast-forwarded from `7541fd6e03e5963f81701c7ebee0c049b5ce7970`. All 36 paths added relative to upstream `92e3e26e` belong to the new development. The staged tree passed `git diff --check`. The PR title names all three editions and its description links to the PDFs at the published commit. The integration returned HTTP 403 for the metadata edit. The PR author’s authenticated GitHub API update succeeded. [Published tree](https://github.com/akuklev/pts-rk/tree/b2473affac8bff6abee80c2a2865acc091b641e5/pointfree-typechecker) · [Pull request](https://github.com/TurtlePU/pts-rk/pull/5)

In the isolated PR checkout, the following commands all exited 0. The Kotlin build used a fresh checkout of `2aa53a12b82c6f8e221609351bd1a46fa235a827` with the published extractor patch. The two port papers used the Markdown runtime from `a96529e7`. The Kotlin, reference Rocq and Rust/WABT toolchains are recorded above and in the previous Rust publication receipt. Logs are under `/private/tmp/pts-pointfree-ports.PVKJnh/`.

~~~sh
cd pointfree-typechecker
bash check.sh
bash Rust-port/check.sh
bash wasm-port/build.sh "$TMPDIR/wasm-clean"
bash build-paper.sh
bash Rust-port/build-paper.sh rust
bash Rust-port/build-paper.sh wat
~~~

All 16 Kotlin tests, the Rust documentation example and seven Rust tests passed. The three Wasm binaries agreed on 622 accepted and 4,701 rejected inputs. Native Rust and Kotlin agreed on 5,220 certificates, with result digest `659eb8da3f2193c5bfff6391539100f8acd9c805e1b72b3bfc500b615735589f`. Rocq 9.2 checked all 396 subject/type pairs for each implementation and compiled `CatalogueShapes.v`. The two independent builds reproduced the 27,050-byte Rust module exactly. The handwritten module has 2,362 bytes.

The Kotlin, Rust and WAT PDFs have 11, 17 and 18 pages and 24, 31 and 29 complete listings respectively. All eight attachments match their published sources byte for byte. The three bylines fit on one line and all citation links resolve. The build logs are `jvm-clean.log`, `native-clean.log`, `wasm-clean.log`, `wire-final.log`, `kotlin-pdf-final.log`, `rust-pdf-final.log`, `wat-pdf-final.log` and `pdf-checks.log`.

## Hand-compiling Literate Kotlin to WebAssembly

The sibling fork lives in `pointfree-typechecker/wasm-from-kotlin/`. Its manuscript is the source for the complete 382-line module and executable Kotlin companion. Verification used Kotlin/JVM 2.4.0, JBR 21.0.8, Rocq 9.2, Node 20.2.0 and the npm WABT 1.0.37 distribution (the executable identifies itself as `1.0.36 (git~1.0.37)`). The extractor is the public checkout plus the pointfree edition’s patch. The local log directory is `/private/tmp/pts-kotlin-wat.zX9rOh`. [Manuscript and build](../../../../pointfree-typechecker/wasm-from-kotlin/README.md)

Run from the fork with the toolchain configured as in the parent development. For the independent Rocq replay, `reference` is the parent port’s generated `HilbertExamples.v` and `lib` is the absolute `PTSRK_ROCQ_THEORIES` path.

~~~sh
bash check.sh
python3 build.py pdf "$out/paper"
python3 build.py extract "$out"
wat2wasm "$out/pointfree.wat" -o "$out/pointfree.wasm"
wasm-validate "$out/pointfree.wasm"
node ../wasm-port/catalogue.mjs "$out/pointfree.wasm" "$reference" > "$out/HandCompiledExamples.v"
rocq compile -q -Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
  -Q "$lib/Interpretation_of_R" Interpretation_of_R \
  -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity "$out/HandCompiledExamples.v"
~~~

All final commands exited 0. All 17 telescope bytes and 264 row bytes matched the original Kotlin builder. The fork and the two Kotlin readers accepted 533 with identical outputs and rejected 4,744 of 5,277 distinct inputs. For constructor-built inputs the oracle also checked the judgement of the Kotlin value before serialization. Eight parent kernel tests passed. The two Wasm ports agreed on 622 accepted and 4,701 rejected cases. The size test fit exactly 131,072 bytes in two pages and trapped on the next larger rank. Rocq separately checked all 396 emitted subject/type pairs for each of Kotlin and the extracted fork. Logs are `acceptance.log` and `rocq.log`.

All 81 printed code listings in the 20-page PDF matched the source in order, ignoring layout whitespace. The embedded manuscript and WAT matched byte for byte. Running the paper’s standalone awk command on the recovered manuscript and assembling its output reproduced the validated 2,883-byte module (SHA-256 `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`). All bibliography links passed. The shared extractor recovered all eight attachments of the earlier editions, and the parent Kotlin paper also rebuilt with the shared class. Logs are `pdf.log`, `printed.log` and `shared-class.log`.

The first JVM compilation exposed assignment syntax in the companion. The first PDF used the default attachment list, and a later Lua extraction lost its document handle. The literate source now uses `≔` for reassignment, the edition class supplies its two attachments, and the extractor holds the document open through the final write. The fork is local at `main` HEAD `2990dd5527a4`. The existing PR branch is at `b2473affac8b`.

### Direct Kotlin calls in the opening example

The revised paper introduces catalogue row 11 by constructing the typed identity with `instantiate` and applying it with `Judgement.invoke`. The input table traces the five instructions. The Kotlin byte entry point uses the original `verify` reader, and the Wasm calling convention is explained at `prepare`, `run` and `size`. The test generator pairs input bytes with an independently computed optional judgement. [Revised paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf) · [Manuscript](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.lkt)

The final runs used the toolchain above and `out=/private/tmp/pts-handcompile-direct.AWE0zn`. From the fork, `bash check.sh` and `python3 build.py pdf "$out/paper"` exited 0. The 5,277-input Kotlin comparison (533 accepted), 5,323 parent-port cases (622 accepted), eight kernel tests, all 281 table bytes and the two-page memory boundary passed. The bytes and expected answers of the entire differential corpus matched the preceding edition (SHA-256 `1d618ced0311b8e627b6c5222f48f032201e786f9c49b978507042db161b3afb`). The separate WAT-to-Rocq replay above with `DirectExamples.v` checked 396 pairs.

The reference check, both attachment byte comparisons and the code-to-page text check passed. The PDF has 19 pages and 75 printed listings, including all 29 WAT fragments. Running the manuscript’s awk command on the recovered attachment and assembling with WABT reproduced the validated 2,883-byte binary. Logs are `check.log`, `pdf-final.log`, `print-final.log` and `direct-rocq.log`. The edits are local and uncommitted.

### Publication of the hand-compiled edition on PR 5

Commit [b6b3748556](https://github.com/akuklev/pts-rk/commit/b6b374855658c9b23a235fc0565c76bc3d25a278) adds the nine comparison-edition files and updates the shared README, paper class and PDF extractor. An ordinary fast-forward push moved `akuklev:hilbert-rust-literate` from `b2473affac8b` to `b6b374855658c9b23a235fc0565c76bc3d25a278`. GitHub confirmed the updated description with the fourth [paper](https://github.com/akuklev/pts-rk/blob/b6b374855658c9b23a235fc0565c76bc3d25a278/pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf) and the open [upstream pull request](https://github.com/TurtlePU/pts-rk/pull/5) at that head. All 45 paths relative to the upstream base are in `pointfree-typechecker/`.

In the isolated PR checkout, `bash pointfree-typechecker/wasm-from-kotlin/check.sh`, `wasm-validate` on the module recovered from the PDF, and the 396-pair Rocq replay exited 0. Kotlin and Wasm agreed on 5,277 inputs and both Wasm ports agreed on 5,323. With the configured toolchain a fresh `python3 build.py pdf "$out/weave"` also exited 0. The shipped and rebuilt PDFs each had all 75 source listings on 19 pages. Both attachments matched the source and the extracted binary SHA-256 is `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`. Logs are in `/private/tmp/pts-handcompile-publish.PS5YKl/` under `acceptance.log`, `rebuild.log`, `shipped-print.log` and `rebuilt-print.log`.

The integration returned HTTP 403 for the metadata edit. The framework Python installation lacked a trusted CA bundle. The author-authenticated request using the macOS trust store succeeded, and a separate GitHub read confirmed the exact head and body.

## The PTSrk introduction and bidirectional Kotlin checker

The new first subsection specializes the grammar, universe, product and abstraction rules from `latex/PTS-rk.tex`. The theorem labelled `non-uniform-rep` there gives the rank-indexed formulation of ELEMENTARY representability. The printed identity example follows one term through both the checking and inference directions. A standalone client executed all three pairs of normal forms, the lambda check and the resulting dependent product. An initial external client with untyped rank literals failed Kotlin’s JVM projection. The printed version declares the two ranks as `Nat` and uses the public catalogue row. It compiled with `-Werror` and ran with exit 0. [Kotlin manuscript](../../../../pointfree-typechecker/typechecker.lkt) · [Main article source](../../../../latex/PTS-rk.tex)

The following commands exited 0 with the configured Literate Kotlin extractor, Kotlin/JVM 2.4.0, JBR 21.0.8, Okio 3.16.0 and Rocq 9.2.

~~~sh
bash pointfree-typechecker/check.sh
bash pointfree-typechecker/build-paper.sh
bash pointfree-typechecker/wasm-from-kotlin/check.sh
python3 pointfree-typechecker/wasm-from-kotlin/build.py pdf "$TMPDIR/wasm-paper"
~~~

All 16 Kotlin tests passed. A second JUnit run used `-Xmx24m`, an empty working directory and an absent JVM temporary directory. The working directory stayed empty after the 35,651,573-byte streaming case and the catalogue digest check. The separate replay produced the same 396 Rocq goals byte for byte, SHA-256 `b018ef96deae683eb8b8d1a4b3c272c08b189db1ad97f96c5215f445714c4d51`. All compiled. The comparison build checked 25 Kotlin quotations, agreement with Kotlin on 5,277 inputs and agreement between the two WebAssembly ports on 5,323 inputs.

The 12-page Kotlin PDF contains 23 complete listings and three byte-identical attachments, `typechecker.lkt`, `typechecker.kt` and `helpers.kt`. The paper reports 172 non-empty production lines and its SHA-256 is `2dcb2b3cc862c00cd363005bfb8bad399b566d2f99bf2c2e2507bf3e1ef92701`. The 19-page comparison PDF contains all 75 listings. Its recovered WAT assembled and validated with SHA-256 `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57` for the binary. The shared extractor also recovered all three original mixed-case attachments from the previous release. Logs are under `/private/tmp/pts-typechecker-names.wHmzR7/`, including `kotlin.log`, `junit-isolated.log`, `identity/client.log`, `kotlin-integrated-final.log`, `kotlin-printed-final.log`, `pdf-audit-final.log`, `wasm-check.log` and `wasm-printed.log`. [Kotlin PDF](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison PDF](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Display aliases for binders and normal terms

With the same toolchain, `bash pointfree-typechecker/check.sh` passed all 16 Kotlin tests and compiled the 396 Rocq goals. Comparing `KotlinCatalogue.v` with the preceding output gave byte-for-byte equality, SHA-256 `b018ef96deae683eb8b8d1a4b3c272c08b189db1ad97f96c5215f445714c4d51`. An independent Kotlin client compiled with `-Werror` checked both binders, a sort, a bare variable, nested binders and a neutral with two arguments at index two.

The local extractor passed `python3 -m unittest discover -s "$LITERATE_KOTLIN_DIR/tests"` (40 tests). In a clean checkout at `2aa53a12b82c`, `git apply` of the distributed patch followed by the same command passed all 20 tests shipped there. Both checkouts produced byte-identical published and JVM Kotlin files. The added tests cover aliases, implicit parents, an explicit later alternative, a user-supplied `toString()` and literal text in a display pattern. [Extractor changes](literate-kotlin-before-publication.patch)

`bash pointfree-typechecker/build-paper.sh`, `python3 pointfree-typechecker/wasm-from-kotlin/build.py pdf "$TMPDIR/companion-paper"` and `bash pointfree-typechecker/wasm-from-kotlin/check.sh` exited 0. Both papers’ printed listings (23 and 75) match their manuscripts and all five attachments match their sources. The Kotlin edition has 12 pages and SHA-256 `5567e1156c5136a80a7ede2d3bfb186d2af26e63cf398ba0c3cafe3979098700`. The comparison suite covered 5,277 Kotlin cases and 5,323 parent-port cases. Logs are in `/private/tmp/pts-typechecker-aliases.7DJ723/`, including `kotlin.log`, `display.log`, `local-extractor.log`, `reproduce-tests.log`, `comparison.log`, `paper-final.log`, `printed-final.log`, `companion-printed.log` and `pdf-audit-final.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Hand-compilation paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Spine in the Term declaration

With Kotlin/JVM 2.4.0, JBR 21.0.8, Rocq 9.2 and WABT 1.0.37, the following commands exited 0. All sixteen Kotlin tests passed. Rocq checked the 396 catalogue goals, identical to the previous run. Kotlin and Wasm agreed on 5,277 inputs, and the two Wasm ports agreed on 5,323. The module extracted from the companion PDF assembled and validated with SHA-256 `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`.

~~~sh
bash pointfree-typechecker/check.sh
bash pointfree-typechecker/wasm-from-kotlin/check.sh
bash pointfree-typechecker/build-paper.sh
python3 pointfree-typechecker/wasm-from-kotlin/build.py pdf "$TMPDIR/companion-paper"
~~~

The §3.1 listing on page 4 contains all three constructors of `Term`. All sixteen names in `Part` match the branch order of `Spine.part` on page 6, together with the four-row product table. Both extractor checkouts reproduced the 177-line checker and the JVM projection byte for byte. All 23 Kotlin listings, 75 companion listings and five PDF attachments matched their sources. The first weave repeated an empty table header on page 7. The final weave fits the complete table on page 6. Logs under `/private/tmp/pts-typechecker-spine.5JXxlx/` include `kotlin.log`, `wasm.log`, `paper-final.log`, `companion.log`, `reproduce.log`, `structure.log`, `pagination.log`, `typechecker-printed-final.log` and `companion-printed.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Display methods beside the catalogue test

The four build and test commands above exited 0 with the same toolchain. The new production count is 171 lines. All 16 Kotlin tests passed, including the SHA-256 comparison of the generated catalogue. The 396 goals matched the preceding file byte for byte and compiled in Rocq. An independent Kotlin client compiled with `-Werror` checked both binder aliases, a sort, nested binders and a neutral with two arguments. Kotlin and Wasm agreed on 5,277 inputs. The assembled companion PDF attachment was byte-identical to the preceding Wasm module.

The installed extractor passed 43 tests. A fresh checkout at `2aa53a12b82c` with the distributed patch passed all 23 shipped tests and reproduced the published and JVM Kotlin files byte for byte. A braced record with an existing inline member initially gained an extra block. The corrected stock output compiled with `-Werror`, and the test suite covers this case. Run `python3 -m unittest discover -s "$LITERATE_KOTLIN_DIR/tests"` with that checkout on `PYTHONPATH`.

The Kotlin PDF explains binder and sort aliases on page 3 and prints both overrides with `CatalogueTest` on page 11. The source and PDF use U+1D4E4 for the universe symbol. All 25 Kotlin listings and 74 companion listings matched their manuscripts, and all five attachments matched their sources. Logs in `/private/tmp/pts-typechecker-display.qIxnD2/` include `kotlin.log`, `wasm.log`, `installed.log`, `fresh.log`, `printchecks.log`, `paper-final.log`, `companion.log`, `layout-final.log`, `typechecker-printed-final.log` and `companion-printed.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Regular script universes

The four commands in the spine verification above exited 0 with regular script 𝒰. The expected Rocq file was derived independently from the preceding checked file by changing the constructor spelling in the 396 pairs and adding `Local Abbreviation 𝒰 := Syntax.𝓤.` after the imports. It compiled with Rocq 9.2 and matched Kotlin’s output byte for byte, SHA-256 `e80e3a4022f87f3791ad70f81bc3a6f83deb1a97c5cefbc55d483076b77ae099`. All 16 Kotlin tests passed, including the updated digest. The companion module recovered from its PDF assembled byte for byte to the previous binary.

The Kotlin PDF contains 62 regular script universe glyphs, and the companion contains 38. The sole bold script U in the Kotlin paper spells the imported Rocq constructor in the abbreviation. The two forms use distinct glyphs in Latin Modern Math. All 25 and 74 printed listings and all five attachments matched their sources. Logs are in `/private/tmp/pts-universe-script.9GvjcO/` under `glyphs.log`, `expected-rocq.log`, `kotlin.log`, `wasm.log`, `paper.log`, `companion.log`, `kotlin-printed.log` and `peer-printed.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Sort notation without parentheses

On 1 December the four build and test commands above exited 0 with the same toolchain. A JVM client printed `𝒰 7` and `(lam 𝒰 7 (var fzero))`. Rocq checked that the latter parses as the lambda with the rank-seven domain. Independently removing parentheses around the 2,184 sorts in the previous catalogue and replacing the abbreviation with the level-1 prefix notation reproduced the generated 396 goals byte for byte, SHA-256 `8a55d987cfb3d897cb59ad093d7a99d886c2a31e0212ddc10f8888b81c806dfb`. All 16 Kotlin tests and the Rocq replay passed. Both PDFs show the alias on page 3. All 25 and 74 printed listings and all five attachments matched their sources. Logs under `/private/tmp/pts-sort-alias.aR0tOx/` include `expected-rocq.log`, `binder.log`, `print-sort.log`, `kotlin.log`, `wasm.log`, `paper.log`, `companion.log` and `alias-layout.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Rule in the first-order rules section

Moving `Rule` to §4.1 exposed two JVM compiler errors in `Spine`. The extractor needed the later record’s field types to widen a list size and type a zero literal. It now reads file-level value record signatures before lowering declarations. The installed extractor passed 44 tests and a fresh checkout with the shipped patch passed 24. Both emitted Kotlin files matched the preceding edition byte for byte after relocating the single declaration.

The four build and test commands above exited 0 with the same toolchain. All 16 Kotlin tests passed. Rocq checked the same 396 goals byte for byte. Kotlin and Wasm agreed on 5,277 inputs. The 25 Kotlin listings and 74 companion listings matched their PDFs, as did their five attachments. The Kotlin PDF shows `Rule` with `Part`, `Spine.part` and the complete product table on page 6. The companion quotes `Rule` beside `Part` on page 4. Logs in `/private/tmp/pts-rule-section.Gbe1Ll/` include `before-compiler.log`, `installed.log`, `reproduce.log`, `kotlin.log`, `wasm.log`, `paper.log`, `companion.log` and `layout.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Term order and catalogue-test printers

The literate, published and JVM sources each list `Neutral`, `Spine`, `Sort` in the declaration and in all three operations. All three sources put the goal generator and both printers inside `CatalogueTest`. A separate JVM caller printed the rank-zero identity with ordinary data-class names, and the fixture printed the same term as `(lam 𝒰 0 (lam (var fzero) (var fzero)))`. The first scratch probe expected a one-binder identity. The corrected probe checks the actual two-binder `IdentityCatalogue.I1 0` row.

With the toolchain above, `bash pointfree-typechecker/check.sh` passed all 16 tests and Rocq checked all 396 goals. The goal file matched the preceding edition byte for byte (SHA-256 `8a55d987cfb3d897cb59ad093d7a99d886c2a31e0212ddc10f8888b81c806dfb`). The installed extractor passed 45 tests. The shipped patch applied to a fresh checkout of `2aa53a12b82c6f8e221609351bd1a46fa235a827`, passed 25 tests and reproduced the published and compiled sources. The production count is 171 lines.

The four build and test commands above exited 0. Kotlin and Wasm agreed on 5,277 inputs, and the two Wasm modules agreed on 5,323. The 22 Kotlin listings and 74 companion listings matched the two PDFs and all five attachments matched their sources. The Kotlin PDF introduces `CatalogueTest` and all four member signatures on page 10. Logs are in `/private/tmp/pts-catalogue-test.Wcdhhn/` under `placement.log`, `scope.log`, `installed.log`, `reproduce.log`, `final-kotlin.log`, `wasm.log`, `paper.log`, `companion.log`, `kotlin-printed.log` and `companion-printed.log`. [Kotlin paper](../../../../pointfree-typechecker/typechecker.pdf) · [Comparison paper](../../../../pointfree-typechecker/wasm-from-kotlin/HandCompile.pdf)

## Collapsible WebAssembly comparisons

On 1 December, with Python 3.13, Pandoc 3.10, LuaHBTeX 1.24, WABT reporting `1.0.36 (git~1.0.37)` and Node 20.2, the following commands exited 0 from `pointfree-typechecker/`. The Kotlin compiler, test jars and Rocq paths are as in the preceding receipt.

~~~sh
bash build-paper.sh
mkdir -p recovered
texlua extract-pdf.lua typechecker.pdf recovered
python3 literate.py --source recovered/typechecker.lkt --wat out/pointfree.wat
cmp out/pointfree.wat wasm-from-kotlin/pointfree.wat
wat2wasm out/pointfree.wat -o out/pointfree.wasm
wasm-validate out/pointfree.wasm
node wasm-port/verify.mjs out/pointfree.wasm
bash wasm-from-kotlin/check.sh
~~~

The 13-page PDF has 22 margins beside Kotlin listings and one beside the Section 6 example. The build checked citations, all four attachments and the native open, close and navigation actions on 25 initially hidden frames. A separate MuPDF pass rendered every frame, matched all 37 highlighted WAT ranges to the import directives, and recovered each original page image after closing the frame. The first PDF draft exposed two overfull lines. The final build passed the layout checks. The companion verifier now reads Kotlin declarations through the manuscript parser so a panel between quoted declarations preserves the quotation.

Extracting the four attachments and resolving the ranges reproduced all 382 lines (23,271 bytes) of the companion's module. The validated 2,883-byte binary has SHA-256 `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`. Running the Node example extracted from Section 6 returned `0007000000`. The Wasm regression accepted 622 and rejected 4,701 inputs. The Kotlin comparison accepted 533 and rejected 4,744, checked all 281 catalogue bytes, passed the eight kernel tests and replayed all 396 Rocq pairs. The Kotlin source still counts 170 non-empty production lines.

The installed extractor passed 48 tests. A fresh checkout of `2aa53a12b82c6f8e221609351bd1a46fa235a827` with `literate-kotlin.patch` passed 28 and reproduced the Kotlin and WAT. The two suites ran with `python3 -m unittest discover -s tests`. The build logs and visual inspection script are in `/private/tmp/pts-wat-overlays.Hv89J0/` under `paper-release.log`, `visual-release.log`, `inspect-panels.py`, `comparison-final.log`, `installed.log` and `pinned.log`. [PDF](../../../../pointfree-typechecker/typechecker.pdf) · [Manuscript](../../../../pointfree-typechecker/typechecker.lkt) · [PDF interaction check](../../../../pointfree-typechecker/check-overlays.lua)

## Package-first headers and LuaLaTeX preambles

On 1 December, both the installed extractor in `~/air/Literate_Kotlin` and a fresh checkout of `2aa53a12b82c6f8e221609351bd1a46fa235a827` with the shipped patch completed the commands below. The installed suite passed 52 tests and the pinned suite passed 32. The two extractors emitted identical TeX for the typechecker. Rasterizing their PDFs produced the same image for each of the 13 pages. [Source](../../../../pointfree-typechecker/typechecker.lkt) · [Layout](../../../../pointfree-typechecker/preamble.tex)

~~~sh
(cd "$LITERATE_KOTLIN_DIR" && python3 -m unittest discover -s tests)
bash build-paper.sh
PYTHONPATH="$LITERATE_KOTLIN_DIR" python3 -m literate_kotlin.cli -o out typechecker.lkt
python3 literate.py --jvm out/jvm-check
python3 wasm-from-kotlin/build.py check
~~~

The title row was checked at both text margins and above the title. Its `package` token matched the font, size and color of a body `import`. The source, ORCID and email links were followed in the PDF link dictionary. Its author metadata contains three separately delimited records. All five attachments matched their originals. The 21 body comparisons and Section 6 example contributed 22 panels and 24 reachable frames. All Kotlin declarations matched the preceding manuscript byte for byte. The recovered WAT assembled and validated with SHA-256 `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`.

The supplied header example built with two authors, a second affiliation and a source link containing a query and fragment. One test preamble set a 170 × 225 mm page and loaded a sibling TeX file. A genuine LuaHBTeX format built from the installed LaTeX kernel supplied its own class and a visible test macro. Both the text preamble and binary format also built over a loopback HTTP server. The first attempt to redump the installed format failed in a Unicode stage-table callback. Building the format from the kernel with a preloaded article class and a TeX metric font succeeded. The original paper without a package-first header also built with Pandoc's standard template. [Pandoc defaults metadata](https://pandoc.org/MANUAL.html#defaults-files)

The receipts and fixture sources are in `/private/tmp/pts-paper-header.egSumN/`. Final logs include `paper-final.log`, `tests-final.log`, `pinned-final.log`, `pinned-paper.log`, `examples-final.log`, `http.log` and `title-final.log`. The layout inspection is `check-title.py`; the format initialization is under `fmttest/`. All final commands exited 0 with Python 3.13, Pandoc 3.10, latexmk 4.88 and LuaHBTeX 1.24.

## First-line WebAssembly controls

`bash pointfree-typechecker/build-paper.sh` rebuilt the 13-page PDF. All 21 listing controls shared the baseline of their first Kotlin line. All 22 click targets, including the Section 6 example, ended 1 PDF point inside the right text edge. Every control contained the label and lens. Opening and closing all 24 frames displayed the 37 complete WAT ranges and restored the original pages. A three-page fixture with a wrapped signature kept the button on its first page and allowed the second logical source line to use the full width.

The installed and patched pinned extractor suites passed 52 and 32 tests respectively. Their TeX and rendered pages matched. The embedded Kotlin and 382 lines of WAT matched the preceding edition byte for byte. The build, interaction and position checks exited 0. Logs and the wrapped-signature fixture are in `/private/tmp/pts-webassembly-controls.1XDD4Y/` under `paper-final.log`, `content-final.log`, `position-final.log` and `probe/`. [PDF](../../../../pointfree-typechecker/typechecker.pdf) · [Overlay layout](../../../../pointfree-typechecker/collapsedOverlay.sty)

## Published revisions and translation equivalence

The external commits `3ec7e58` and `b346024` were pushed to `akuklev/Literate_Kotlin` on 1 December. `git ls-remote --heads origin main` confirmed `b34602495457faea11a21575ff4a3c9552f3973b`. The paper now pins that upstream revision. The earlier bundled patch is retained with these receipts. [Published extractor](https://github.com/akuklev/Literate_Kotlin/commit/b34602495457faea11a21575ff4a3c9552f3973b) · [Earlier patch](literate-kotlin-before-publication.patch)

With Python 3.13, Pandoc 3.10 and LuaHBTeX 1.24, `python3 -m unittest discover -s tests` passed all 57 tests both in the shared extractor and in a clean checkout of the published commit. The tests cover the last commit to a file, staged and unpublished edits, missing upstreams, a stale tracking ref and a detached shallow checkout. An anonymous read of the public GitHub repository verified the full commit link. Two manuscript fixtures exercised the package header and Pandoc front matter. Both rendered a linked ten-character hash beside the ISO commit date. Editing the source switched the PDF to its filesystem date. A precompiled preamble also built.

`bash pointfree-typechecker/build-paper.sh` and the clean checkout’s `python3 -m literate_kotlin.cli` produced matching TeX, Kotlin and all 13 rendered pages. All 21 **Wasm 🔍** controls aligned with the first source line. Every one of the 23 frames opened and closed. All 36 imported WAT ranges appeared in full. Comparison of attachments recovered the same 382 WAT lines and the same Kotlin checker. Section 6 now has two subsections. The mechanized translation-equivalence theorem is future work.

The final commands exited 0. Logs and inspection fixtures are in `/private/tmp/pts-paper-revision.CONEkr/` under `installed-final.log`, `published-tests.log`, `paper-final.log`, `published-paper.log`, `fixture-final.log`, `layout-final.log` and `overlay-final.log`. [PDF](../../../../pointfree-typechecker/typechecker.pdf) · [Manuscript](../../../../pointfree-typechecker/typechecker.lkt)

## Consolidated typechecker

Two commits on the local `hilbert-rust-literate` branch record the reorganization. Before moving any source, `b1112aa277595291fb5a652d1091de17cf8599bb` preserved all 47 development files. Their Git blob hashes were compared with the working files one by one. The prior branch head already had the latest Rust and Wasm ports, while six comparison-edition files had changed, including the manuscript, its PDF and the WAT. The 23 files in the final tree `9069c8dcba8a750b1c878a7d22b4136c7b6eac3b` matched the requested working directory byte for byte. `git ls-tree --name-only 9069c8dc:pointfree-typechecker` lists the README, manuscript, PDF, WAT and `etc/`.

The following commands exited 0 with the previously documented Kotlin, Rocq, WABT and TeX toolchains. The standalone Wasm regression digest was first computed on the archived module and compared with the aligned module on every input. Both yielded `aabf5bdee22e2e1db3cfb3eedd0d4ba488429fcab3a37fbbd01094370541809e`. The shipped checker passed 5,323 regressions, 5,277 Kotlin comparisons, the 281-byte catalogue comparison and the two-page allocation test. All 16 Kotlin tests passed, including the streaming binary reader, and Rocq replayed 396 equations.

~~~sh
bash pointfree-typechecker/etc/check.sh
bash pointfree-typechecker/etc/check-wasm.sh
bash pointfree-typechecker/etc/build-paper.sh
~~~

Both paper builds rendered identically on all 13 pages. The repository link is in the first title-page footnote. The date uses the package name’s 7.03-point DejaVu Sans Mono at the same baseline. A separately committed fixture also displayed its linked short hash in the same font on that baseline. All 21 overlays, 23 frames and 36 WAT ranges passed inspection. The five PDF attachments were recovered to the new layout. WABT validated the recovered module, whose binary SHA-256 is `e2e9bcfebb3d7085a21e352d6b877c403935df0732a160b8755a5ce66a7a1d57`. All 57 extractor tests passed, and the published extractor head was confirmed at `7d68a8fafbc40998e6e85828cf660d7690c00bde`.

The logs are in `/private/tmp/pts-typechecker-layout.U3NP7R/` under `reference-digest.log`, `check-kotlin.log`, `feature-wasm.log`, `feature-paper.log`, `fixture.log`, `shared-tests.log`, `layout.log` and `overlays.log`. [Development](../../../../pointfree-typechecker/README.md) · [PDF](../../../../pointfree-typechecker/typechecker.pdf) · [Shared extractor](https://github.com/akuklev/Literate_Kotlin/commit/7d68a8fafbc40998e6e85828cf660d7690c00bde)

## Expanded code listings

The paper build with LuaHBTeX 1.24.0 (TeX Live 2026) checked the citations, all 21 overlay controls, five source attachments and the extracted WAT. The following commands exited 0 from the repository root in the configured paper environment.

~~~sh
export TMPDIR=/private/tmp/pts-overlay-fit.xMd6av
bash pointfree-typechecker/etc/build-paper.sh
python3 "$TMPDIR/measure.py" pointfree-typechecker/typechecker.pdf
~~~

PyMuPDF opened and closed each panel, compared every Kotlin excerpt and all 36 highlighted WAT ranges to the source, and checked that code stayed inside its column. All 13 collapsed pages matched the previous PDF pixel for pixel at 72 dpi. In the expanded panels the 272 nonblank Kotlin lines took 272 display rows, down from 399. The 384 nonblank WAT lines across the selected ranges took 406 rows, down from 500. On page 5 the `inferTy` comparison took 12 and 24 rows, down from 18 and 35. Each of the 21 panels fits in one frame.

The build log, measurements and rendered examples are in `$TMPDIR/paper.log`, `$TMPDIR/verification.log` and `$TMPDIR/pointfree-typechecker/`. The PDF has SHA-256 `6887c299a118e824def020aaa05491efbf199401218ac1762cc8a13d7a382592`. [PDF](../../../../pointfree-typechecker/typechecker.pdf)

## Title and magnifier controls

LuaHBTeX 1.24.0 produced 12 pages and verified 21 toggles, all citations and five source attachments. PyMuPDF read all 21 Kotlin blocks and 36 WAT ranges back from the expanded panels. On the title page the date moved left by 33.88 pt, the width of eight monospace characters. A published fixture and an edited copy put the date at the same x coordinate. The published hash showed seven digits and linked to the full commit. The repository link stood alone on its footnote line, and the first author received the first symbol. All 58 shared extractor tests passed at `fb3135e`.

Firefox 161.0 clicked each magnifier twice at identical viewport coordinates. Each panel opened and closed. A second fixture exercised **Next**, dismissal from the second frame and reopening at the first. The browser test used single-page, fit-to-page view to keep every target in the viewport while PDF.js redrew the layers. Earlier continuous-scroll attempts lost a target during redraw, and one reused browser profile timed out at startup.

The following commands exited 0 in the paper environment. Logs and fixtures are in `/private/tmp/pts-typechecker-magnifier.RQQQlc`, including `paper.log`, `shared-tests.log`, `headers.log` and `inspection.log`.

~~~sh
export TMPDIR=/private/tmp/pts-typechecker-magnifier.RQQQlc
bash pointfree-typechecker/etc/build-paper.sh
python3 "$TMPDIR/check-presentation.py"
texlua pointfree-typechecker/etc/check-overlays.lua "$TMPDIR/multiframe/test.pdf" "$TMPDIR/multiframe/test.lkt"
/Applications/Codex.app/Contents/Resources/cua_node/bin/node "$TMPDIR/clicks.mjs" "$PWD/pointfree-typechecker/typechecker.pdf"
~~~
