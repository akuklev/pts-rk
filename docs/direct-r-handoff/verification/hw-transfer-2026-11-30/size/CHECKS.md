# Step 3 footprint for the PTSrk checker sentence

Hw's default text frontend cannot read even the predicate input to this Step 3 instance. Its canonical form occupies 2,454,393,402 bytes. The EA source and H target separately exceed the hard 65,536-byte v1 packet limit by the size of a single formula. These conclusions hold before charging any proof search, justifications or intermediate lines.

## Exact formula counts

The columns refer respectively to `HWFormulaC.encoded_C = All (All (Not encoded_A))`, `ea_double_superexp_translation encoded_C` and `full_nat_translation 0 encoded_C`. Both translations start at the same predicate input. Each translates both outer universals and every universal inside the matrix as `All (Imp domain translated_body)`, with its own interpretation of the domain and arithmetic graph relations. Equality keeps its two terms. [Accepted formula definitions and guard](../formula/CHECKS.md) · [Machine-readable counts](counts.json)

| Quantity | encoded_C | DoubleS, EA source | NAT0, H target |
|---|---:|---:|---:|
| Formula constructors | 234,953,246 | 5,064,537,901 | 20,704,064,058 |
| Term constructors | 105,805,874 | 4,881,792,887 | 11,531,653,664 |
| Total syntax nodes | 340,759,120 | 9,946,330,788 | 32,235,717,722 |
| Canonical S-expression bytes including one LF | 2,454,393,402 | 71,838,233,592 | 225,545,707,413 |
| Shortest grammatical S-expression bytes without LF | 2,113,634,282 | 61,891,902,804 | 193,309,989,691 |
| Text parser nodes | 838,150,578 | 25,635,948,596 | 79,620,457,295 |
| Text parser depth, root at 0 | 951 | 1,154 | 1,303 |
| Text parser decimal successor cells | 3,010,856,301 | 8,915,511,235 | 23,183,603,400 |
| Maximum variable index | 149 | 149 | 149 |
| v1 tree nodes, including tag and number atoms | 994,782,915 | 31,379,235,615 | 94,769,479,145 |
| v1 tree depth, root at 0 | 1,300 | 1,671 | 1,841 |
| Positive formula code, bits including leading 1 | 2,974,206,704 | 81,945,013,453 | 243,903,160,053 |
| Minimal big-endian formula code, bytes | 371,775,838 | 10,243,126,682 | 30,487,895,007 |

## Proof packet lower bounds

The explicit packet contains the target once. Each proof line contains its claim, and `Hilbert.check_last` gives `last_claim cert = Some target` for an accepted proof. Thus every accepted packet contains a second, structurally identical target. The bounds below charge only these two occurrences. They apply for any proof length and any choices of axiom tags or references. A complete proof's line count, time, memory and exact packet size are unknown for this instance. [Pinned Hilbert, proof codec and frontend sources](receipt.json)

| Minimum bytes from the two target occurrences | EA proof at DoubleS | H proof at NAT0 |
|---|---:|---:|
| Canonical proof text | 143,676,467,182 | 451,091,414,824 |
| Any grammatical text spelling of an accepted proof | 123,783,805,608 | 386,619,979,382 |
| Minimal v1 binary packet | 20,486,253,364 | 60,975,790,014 |

Canonical text charges two standalone formula sizes less their final LFs. Shortest text removes one space before each parenthesized child and keeps the required separator before each decimal field. A formula tree with `s` constructor occurrences has `s−1` child edges. The binary lower bound for a formula of positive code bit length `b` is `ceil((1+2*(b−1))/8)` packet bytes. Each embedded tree contributes its payload and the packet has a leading 1. In particular the NAT0 formula code as a natural number lies in the interval from `2^243903160052` inclusive to `2^243903160053` exclusive.

## Frontend budgets and actual proof comparisons

The shipped text reader defaults to 4,194,304 bytes, depth 256, 200,000 parser nodes, 2,000,000 decimal successor cells and 2,000 lines. Each of the three individual formulas exceeds the first four limits. Their variable indices fit the individual numeric limit of 65,535. The binary reader caps container size at 65,536 bytes and tree depth at 4,096. Each isolated formula fits its depth limit and exceeds its byte and node limits. The binary preflight also charges numeric tag atoms and reuses the numeric-cell budget. Binary decoding reapplies text checks. These comparisons use the defaults and the uncompressed shipped grammars. [Pinned CLI inputs](receipt.json)

The existing checked 12-line example occupies 80,933 raw EA text bytes and 29,719 raw H text bytes. Traversing its actual packet trees gives 11,505 and 3,886 v1 bytes respectively. The checker and translator commands for this sample are preserved with the controls. Hw's separate consistency pilot reports 2,278 original-EA lines, 12,184,278 raw text bytes and an independently counted 1,878,388 v1 bytes. The universal-transfer MM0 proof itself occupies 569,204,640 raw MMB bytes. Each comparison concerns a distinct proof with its own target. [Sample and control results](counts.json) · [Pilot measurements](../../../../../_build/hw-nov30/work/roots/repository/docs/CONSISTENCY_FOUNDATIONS.md) · [Fixed-specification MM0 check](../linux-mm0/README.md)

## Method and checks

The run extracts the actual checker program trace on `invoke BottomQuery [Var 0]` from the accepted formula build. The OCaml adapter interns arithmetic terms and implements structural renaming and the original term bound on their children. The counter follows `ArithmeticTraceSyntax.flatten`, `ArithmeticTermGraphs.graph` and `HWFormulaCodec.matrix`. At trace depth `d` under `k` additional graph binders the slot for input variable `i` is `i + [i ≥ d] + k`. The bound variable for the witness is at `d+k`. It uses fixed constructor contexts for the unary and binary graphs, adding every occurrence of each child and taking the maximum child depth with its path offset. The actual input used 6,203 distinct arithmetic terms, 3,775 trace constructor occurrences, 50,757 memoized graph states and 36,015 stored predicate nodes. [Trace extraction](replay/CensusInput.v) · [Counter](replay/count.py)

The two sets of seven relation and domain templates come directly from the shipped extracted interpretations. The census accounts for the multiplicity of each free slot and its intervening binders. Instantiation adjusts decimal digit widths, binary natural widths and numeric cells at each occurrence. Each printed list charges two parentheses, its name, one space per argument and the argument payloads. A binary fork charges one bit plus its two child payloads. An atom charges its marker plus one bit for zero or twice the bit length of a positive natural. These recurrence results assume the pinned extraction mappings, translations and codecs. The total input AST count is independently kernel-proved. The remaining full-instance counts are executable recurrence results. [Extracted templates](replay/templates.ml) · [Input and object hashes](receipt.json)

Rocq 9.2 checked the closed statement `N.of_nat (formula_size HWFormulaC.encoded_C) = 340759120%N` using the accepted theorem. On the small literal graph fixture, Rocq also checked the tuple of syntax size, wire nodes, wire depth and positive code bit length equals `(161,459,76,1279)`. Both assumption reports are closed. A separate comparison covered seven atomic cases in each of the three modes, including variable indices 9, 99 and 128 under binders. The recurrence matched the actual extracted codecs on all 21 cases and matched the CLI's 70-, 8,032- and 2,881-byte formula files. [Kernel controls](replay/CensusControl.v) · [Codec controls](replay/controls.ml) · [Logs, input tables and small CLI fixtures](controls.tar.gz)

The fresh local run completed all 13 stages with exit 0 in 4.80 seconds under a 45-second limit per command. A preliminary expansion reached the counter's local storage limit. The final graph recurrence counts the fixed graph contexts directly. All three large formulas and both proof packets were counted without emitting their expansions. The footprint test constructed no Step 3 proof. [Stage commands, times and exits](stages.json) · [Receipt](receipt.json)

## Replay

From the repository root, with the restored Hw repository, sample and formula acceptance objects present, run the following. The driver creates its own fresh directory under the supplied scratch parent. Set `FORMULA_OBJECTS` to an equivalent accepted `adapter-build/default` tree if the original temporary build has expired. [Driver](replay/run.py) · [Formula build replay](../formula/CHECKS.md)

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/size/replay/run.py _build
```

The arithmetic and both translations can also be recounted from the retained tables with Python alone. The small codec observations and CLI formula files are included. The reported fixture path depends on the replay directory.

```sh
evidence="$PWD/docs/direct-r-handoff/verification/hw-transfer-2026-11-30/size"
work=$(mktemp -d "$PWD/_build/hw-size-recount.XXXXXXXX")
tar -xzf "$evidence/controls.tar.gz" -C "$work"
cp "$evidence/replay/fixture.dag" "$work/"
(cd "$work" && python3 "$evidence/replay/count.py" example01)
```
