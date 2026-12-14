# Native Hw encoding of the PTSrk checker sentence

`PTSHw.HWFormulaC.encoded_C` is the native formula `All (All (Not encoded_A))`. The matrix encoder consumes the transparent PTSrk definition `ArithmeticCheckerArithmetization.A`, including the entire predicate trace of the 81-clause checker program on `BottomQuery`. The first universal binds the proof number and the second binds the computation witness. Rocq proves `pi1_pred_sentenceb encoded_C = true` and `ea_double_superexp_source_checked encoded_C = Some source_2S`. The result is a closed formula of Hw's original functional EA signature. [Sentence and guarded translation](../../../../../theories/self_consistency/hw_transfer/HWFormulaC.v)

## Object-language agreement

`HWFormulaAlignment.matrix_alignment` supplies two actual Hilbert implications in `Hw.Theories.Provable TEA`, for every predicate matrix and every anchor. Its induction compares the functional encoding of PTSrk's `relativize D (embed p)` with Hw's `translate (ea_arithmetic_interpretation domain) (matrix p slot anchor)`. The initial slots represent the identity. Each recursive binder lifts them. The single domain premise supplies both native implications between `HWArithmetic.encode (domain_at D 0)` and `domain`. The proof transports that equivalence through every quantifier of the trace. [Matrix induction](../../../../../theories/self_consistency/hw_transfer/HWFormulaAlignment.v)

The integration endpoint for a local spelling of the native cut is

```coq
HWFormulaAlignment.source_2S_alignment D :
  formula_scope 1 D ->
  eamm_equivalent (HWArithmetic.encode D) double_superexp_cut_template ->
  eamm_equivalent
    (HWArithmetic.encode (relativize D ArithmeticCheckerArithmetization.C))
    HWFormulaC.source_2S.
```

Here `eamm_equivalent p q` is a pair of Hilbert theorems proving `Imp p q` and `Imp q p`. For example, after transporting a local deduction to a suitable unary domain and compiling it with the functional EA bridge, modus ponens with the first implication yields the exact formula required by the native 2S translator. The domain may be the reverse translation of the native template. The direct specialization `consistency_alignment` uses `ArithmeticCutCheckerTrace.consistency` and requires equivalence of the project's doubled tower domain at slot zero with the native template. Neither specialization needs a new matrix proof. [Sentence comparison](../../../../../theories/self_consistency/hw_transfer/HWFormulaAlignment.v)

## Predicate syntax

| PTSrk source | Hw native spelling before translation |
| --- | --- |
| Equality and order | `Eq x y` and `Rel2 0 x y` |
| Zero, successor, exponentiation graphs | `Rel1 0 x`, `Rel2 1 x y`, `Rel2 2 x y` |
| Addition and multiplication graphs | `Rel3 0 x y z`, `Rel3 1 x y z` |
| False | `Not (Eq anchor anchor)` |
| Implication, conjunction, disjunction | `Imp p q`, `Not (Imp p (Not q))`, `Imp (Not p) q` |
| Universal bounded by variable b | `All (Imp (le (Var 0) (Var (S b))) body)` at identity slots |
| Existential bounded by variable b | `Not (All (Imp (le (Var 0) (Var (S b))) (Not body)))` at identity slots |

Graph inputs precede their output. The anchor initially names the witness variable and is weakened under every binder. Its sole use gives a bounded contradiction in a signature whose well-formed terms are variables. The functional codec instead uses `Not (Eq zero zero)` for bottom. Hw Hilbert proves the equivalence by equality reflexivity. It also proves the double-negation conversions between PTSrk's relativized bounded existential and Hw's canonical spelling. `matrix_subst` proves capture-avoiding simultaneous variable replacement, including non-injective replacements. [Encoder](../../../../../theories/self_consistency/hw_transfer/HWFormulaCodec.v) · [Hilbert lemmas](../../../../../theories/self_consistency/hw_transfer/HWFormulaAlignment.v)

`matrix_standard` relates Hw's binary-natural valuations to PTSrk's unary-natural valuations. Finite bounded decisions justify the negative connectives constructively. The sentence theorem identifies standard truth of the native 2S source with `forall p, ExplicitBinaryProofs.proof_of_bottom p = false`. The native positive tree code decodes to exactly `encoded_C`. The kernel also confirms exactly **340,759,120** unshared Hw term and formula constructor occurrences in `encoded_C` under `SyntaxCodec.formula_size`. The proof counts graph expansions and trace clauses by recurrence. Neither this count nor the round-trip proof materializes a serialized certificate. [Standard truth and round trip](../../../../../theories/self_consistency/hw_transfer/HWFormulaC.v) · [Exact size](../../../../../theories/self_consistency/hw_transfer/HWFormulaSize.v)

## Verification and integration

The fresh local build from restored sources at working-tree HEAD `2990dd5527a4f6fad99f72a3fceb97a96f1209bd` compiled 108 source modules and one generated audit module in 36.66 seconds. Recursive VM checking covered all 109 compiled objects among 312 libraries in 17.11 seconds. All 19 marked `Print Assumptions` reports closed. The complete context footer matched a separate fresh build and recursive check of pristine `PTSrk.Ranks` at `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. Both footers list inherited dependent functional extensionality and empty unsafe categories. All four build and kernel commands exited zero. The archive includes the staged sources, object and input hashes, tool versions, precise commands, timestamps and logs. [Receipt](result.json) · [Acceptance archive](acceptance.tar.gz)

Two early conversion attempts on the concrete matrix exceeded a 20-second diagnostic limit, and an untimed development compile was interrupted at the same guard. Generic constructor lemmas now discharge the guard and formation before specialization. An optional attempt to compile the larger H semantic dependency separately on local Rocq 9.2 hit a generalized-rewriting anomaly in unchanged `Hw.HSetSemantics` at line 405. The accepted formula closure uses Hw's original 2S *source* translator. End-to-end H certificate verification is a separate scope. Diagnostic logs are in the archive.

The isolated Dune project binds the restored native source directory to `Hw` with qualified subdirectories, and the local files to `PTSHw`. For permanent integration, register the four `HWFormula*` modules beside `HWArithmetic` and provide the native dependencies. Include `HWFormulaAlignment` in the functional bridge audit. The project still needs the deduction of the checker sentence on the required cut, the domain comparison or transport feeding that deduction, and a checked proof packet for an executable transfer. H realization into the original PTS is a separate obligation. These changes are uncommitted. Replay from the repository root with a new directory. [Driver](replay.py)

```sh
python3 docs/direct-r-handoff/verification/hw-transfer-2026-11-30/formula/replay.py \
  /private/tmp/hw-formula-fresh
```
