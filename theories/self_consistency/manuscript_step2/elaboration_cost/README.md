# Native prices of source elaboration's conversion certificates

For any original explicit typing derivation `p`, `lift_written_bits` bounds the **sum of the binary lengths of every checked conversion certificate stored by** `ManuscriptSourceDecoration.Elaboration.lift_typing p`. The theorem quantifies over the supplied faithful telescope, grade and original formation proof. The sum traverses the actual six-rule judgment, counting each `convert` field and both children of `elim_app`. Each certificate contributes the bit length of the project's prefix encoding of its projected native `EqualityCode`. [ElaborationPrice.v](ElaborationPrice.v) · [Weight.v](Weight.v)

Take `N = ExplicitSourceSize.typing_size p` and `R = ExplicitSourceRanks.typing_literals p`, the existing measures of full-source mass and largest literal value. Let `h = source_height p`. This counts contributing original typing and equality rules along a longest path. Conversion descends into its original typing premise and equality premise. Application descends into both original typing premises. Define

```text
K = N · (8 + (32 + 2R) · N)²
Z = (128 + 8K)ʰ
```

The sum is at most **N · (1 + 96 · (N + 2Z + 1) · Z)**. This is one exponential in original source height with a polynomial base. `R` charges the numeric value of a written rank. The sharper `lift_conversion_budget` adds a separate price at each original conversion site. [ElaborationPrice.v](ElaborationPrice.v) · [WrittenSource.v](WrittenSource.v)

## Which calls contribute code

* **Tagged equality.** For an original equality `e` in scope `n`, use its equality mass and largest literal in the same formulas for `K` and `Z`, with `h = height e`. The individual certificate costs at most **1 + 96 · (n + 2Z + 1) · Z** bits. This covers all eight original equality rules and all corresponding contexts. Transitivity uses the actual reconstructed middle typing. Its tags are bounded inductively, including after substitution and a change of declaration. The endpoint typings and context alignments can vary independently without changing this upper bound. [TaggedPrice.v](TaggedPrice.v) · [SourcePayload.v](SourcePayload.v) · [WrittenSource.v](WrittenSource.v)
* **Classifier comparison.** For the separate classifier certificate `fst (Coherence.compare … p … q C)`, let `k` bound both `input_budget` values and the charged equality supplied by `C i` at every variable. Put `z = (4000 · (1+k)²) ^ compare_height p`. The certificate costs at most **1 + 96 · (n + 2z + 1) · z** bits. The height follows the returned code through the original left typing's lambda body, application operator and conversion premise. The inspected right typing is charged as an input. Every original equality helper is priced by a single exponential over its original equality spine. Each application charges the two codomain openings by the syntax weights of their bodies. [ComparisonPrice.v](ComparisonPrice.v) · [OriginalPrice.v](OriginalPrice.v)
* **Substitution and selectors.** Renaming preserves the charged weight. Substitution multiplies it by at most the largest supplied image weight, with a minimum multiplier of one. Congruence adds the weight of the surrounding constructor and sibling at each equality leaf. The Church product constructor, fourth selector and codomain projection have explicit polynomial prices in their inputs and body syntax weights. These proofs price the original helper definitions. [Weight.v](Weight.v) · [Operations.v](Operations.v)

## Boundary

The general comparison needs its context-alignment budget. `variable_unbounded` fixes both typings to the same newest-variable derivation in a singleton context. Padding just its supplied declaration equality makes the returned classifier certificate exceed any proposed weight. At a self-alignment each declaration instead supplies a single reflexivity certificate, with weight one plus the weight of its erased type. [ComparisonPrice.v](ComparisonPrice.v) · [Operations.v](Operations.v)

The checked identity `open_abs_price` gives `cost (open_abs n u) = 8 + 2 * term u`. The opening composes the native contraction with a reflexivity certificate transported along the equality of the substituted body and `u`. The cast preserves its weight. The application budget in `input_compare_bits` therefore depends on original syntax and the supplied declaration equalities. [Opening](../weak_head/TaggedSyntax.v) · [Price](Operations.v) · [Application budget](ComparisonPrice.v)

These theorems count written conversion fields. Runtime for constructing the Rocq proofs, serialization of the entire judgment and a bounded EA derivation of the source elaborator remain separate obligations.

## Replay

From the repository root run the following with a new output directory and the pinned local toolchain. The driver rebuilds the dependencies, checks the reported declarations and compares the recursive kernel context with a fresh pristine upstream build. Per-stage commands, times, exits and logs are written under the supplied directory.

```sh
python3 theories/self_consistency/manuscript_step2/elaboration_cost/replay.py /tmp/pts-elaboration-price-fresh
```

The fresh macOS replay checked 280 libraries. All eleven declaration reports were closed. The kernel context matched the fresh 150-library upstream build at `723cf2ec61c7`. [Receipt](receipt.json) · [Commands, logs and object inventory](kernel-evidence.tar.gz)
