# Original guard recovery for the six typing rules

Import `Guard` from `ManuscriptCompactRaw`. The argument order is

```coq
Guard.originals G V H W R U P b k a kind raw six dst room head kids old
  : TypingViews.premises G P (Succ U) (TypingProgram.original k a)
```

Here `raw` and `six` are the original donor and six-rule models at widths `W` and `V`. The receiver is an original model `dst` at width `U`. The selected instruction belongs to `TypingViews.types`. The caller provides its original vector, its old six recursive premises, and a bound `b` on each word of its seven-word head. Funding is `Le (iterate 188 b) U`. The proof uses the identical register assignment `a` in the old and new vectors.

| Original operation | Paid receiver and data used |
|---|---|
| Natural | 64 steps above a bound on the physical numeral code. The decoded value is bounded by the code. |
| Maximum | 64 steps above a bound on the two inputs. The old row selects the original left or right maximum clause. For ranks, one extra step covers the successor of a decoded grade. |
| Lookup | 188 steps above a bound on depth and the type context. The old six WF premise supplies an original context in an internally allocated model. Context and the actual lookup prove the strict index range. |
| Substitute at zero | 153 steps above a bound on depth, operand and codomain. The two physical typing children give the operand scope and the product classifier scope. Inverting the latter gives codomain scope under the binder. Original substitution recovery reproduces the given endpoint. |

`Bank.with_donor` allocates auxiliary services depending on the donor widths under arithmetic existential elimination. The destination charge depends only on the visible head. A conversion has an empty original vector. Installation of its recursive signed premise belongs to the six-rule consumer.

The local focused run freshly compiled Bank, Numbers, Typed and Guard with Rocq 9.2 and obtained six closed assumption reports. It directly checked the four new objects and the two upstream context roots against existing dependency objects. The resulting context matched the saved pristine upstream kernel footer byte for byte. The archive contains the exact source snapshot, commands, timestamps, exit codes and logs. The separate receipt records source, object and log hashes.

```sh
python3 theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/raw/verification/focused.py \
  _build/nov30-source-pass-scope/build _build/native-priced-main/evidence/upstream-kernel.log \
  --rocq "$HOME/.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq"
```

The registered single-job Dune target Guard.vo passed in 15 seconds. The command, timestamps, exit status and log are in registered.tar.gz.
