# Open application on the descending pass tape


## Replaying a supplemental receipt

Extract `open-input.tar.gz` into an empty base directory. Extract the chosen `input-delta.tar.gz` into a second directory, then run `python3 extensions/restore.py BASE DELTA RESTORED`. The script checks every source hash against the frozen manifest. In `RESTORED`, activate the pinned toolchain and run `python3 worker.py`. The registered replay additionally runs `python3 registered.py REPO DUNE_BUILD/default` before `python3 worker.py --registered`. Each evidence archive retains the exact kernel commands, timestamps, exit codes, object hashes, marked reports, Dune results and both context summaries in the raw logs. [Restore script](extensions/restore.py) · [Pinned toolchain](../../../../../../../docs/DirectR-CI.md)
`OpenRun.from_open` takes the original ranked source window, an affordable earlier tower digit and the paid seed for the open application. It runs degrees `c,c−1,…,0` on `ap s fresh` and `ap labels fresh` at depth one. The seed carries the literal six-rule application certificate for that pair. EA derives the initial degree bound from the supplied cap and allocates a receiving original checker for the two scope rows. [Open theorem](../open/OpenRun.v) · [Seed packet](../../../../probe_entry/seed/entry/OpenState.v)

The result retains the numeric tape. Use `OpenRun.use` to read the receiving original checker, then `Iteration.open_final` to obtain the tape, its final physical digit and the bounded terminal packet. `Iteration.read_terminal` recovers the same proof number in the typing and label rows, the literal final subject and labels, the peak-zero cap, and the stopped-head deduction. Every step uses the output wires and pass count on that same tape. [Iteration](../Iteration.v) · [Physical edge](../Edge.v)

For a general paired seed, `EntryRun.previously_funded` starts at any earlier digit whose position and width satisfy the source budget. `OpenBase.from_open` allows any first pass position for which the last index fits. `OpenBase.after_source` starts after `814·l + 16384·m + 2048` reserved positions, given `m ≤ c+1`. `OpenBase.from_source_end` funds the open entry from the actual digits at the end of the source block and at the end of setup. [General seed](../EntryRun.v) · [Adjusted schedule](../open/OpenBase.v)

## Local proof obligations

The run is conditional on two independently stated one-edge deductions. Both take a positive degree, the earlier paid bank, the physical pass and its scopes, the new models, and the input paired certificate and cap. The earlier bank bounds every input width by the current digit `v`. [Local signatures](../Actions.v)

- `Actions.preserve_positive` is needed when the total pass count is positive. It must produce a paired proof in the fixed six-rule and label tables at the same context, classifier and grade. Its witness must fit the six-rule width.
- `Actions.lower_peak` must derive the outgoing cap at `k` for a pass at `Succ k`, with the same head bound. It may use the output paired proof. A positive-degree pass with count zero still needs this cap deduction.

At degree zero, `ZeroDegree.count` derives zero total count on every physical pass. At positive degree and zero total count, `ZeroCount.lower` also derives the decreased peak on the same cap table. Its induction follows the actual lambda body and both application children. The application’s zero flag pays for lowering its operator head. `StableAction.sufficient` restricts the second obligation to positive total count. [Degree-zero inversion](../ZeroDegree.v) · [Peak induction](../stable/ZeroCount.v) · [Local specialization](../stable/StableAction.v)

For a positive-count application of the principal identity lambda to a stable operand, `IdentityEdge.preserve` returns the original operand certificate at the result classifier and grade. Its proof number fits the previous digit and the count is exactly one. `IdentityCaps.frozen` also lowers the peak for a sort, variable or product operand. [Certificate transport](../identity/IdentityEdge.v) · [Cap transport](../identity/IdentityCaps.v)

Each step allocates raw and pass receivers at 1280 tower positions above `v`, six-rule typing at 1536, and label and cap receivers at 1792. The two 256-position differences pay the next query-width increase. All eight numeric bank fields and the new pass model fit inside the 2048-position slot. A uniform numerical bound for a newly constructed certificate on arbitrary positive-count passes remains part of typed preservation. [Allocation](../Receiver.v) · [Numeric inequalities](../Room.v)

## Terminal contradiction on the probe

`Readback.exclude` derives object-EA falsity from the written `OpenRun.result`. It opens the terminal digit and takes the six-rule certificate, subject, raw table and stopped-head deduction from that digit. `ProbeIndex.from_typing` supplies the original `Natural[0;0]` in the same table. For a final conversion, it opens the physical erasure of the target variable. [Terminal readback](../terminal/Readback.v) · [Zero index](../terminal/ProbeIndex.v)

`Readback.from_source` takes the ranked source window, the physical source-node budget and the source-end digit `z`. At that digit, source synthesis must furnish a closed six-rule proof of bottom at grade one, a label row for that same proof number, depth-zero scopes for both wires and their cap with head and peak bounded by the original source code. The five incoming widths fit `z`. EA obtains the setup digit, builds the depth-one application to the fresh variable, runs the passes and invokes `StoppedContradiction.exclude`. The two remaining local actions are typed-and-labelled preservation and cap descent on positive-count passes. [Source interface](../terminal/Readback.v) · [Seed data](../../../../probe_entry/seed/Seed.v) · [Terminal separation](../../../../terminal_separation/StoppedContradiction.v)

## Verification

On macOS, Rocq 9.2 compiled 19 modules afresh against 2,657 source-matched registered objects and closed all 17 marked reports for the original open-run root. It independently compiled the 12 pristine project modules from Git and recursively checked 150 libraries for that baseline. The candidate replay checked 2,875 libraries. Both context summaries contain only the upstream dependent functional extensionality axiom. The registered build passed after correcting the nested Dune loadpath order. The first standalone pristine compile needed the original library's implicit loadpath for unqualified imports. The evidence archive includes both earlier diagnostics. [Receipt](open-receipt.json) · [Commands, logs, object hashes and context](open-evidence.tar.gz)

The source archive contains all 2,676 frozen project inputs, including the marked probe. From an empty directory with the pinned toolchain active, extract the archive and run `python3 worker.py` for a source-only replay. The source-matched registered variant first runs `python3 registered.py /absolute/repo /absolute/dune-build/default`, then `python3 worker.py --registered`. The Linux worker accepted an isolated directory allocation. Automatic approval review rejected transferring the private source archive there, so this receipt covers macOS. The existing Linux receipts cover the earlier physical rounds and readback. [Frozen inputs](open-input.tar.gz) · [Hashes](SHA256SUMS) · [Linux rounds](../../verification/README.md)

| Supplemental root | Closed reports | Candidate libraries | Pristine libraries |
| --- | ---: | ---: | ---: |
| [Adjusted schedule and identity](extensions/receipt.json) | 9 | 2,887 | 150 |
| [Arbitrary zero-count descent](stable/receipt.json) | 5 | 2,020 | 150 |
| [Terminal contradiction](terminal/receipt.json) | 6 | 3,058 | 150 |

All three supplemental macOS replays closed their marked reports and matched the independently built pristine context. Each receipt directory contains the source delta and the exact commands, timestamps, exits, hashes and raw kernel logs.
