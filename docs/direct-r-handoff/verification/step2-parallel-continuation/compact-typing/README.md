# Compact paired six-rule typing

`ManuscriptCompactEntry.Endpoint.at_receiver` copies the identical paired row `n,D,E,c,s,h,A,g` into receiving raw, six-rule, and label models. Its donor premises are the three models and their paired row. The seven numbers `n,D,E,c,s,A,g` must fit in `z`. The receiving raw and six widths must cover `iterate 512 z`, and the label width must cover `iterate 30 z`. The price is independent of the donor tables and the label number `h`. [Entry proof](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/entry/Endpoint.v)

`Endpoint.construct` allocates all three tables at width `iterate 512 z` and returns them with that same paired row in a bounded existential. `Endpoint.universal : derives [] sentence` pays for the seven fields with their encoded tuple. `Packet.use` opens the bounded result for a downstream deduction. [Packet interface](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/entry/Packet.v)

`ManuscriptCompactPassInput.Wires.from_row` bounds both output wires of the actual operand pass by `Exp (Exp z)` from the two input scopes at width `z`, the pass and its raw service. `ManuscriptCompactDonor.PassOperand.from_pass` combines this bound with the actual processed typing and paid donor tables to derive `Initial.initialized p L n t`. Its two further price premises are `n ≤ Succ (p 0)` and `Exp (Exp (Exp z)) ≤ Add (p 30) n`. [Wire theorem](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/pass_input/Wires.v) · [Donor theorem](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/donor/PassOperand.v)

## Main acceptance

On macOS, pinned Rocq 9.2 checked all 31 frozen target modules from nine namespaces. All 43 marked declarations closed under the global context. The kernel checked 227 of the 3,164 loaded objects directly. Each of the remaining 2,937 matched an accepted object byte for byte by SHA-256. A fresh build from pristine revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e` recursively checked 150 libraries and returned the identical kernel context. [Receipt and exact selectors](receipt.json)

The frozen archive contains 2,963 project sources and the nine target Dune registrations. The evidence archive records the SHA-256 and coverage of each object, the source freeze, actual commands, exit codes, logs, fresh probes and pristine context. Both archives passed member-by-member readback. [Frozen sources](sources.tar.gz) · [Execution evidence](macos-evidence.tar.gz)

To repeat the main audit with a registered Dune build of these sources, run the following from the repository root. The command writes to a new scratch directory and reads the registered objects. [Audit script](audit.py)

```bash
audit=docs/direct-r-handoff/verification/step2-parallel-continuation/compact-typing
scratch=$(mktemp -d "$PWD/_build/compact-recheck.XXXXXXXX")
tar -xzf "$audit/macos-evidence.tar.gz" -C "$scratch" scope.txt source-freeze.json
python3 "$audit/audit.py" pristine "$PWD" "$scratch"
python3 "$audit/audit.py" candidate "$PWD" "$scratch" \
  --source-list "$scratch/scope.txt" \
  --default "$PWD/_build/nov30-source-pass-scope/build/default"
```

## Hit and binder clients

`ManuscriptCompactHit.Children.at_hit` returns the compact packet for either physical child of a firing application, given the site, incoming funding, the child's processed paired typing and the bound on its certificate key. `Reserve.with_middle` obtains the intermediate digit from the tower segment and the two enclosing digits. `Active.enter` transports an initialized operand under one real raw shift in the existing receiving pair. The binder handler `ManuscriptCompactBinder.Branch.deduct` takes the explicit `Branch.access C` service, which supplies the lookup site, erasure and classifier shift, field bounds, and receiving widths for the three writes. [Hit children](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/hit/Children.v) · [Binder service and theorem](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/binder/Branch.v)

A second frozen check covered 16 additional target modules and closed all 30 assumption reports. It checked 44 objects directly and matched the other 3,172 of its 3,216 loaded objects to accepted SHA-256 digests. Its kernel context matched the same fresh pristine run. The supplemental archive supplies 54 project source files, including every newly selected target. [Supplemental receipt](hit-binder/receipt.json) · [Source supplement](hit-binder/sources.tar.gz) · [Evidence and exact commands](hit-binder/macos-evidence.tar.gz)

## Prepared deletion walk

`ManuscriptCompactHit.Prepared.from_window` opens a compact incoming packet on an actual tower segment. Given the first and last digits and `Reserve.following i ≤ ht`, its continuation receives the same paired judgment and a bank of ten actual table codes, each bounded by the last digit. `Prepared.run` derives `Invariant.goal p x` from that bank, the old typing judgment, an ambient deduction of `subst_formula p S`, and the two services `Branch.access (Six.setup S)` and `Six.operand S`. [Exact statements](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/hit/Prepared.v)

The final supplement covers `hit/{Joint,Shared,Prepared}` and `allocation/{Tables,Schedule,Endpoint}`. All nine assumption reports closed. The kernel checked nine objects directly, including the six frozen modules. The remaining 3,190 of its 3,199 loaded objects matched accepted SHA-256 digests. Its context matched pristine. Archive readback verified all six source files, both Dune registrations, and the receipt hashes linking the final supplement to both earlier runs. [Final receipt](prepared/receipt.json) · [Frozen source supplement](prepared/sources.tar.gz) · [Kernel log and execution evidence](prepared/macos-evidence.tar.gz)
