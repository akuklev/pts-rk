# Original application equality, tag 14

`ApplicationEquality.application_equality_builder k` constructs the original scheduler packet whenever `795 ≤ k`. The rule reads the signed operator and argument children at physical slots 0 and 1. The output retains the original parent certificate code. The existing scheduler’s stride of 814 suffices. [Builder](../../../../theories/self_consistency/manuscript_step2/source_induction/ApplicationEquality.v) · [Scheduler interface probe](Probe.v)

The original substitution guard names `C = B[u]`. The operator child's product-formation certificate exposes the domain and family. The argument child's completed packet gives typings of both arguments, and its physical root gives the signed equality `u = u′ : A`. The left application uses original rule 6 at `C`. The right application first has classifier `B[u′]`. The formed-family comparison uses the annotated abstraction with body `B` and both beta steps to obtain `B[u′] = B[u] : U_b`, then converts the right application to `C`. The original source substitution separately constructs `C : U_b`. [Source guards and rule 6](../../../../theories/self_consistency/manuscript_step2/source_induction/ApplicationEqualityRows.v) · [Comparison, formation and physical readback](../../../../theories/self_consistency/manuscript_step2/source_induction/ApplicationEqualityTransport.v)

The comparison starts with base `iterate 400 Q` and uses slots 0 and 1. Its larger width is at most `iterate 500 Q`. Expanding the three projected rows into physical trees and writing the common original table costs at most `iterate 795 Q`. The packet contains two application typings at the named classifier and its formation at an actual source grade.

## Replay and integration

Compile the three new sources in the order `ApplicationEqualityRows`, `ApplicationEqualityTransport`, `ApplicationEquality`. On the Mac the installed load path records both the source-induction baseline used by the compatibility probe and the fresh three-module overlay. On Linux the ordered source plan names the 39 modules built above the November cache. Its comparison inventory records the installed objects and source digest matches. [Mac load path](mac-loadpath.json) · [Linux source plan](native-plan.json) · [November cache inventory](comparison-inventory.json)

Run `bash replay-linux.sh` from this directory with access to the pinned worker. It checks the three workspace sources against the archived build inputs, allocates a fresh worker directory, compiles the stored source closure, and runs kernel and dependency checks. The worker load path ends in `-Q <worker-directory>/native-src ''`. [Replay](replay-linux.sh) · [Source snapshot](sources.tar.gz)

## Linux verification

The pinned Linux worker compiled all 39 source modules. All five tag-14 assumption reports closed. The native kernel checked 130 libraries in this run, and exact native hashes matched previously checked objects for the other 4,443. All 96,473 direct import digests agreed. The kernel context matched pristine upstream. The build used the original rule tables and the November formed-family comparison recorded in the source inventory. [Linux receipt](linux-receipt.json) · [Commands, logs and object coverage](linux-evidence.tar.gz)

## Mac verification

The three fresh modules and the exact scheduler interface gave seven closed reports. The local audit covered 4,596 loaded libraries. It checked 107 directly across the two kernel passes and matched the other objects by hash against the pinned source-induction, certified-public-root and original parallel-digit inventories. Both kernel summaries matched the fresh pristine check. [Mac receipt](mac-receipt.json) · [Commands, logs and coverage](mac-evidence.tar.gz) · [Fourteen comparison sources rebuilt locally](mac-comparison-sources.tar.gz)
