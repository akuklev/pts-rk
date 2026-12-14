# Erasure of a checked substitution

`ManuscriptFixedSubstitute.Endpoint.construct` takes the original model of width `W`, its six-rule model of width `V`, `k ≤ n`, and the three written rows below.

```text
Code[n; u; w]       Code[Succ n; t; a]       Substitute[k; u; t; t′]
```

For any common upper bound `z` on `V` and `W`, the conclusion supplies a numeral `y ≤ iterate 1088 z`, a raw model of width `iterate 2112 z` containing `Substitute[k; w; a; y]`, and a six-rule model of width `iterate 2368 z` over that same raw model containing `Code[n; t′; y]`. The callback eliminates these locally constructed witnesses into a deduction in the original context. Taking `z = Add V W` discharges both width premises. [Endpoint](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/fixed/Endpoint.v)

`Induction.walk` covers all five physical `Code` clauses. Under a binder the parent code supplies the depth bound, and its original operand shift supplies the two operand bounds. Together they pay the before and after sums in `Donor.enter` at one fixed donor width. The product clause reconstructs both stored shifts and the dummy abstraction. The donor eliminates its auxiliary comparison models locally. The nine table numerals stored in the outer frame are each bounded by `iterate 2376 z`. `Prices.source_slot` compares this to `iterate 5760 z` for the same base. [Induction](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/core/Induction.v) · [Provider](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/fixed/Provider.v) · [Allocation](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/fixed/Allocate.v) · [Prices](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/fixed/Prices.v)

`ManuscriptErasedCutAgreement.Agreement.agrees` specializes the construction at cutoff zero and uses `ErasedCut.from_witness` to identify the caller’s erased result with the output of the third supplied `Code` row. `Agreement.at_digit` and `Agreement.from_frame` instantiate the 16-rule original equality induction with its β case discharged. Their registered theorem statements keep the source tree, numeral, and paid occurrence or frame premises. The handoff is a downstream Dune library of `ManuscriptUntaggedEquality`. [Agreement](../../../../../theories/self_consistency/manuscript_step2/erasure_operations/substitute/handoff/Agreement.v)

```coq
From ManuscriptFixedSubstitute Require Endpoint.
From ManuscriptErasedCutAgreement Require Agreement.
Check Endpoint.construct.
Check Agreement.agrees.
Check Agreement.from_frame.
```

## Registered build

The normal Dune build passed in `_build/nov30-source-pass-scope/build`. A fresh probe on its frozen objects printed all 13 declarations closed. The staged kernel check covered 2,512 loaded objects, including all 2,311 project modules. It directly checked 273 libraries and matched the other 2,239 by SHA-256 to the prior accepted receipts. Its context footer was byte-identical to the pristine footer. The archive includes the checked declarations, all project source and object hashes, the original Dune stanzas, the prior failed build on a stale endpoint, and the successful original-equality and final registered builds. [Receipt](registered.json) · [Logs and inventories](registered.tar.gz)

## Source-only replay

The package contains the 2,311 candidate source modules in 33 original logical namespaces, their path mapping and SHA-256 values, the seven audit roots and the pinned pristine sources. On a host with the pinned switch active, unpack into an empty directory and run the following there. The script builds both projects in fresh directories with the Dune cache disabled, prints all 13 declarations’ assumptions, recursively checks every root and compares the two kernel context reports. [Replay package](replay-sources.tar.gz)

```sh
python3 linux.py
```

The source-only run completed on macOS with the pinned switch. All 2,311 project sources rebuilt with the Dune cache disabled. The recursive kernel checked all 2,512 candidate libraries and all 150 pristine libraries directly. All 13 marked declarations printed closed and the two context reports matched byte for byte. The aggregate report lists the same Stdlib dependent functional extensionality declaration on both sides. The Linux host was unreachable during this run. [Cold receipt](cold.json) · [Kernel reports, object digests and stage logs](cold-evidence.tar.gz)
