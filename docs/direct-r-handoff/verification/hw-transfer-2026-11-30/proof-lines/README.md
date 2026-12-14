# Shared Hilbert proof lines

A caller supplies the theory, a table of formulas and the target formula's ID. A certificate supplies additional formulas and chronological proof lines. `pinned_agreement` proves that successful replay gives `Hw.Hilbert.check (axiom_formula T) (map (expand_line db) lines) phi = true` when the caller's root denotes `phi`. The proof preserves each submitted line's claim, axiom tag and reference. `pinned_packet` applies the original `check_code_encode` to that expansion and obtains acceptance at the literal numerical v1 checker. Both theorems are constructive. [PinnedReplay.v](PinnedReplay.v)

## What the replay checks

- Each positive formula ID is assigned once. An implication, negation or universal node refers to earlier IDs. A leaf contains an ordinary Hw formula. The table computes the tree denotation and its theory-language bit once per node. In the extracted implementation, compound nodes retain pointers to their children. [FormulaTable.v](FormulaTable.v)
- A proof line contains a conclusion ID and one justification. The first proof line has reference 1 in the shared format and index 0 in Hw. MP takes the earlier implication first, then its antecedent. Gen takes an earlier body and requires the exact universal node. The replay checks every line, including unused lines, and requires the last claim to have the caller's target ID. [Replay.v](Replay.v)
- For K, S, classical implication and universal distribution, the replay matches the fixed schema on IDs and checks the cached signature bit. `schema_raw` identifies each skeleton with Hw's `raw_axiom`. `axiom_lookup_agrees` proves success implies `axiom_formula T tag = Some claim` for every supported case. Other tags invoke the original lookup, including its signature, theory and boundedness guards. Formula parameters of vacuity, instantiation, induction and separation can also be supplied by ID. [AxiomLookup.v](AxiomLookup.v)
- A proof may refer to target-table entries and add its own entries. An absent target root, duplicate ID, forward formula edge, future proof reference, or attempt to replace a target-table entry fails. Equal subtrees assigned different IDs can cause a valid ordinary step to fail the ID comparison. Producers should intern equal nodes and expose the `ImpIds` and `AllId` constructors used by the rules. The supplied importer does this using structural keys and exact key equality. [PinnedReplay.v](PinnedReplay.v) · [File adapter](lines_cli.ml)

## Verified examples

| H proof | Ordinary proof text | Separate shared target | Shared proof | Exact comparison |
|---|---:|---:|---:|---|
| Twelve-line zero-margin sample | 29,719 bytes | 48 nodes, 821 bytes | 4 extra nodes, 266 bytes | All 12 original lines and target |
| Bundled successor-nonzero example | 291,257 bytes | 55 nodes, 925 bytes | 293 extra nodes, 9,901 bytes | All 226 original lines and target |

The second example exercises 104 MP steps, 10 generalizations, 50 K instances, 41 S instances, 10 classical instances, 10 actual quantifier instantiations and one equality reflexivity instance. The acceptance driver derives the expected literal target from the bundled predicate with `hw-translate nat-target 0`. For both fixtures, the runtime comparison checks the expanded records against the original records and then runs the original Boolean proof checker. The shared byte counts are for the plain-text files without compression. [Sample target](sample.target) · [Sample proof](sample.lines) · [Measurements](acceptance.json)

The kernel also evaluated a four-line H proof starting with genuine H extensionality. Both its ordinary proof and its numerical v1 packet pass. Reversing the MP references makes both the shared replay and the numerical packet fail. Other controls cover theory-specific axioms, a false language guard on K, missing IDs, invalid unused lines, a self-reference, duplicate target IDs, and a mismatched external target. [Examples.v](Examples.v) · [Runtime controls and logs](evidence.tar.gz)

A separate four-line replay uses a side formula obtained by duplicating its child at each implication node. Rocq evaluated 40 such layers. The extracted checker accepted 2,048 layers in 0.011 seconds including process startup in this run. Its files totalled 43,984 bytes and its side formula represents $2^{2048}$ occurrences of the original atom. This measures the ID-based case for K, MP and Gen. [Measurements](acceptance.json) · [Stage timings](evidence.tar.gz)

## Applying this to Step 3

1. Bind the caller's H target table to the exact `full_nat_translation 0 HWFormulaC.encoded_C`. The interface is `target_value TH prefix root = Some phi`. The separate PTS formula plan can supply syntax for this step. Its binder environments, relation arguments, and target-root identity must survive conversion to this table. [PTS formula work](../sharing/README.md)
2. Supply concrete chronological H lines for that root, with all schema parameters and references. The zero-margin transfer theorem gives existence from the required Step 2 EA proof. Its exhaustive-search fallback has no practical cost bound. A feasible producer or an explicit candidate remains necessary. [Step 3 transfer](../native-transfer/PTSTransfer.v)
3. Measure the actual axiom mix and shared candidate. The four optimized logical schemata and MP/Gen inspect a fixed number of IDs with binary trie lookups. Literal leaves and the remaining schema checks use the upstream syntax operations. In particular, capture-avoiding substitution and subsequent full formula equality can revisit a shared subtree many times. Large instances of these operations may need memoized implementations with agreement proofs. The concrete candidate's line count and resource use remain unknown.

The proved numerical agreement is available without writing out the expanded packet. Goodall's lower bound of 60,975,790,014 bytes still applies whenever the ordinary H v1 packet at the PTS target must be serialized. The PTS-target H derivation remains open. [Footprint calculation](../size/CHECKS.md)

## Running the checks

From the repository root with the restored Hw workspace and the project Rocq switch installed, use a fresh scratch directory.

```sh
files=docs/direct-r-handoff/verification/hw-transfer-2026-11-30/proof-lines
scratch=_build/hw-nov30/proof-lines/replay
python3 "$files/run.py" "$scratch"
"$scratch/proof-lines" check "$files/sample.target" "$files/sample.lines"
```

The target syntax is `(target1 THEORY ROOT ((ID NODE) ...))`. Proof syntax is `(lines1 ((ID NODE) ...) ((CLAIM-ID RULE) ...))`. IDs and references are positive decimal integers. Nodes are `(leaf HW-FORMULA)`, `(imp LEFT RIGHT)`, `(not BODY)` or `(all BODY)`. Rules use `(ax HW-AXIOM-TAG)`, `(mp IMPLICATION-LINE PREMISE-LINE)`, `(gen LINE)`, or an ID-based schema such as `(k P Q)`. The file adapter uses Hw's original parser for the literal payloads and its existing S-expression input budgets. The extracted checker operates on the parsed tables. The file parser and extraction toolchain are part of the runtime trust boundary for checking external bytes. [File adapter and schema grammar](lines_cli.ml)

The fresh Rocq 9.2 and OCaml 4.14.2 run rebuilt six Hw modules from archive-index-verified sources. It compiled five proof roots and the extraction root. All 39 transitive assumption reports closed. Recursive `rocq check -bytecode-compiler yes -o` checked 227 libraries for the proof roots. Its kernel footer matched the 168-library pristine `Hw.ProofCode` check, with zero axioms, unsafe fixpoints, assumed positivity or type-in-type dependencies. The extracted CLI used the unchanged bundled `certificate_io.ml` and Hw's comparison datatype mapping. The run covered 35 stages with the expected exits. [Acceptance, source pins and object hashes](acceptance.json) · [Raw logs, commands and timestamps](evidence.tar.gz) · [Replay driver](run.py)
