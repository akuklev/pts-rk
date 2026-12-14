# Four finite-diagram experiments

The updated paper separates the serialized positive proof, ground observation, symbolic binder transport and the canonical cut transfer. [Paper](../../../../internal-consistency/internal-consistency_upd.pdf) · [Proof audit](receipt.json) · [Archived source and checker logs](evidence.tar.gz) The final PDF has 23 pages, 37 verbatim listings and 96 verified badge links. Its first page rendered byte-identically to the original at 144 dpi. The subject and classifier from its attachment passed the stock Wasm checker. [Manuscript and artifact checks](manuscript.json)

| Test | Result | Remaining question |
| --- | --- | --- |
| Share sequent evaluations | Exact equality with the original ledger for every input. An arithmetic proof reuses its predecessor twice in every conjunction and then projects it. For 2,049 local rows on two sequent names and range 0–511, median CPU time was 76.551 ms original and 0.070 ms shared. The altered conclusion fails. | Cost of distinct sequents, generating the full ledger and discovering the ranges. |
| Constructive finite ranges | For any bounded matrix the original ground verifier at the explicit constant list returns exactly its ledger bit. The classical-rule conclusions (including arbitrary hypotheses) all pass at every range. This rule occurs, for example, in the Step 2 final signed query. | A common list must also validate the other inference occurrences. A true universal may have an instance outside a small range. |
| Changed binder and second dependent application | Both orientations type in the original calculus for symbolic typed inputs. The real accepted binary two-use example refutes a method transporting every rank-four raw-code family in either direction, already on its actual marked success row. A separate literal-bound argument excludes decoding arbitrary denoted result universes from a single quoted tree. | The proof family for lookup would have to respect typed conversion. No such general method was obtained from the two open rank-nine evaluation ports. |
| Restricted converse | At any single margin and stage, a closed inhabitant for an $n$-variable universal equation gives EA proofs on both cuts. The tuple 0 through $n-1$ separates different indices. External original-PTS canonicity discharges the contradiction. The classical parameter of ground absoluteness remains explicit. | Reflection for Boolean combinations, quantified bounded arithmetic and arbitrary canonical classifiers. |

Registered development and independent acceptance on their respective loadpaths:

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/diagrams_pilots/{SharedLedger,GroundFragment,BinderBoundary}.vo
python3 docs/direct-r-handoff/verification/diagram-pilots/verify.py _build/finite-reflection-r9ljcjtr _build/nov30-source-pass-scope/build/default _build/cut-transfer-review/CutTransfer
python3 docs/direct-r-handoff/verification/diagram-pilots/benchmark.py _build/nov30-source-pass-scope/build/default
bash internal-consistency/build.sh --updated
```

The optional manuscript loadpath supplies the accepted Hw and CutTransfer objects. The ordinary Dune build supplies original canonicity on compatible kernel objects. The verifier compiles all four new sources anew and compares their kernel assumption context to a pristine original build. The registered run was `run.38UNly` (exit 0). Both independent closures had zero uncovered objects. [Checksums of the inputs attached by the manuscript](badge-sources.json)

The benchmark times native OCaml 4.14.2 on arm64. Both functions are extracted from Rocq with machine integers. All arithmetic in these finite cases is within machine range. The runner alternates order and runs a full GC before each timed invocation. The ledger contains 1 axiom and 2 local rows per round. Each raw read quantifies over the specified finite range; the cached evaluator computes the two dictionary bits once. The sample intentionally maximizes reuse and measures a proposed range, excluding the ground-range search. Five paired readings per size are retained. [CPU measurements](benchmark.csv) · [OCaml driver](bench.ml)
