# EA cut transfer and direct observer risk tests

Fresh Rocq 9.2.0 acceptance compiled four staged manuscript modules, two independent literal endpoint ascriptions, and two registered direct modules. Each track was checked on its original loadpath. Fourteen manuscript-track and eight direct-track declarations printed closed. Both kernel summaries agreed byte for byte with the fresh 150-library pristine baseline. The 787 and 318 library inventories overlap. Each object in each inventory was checked directly or matched by exact digest to the corresponding accepted predecessor or pristine build. Source snapshots, command lines, logs, manifests and the verifier were read back from the archive. [Receipt](receipt.json) · [Evidence](evidence.tar.gz)

To reproduce from the repository root with the documented pinned toolchain and the previous manuscript staging tree:

```sh
PTSRK_DEV_BUILD_DIR="$PWD/_build/nov30-source-pass-scope/build" bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/cut_reading/{Reading,SearchCost}.vo
python3 docs/direct-r-handoff/verification/cut-transfer/verify.py _build/finite-reflection-r9ljcjtr _build/nov30-source-pass-scope/build/default
```

The staged manuscript argument is the accepted build of the [finite-reflection verifier](../finite-reflection/verify.py). The verifier can reuse a newly generated pristine run with `--pristine-from`. The two independent positive ascriptions name the original annotated term and typing relation explicitly. The source tests include a genuine positive proof on both cuts and a false universal equality at every margin and axiom stage. Weekly estimates are recorded in the [roadmap](../../DIRECT-WITNESS-ROADMAP.md).
