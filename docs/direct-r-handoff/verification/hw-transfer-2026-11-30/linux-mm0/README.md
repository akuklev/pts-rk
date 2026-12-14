# Hw universal transfer certificate on Linux

**PASS on 2026-11-30.** On `akuklev@100.94.101.11` (`l2hab`, Fedora 44 x86_64, Python 3.14.10, GCC 16.2.1), the rebuilt MM0-C accepted the 569,204,640-byte MMB against all 13,604 clauses of the independent fixed specification. The build and positive check exited 0 in 0.865 s and 3.271 s respectively. The positive run reached 266/1024 unify-stack entries and 90,578/131,072 heap entries. [Fresh verification report](verification-report.json)

All **61/61 distinct controls** exited 255 at the intended theorem. The raw logs contain 51 `unify failure at term` and 10 `expression mismatch` diagnostics. Five shared mutations give 66 suite memberships (33 remainder, 20 canonical-wrapper, 13 ea-model-hsd). After retrieval, all 63 step-log hashes matched the fresh report, and each negative run's specification hash, target and single diagnostic matched its archived recipe and expectation. The driver returned `PASS` and `universal_transfer_accepted=true`. [Raw Linux logs and report](linux-evidence.tgz)

The attached SSH run started at 03:45:02.568915707 UTC and reported completion at 03:48:32.870255489 UTC. Driver, log pipe and SSH all exited 0. The remote run directory was `/tmp/hw-linux-mm0.ZIs6VEdzlk`. The retrieved logs were available locally by 03:48:51 UTC. The completion log binds the report to SHA-256 `f5ed727c250635e5e74cbc432380283c415b039a5b62ea71ce76df9961cb5bae`. The tarball contains the environment, driver and completion logs, the verbatim report and all 63 build/check logs.

Two preliminary commands exited nonzero. The sandboxed SSH probe exited 255 with `Operation not permitted`; the authorized strict-host-key SSH connection succeeded. A local ZIP inventory display exited 1 on an integer-valued metadata field after the four part hashes and joined hash had passed. The completed profile comparison exited 0. The proof run had no timeouts, unexpected rejections or retries.

## Lineage

The input was `/Users/akuklev/Downloads/hw-universal-transfer-verification.zip` (135,314,967 bytes, SHA-256 `471e0966fe7d83127f82c2fd15543a35d1a2bd863439c3a38757e33a475cd3e0`). The four whole-development download parts matched the hashes, offsets and lengths in `hw-bundle-download-tools/hw-bundle-parts.json`. Their concatenation matched the supplied whole-archive SHA-256 receipt, `3962fead6c47193d6292131027a06364cb5873e4b3d9f79d43a097cc19891ef0`.

[The comparison](compare-profile.py) reconstructs the whole archive's verification profile from its indexed chunks and compares each byte directly with the standalone ZIP. All 251 paths and 576,451,087 logical bytes matched, including the standalone manifest itself. The certificate and historical independent audit also match the two hashes printed in §3 of the whole archive's `HANDOVER_TO_CODEX.md`. [Profile and member hashes](lineage.json)

## Verifier and acceptance conditions

The portable driver builds `gcc -O2 -DHIGHWATER main.c`. The 11 upstream file pins in the build receipt agree with the whole archive's `roots/vendor-mm0/mm0-c` index at the recorded MM0 revision `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`. The driver checks the exact upstream-to-configured diff. Only `UNIFY_STACK_SIZE` (256 to 1024) and `HEAP_SIZE` (65536 to 131072) change. The configured main opens the MMB read-only and invokes the parser and verifier. The build retains type, disjointness, unification and bounds checks, enables high-water diagnostics and omits both `BARE` and `NO_PARSER`.

The driver checks all 250 manifest-pinned files before and after C verification. It checks the ordered HOL28 foundation, pinned H18 and EA35 theory inventories, and 14 required clauses in the complete import-free specification. The three original mathematical endpoints retain their 3, 4 and 3 premises. The public wrapper checks S equivalence with an existential finite margin and the DoubleS forward theorem with output margin zero.

Each control has a pinned positive and negative full-specification hash. Its splice must preserve every byte outside the named theorem and reproduce the frozen negative clause. Each C run uses the same MMB. Acceptance requires exit 0 for the build and positive run, then exit 255 with one exact target-specific diagnostic for each control. A timeout, signal, parser error or rejection at another theorem fails the gate. The wrapper sets a 300-second timeout per subprocess. Inputs were extracted under a private Linux temporary directory, made read-only, and the driver ran with bytecode writes disabled and a fresh sibling output directory.

## Replay

With this evidence directory and the supplied ZIP accessible on a little-endian Linux host, set `evidence` to the absolute path of this directory and `archive` to the absolute path of the supplied ZIP. The only build tools used by the package are Python 3.11+ and GCC. The shell wrapper also uses Bash, Info-ZIP unzip and standard Linux utilities.

```sh
run=$(mktemp -d /tmp/hw-linux-mm0.XXXXXXXXXX)
cp "$archive" "$run/hw-universal-transfer-verification.zip"
(cd "$run" && bash "$evidence/replay.sh")
```

The authoritative fresh result is `$run/verification-run/verification-report.json`. Its steps include commands, exit codes, durations, full-specification hashes and raw log hashes. Temporary directory names, timings and a compiler-dependent binary hash can differ across runs.

To check the saved evidence and inspect the positive high-water log on Linux:

```sh
(cd "$evidence" && sha256sum -c SHA256SUMS)
tar -xzOf "$evidence/linux-evidence.tgz" verification-run/complete-result-original-C.log
```

To replay the independent profile comparison, set `downloads` to the directory containing the four original parts and the standalone ZIP. Run in a new working directory with 1.7 GB of free space.

```sh
cat "$downloads"/hw-formalization-whole-development.zip.part-00[1-4] > whole.zip
python3 "$evidence/compare-profile.py" whole.zip "$archive"
```
