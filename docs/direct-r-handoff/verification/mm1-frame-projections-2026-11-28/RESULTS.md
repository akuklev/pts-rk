# MM1 private frame projections · 28 November 2026

The original snapshot was the live MM0 directory before editing. It matched Git revision `2990dd5527a4f6fad99f72a3fceb97a96f1209bd`. All 231 `.mm0` files, the Peano implementation, license and pin manifest matched byte for byte after editing.

One MM1 function now emits 178 private theorems for 18 frames in 15 client modules. Each call lists the existing names in field order. The function takes the binders and right-associated conjunction from the definition and builds each proof with Peano's projection and syllogism theorems. The common import through `DerivationTrace.mm1` keeps Peano's equality registration on a single import path. Nested frame unfoldings, partial selections and derived conclusions retain their explicit proofs.

## Independent checks

| Check | Original | Final |
| --- | --- | --- |
| Existing `mm0/check-correspondence.sh` on `MM0OriginalCompleteness` | compile -W, join, mm0-c all exit 0 | same, all exit 0 |
| `MM0CompilationRealizedInputs`, the remaining import-only root | compile -W, join, mm0-c all exit 0 | same, all exit 0 |
| Final certificates checked against original joins | | mm0-c exit 0 for both roots |
| Existing `check-mm0.sh` on the separate literal and compact presentations | | 5/5 driver stages and 4/4 nested compact stages exit 0 |

The union covers all 230 project module pairs, pinned Peano and the new implementation helper. Both correspondence runs checked source stability. The main certificate checks the two closed original six-rule typing equivalences with literal55 and compact52 derivability. The independent native encoding agreement is a separate Rocq result.

With each source directory as the working directory, the ordinary joined main specification was **964,880 identical bytes**, SHA-256 `c116d2901d0e68415ff6d6352817e086c0e8e7f12ae8b0a1c12826a737aa03f5`. The bare joins also matched, SHA-256 `fd5b5a7ba1c2c9ac668f465f150fd58f306a6d6eb961d78ef95bfb873c3eff99`. The second root's ordinary joins matched at `6e85ba2cfd00940a9268eb972eaa4401bbb87c7b8d0a1b02f278a57adb8821cd`. The driver's default joins embed its random temporary paths in generated comments.

The [MMU comparison](compare-mmu.py) checked the compiler's original and final declarations by name, visibility, binders, hypotheses and conclusion, plus public declaration order and definition bodies. All 2,993 public theorems (2,938 project, 55 Peano), 26,355 private theorem signatures, 3 sorts, 12 term declarations, 1,711 definitions and 54 local definitions matched. The 26 axiom declarations matched, and their ordered names matched upstream Peano. The sorted public theorem signature SHA-256 was `28203b4c13e49db57e8a8dacb9e0b188e4762ecefd585da45b33526e80575cea` on both sides. The corresponding axiom digest was `bb0cbc5b5b717ead8d5ab3db867efbcc2016a03268578b1ff0e81100b84b463c`.

## Changed paths and size

All implementation paths below are relative to `theories/CombinatoryLogic-rk/mm0/`. The 17 MM1 files together went from 3,133 to 2,650 lines and from 329,778 to 287,074 bytes, including the helper (+79/−562 lines, net −42,704 bytes). The main MMB went from 21,448,344 to 21,472,632 bytes (+24,288).

| Changed path | Private projections generated |
| --- | ---: |
| DerivationTrace.mm1 | import |
| FrameProjections.mm1 | shared function (new) |
| MM0ApplicativeBracketApplication.mm1 | 7 |
| MM0ApplicativeBracketGuards.mm1 | 10 |
| MM0ApplicativeBracketLeaves.mm1 | 5 |
| MM0ApplicativeCanonicalApplication.mm1 | 9 |
| MM0ApplicativeFlexibleApplication.mm1 | 10 |
| MM0ApplicativeProduct.mm1 | 12 |
| MM0ApplicativeProductGuards.mm1 | 4 |
| MM0ApplicativeRealizedApplication.mm1 | 9 |
| MM0ApplicativeRealizedClosure.mm1 | 6 |
| MM0ApplicativeRepresentationApplication.mm1 | 13 |
| MM0ApplicativeSClosure.mm1 | 12 |
| MM0ApplicativeSRealization.mm1 | 6 |
| MM0ApplicativeWeakApplication.mm1 | 8 |
| MM0SInputTyping.mm1 | 32 |
| MM0SubstitutionAssemblyFrame.mm1 | 35 |

The two evidence paths are `RESULTS.md` and `compare-mmu.py` in this directory.

## Reproduction

Both tools were built from `digama0/mm0@0d414c0bfdaaeb7fea571895127abc1fa5a3d956`. The downloaded archive had SHA-256 `bad5f5f4a45cd9ffae935274623a8f2cb0c7ec738ebe53ecb329a0d126fc452f`. Rust 1.90.0 ran `cargo build --release --locked --no-default-features` in `mm0-rs/` (exit 0, mm0-rs 0.1.0). Apple Clang 21.0.0 ran `cc -O2 mm0-c/main.c -o <temporary-directory>/mm0-c` (exit 0, 23 upstream format warnings and one linker alignment warning). Tool SHA-256 values were `6d26767e05ac2c6d9dcf51da9b8819c9d7c90dbe97b89845af150100b6226099` for mm0-rs and `31223a676b8446c539e75ca21886bf09dc659634175815c82f9b4c66b741810c` for mm0-c.

With those tools on PATH, run the following from the repo root. The correspondence driver runs in both the original and final trees. Set `original` to the baseline MM0 directory and `out` to an empty absolute scratch directory.

```bash
set -e
final="$PWD/theories/CombinatoryLogic-rk/mm0"
bash "$original/check-correspondence.sh"
bash "$final/check-correspondence.sh"
bash theories/CombinatoryLogic-rk/check-mm0.sh
for version in original final; do
  (cd "${!version}" && mm0-rs join MM0OriginalCompleteness.mm0 "$out/$version.mm0" &&
    mm0-rs compile -W MM0OriginalCompleteness.mm1 "$out/$version.mmu" &&
    mm0-rs join MM0CompilationRealizedInputs.mm0 "$out/$version-other.mm0" &&
    mm0-rs compile -W MM0CompilationRealizedInputs.mm1 "$out/$version-other.mmb" &&
    mm0-c "$out/$version-other.mmb" < "$out/$version-other.mm0")
done
cmp "$out/original.mm0" "$out/final.mm0"
cmp "$out/original-other.mm0" "$out/final-other.mm0"
mm0-rs compile -W "$final/MM0OriginalCompleteness.mm1" "$out/final.mmb"
mm0-c "$out/final.mmb" < "$out/original.mm0"
mm0-c "$out/final-other.mmb" < "$out/original-other.mm0"
python3 docs/direct-r-handoff/verification/mm1-frame-projections-2026-11-28/compare-mmu.py "$out/original.mmu" "$out/final.mmu"
```

Original and final correspondence logs, commands, hashes and exit codes are in `/tmp/pts-rk-mm0-correspondence.2rKX4a` (14:30:38–14:30:46 UTC) and `/tmp/pts-rk-mm0-correspondence.Nsemu7` (14:33:58–14:34:15 UTC). Additional root commands and timestamps are in `/tmp/mm1-projections.yTnEhV/{original,final}-extra-stages.txt`. The literal and compact runs are in `/tmp/pts-rk-combinatory-mm0.zn6xyt` and `/tmp/pts-rk-combinatory-mm0-compact.1CpO5L`.

The temporary tool fetches initially failed DNS inside the sandbox (archive exit 6, Rust toolchain exit 1, Cargo exit 101) and succeeded on the approved network runs. Development compiles `pilot.log` (101) and `pilot2.log` (1) exposed a local recursion binding and missing equality registration under a second Peano import branch. Explicit `letrec` and the common import fixed those failures. The corrected product pilot and both final roots compiled with zero MM1 warnings. No run timed out.
