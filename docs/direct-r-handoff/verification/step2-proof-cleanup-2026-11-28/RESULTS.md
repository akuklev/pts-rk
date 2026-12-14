# Step 2 proof-source cleanup, 28 November 2026

The comparison starts with the working tree on main at `2990dd55`, including the receiving session’s uncommitted proofs. It counts maintained source, including comments and whitespace. Throughout the cleanup the high-grade application and beta obligations remain the two inputs to the consistency theorem. [Exact target](../../../../theories/self_consistency/ArithmeticFusedOuterSourceHigh.v)

| Production source | Files touched, including new files | Net lines | Net bytes |
| --- | ---: | ---: | ---: |
| Rocq | 1,622 | −1,335 | −121,005 |
| MM1 | 17 | −483 | −42,704 |

The figures exclude Dune registration and verification evidence. The main compiled MM0 certificate grew by 24,288 bytes. [MM1 comparison, frozen specification and checker results](../mm1-frame-projections-2026-11-28/RESULTS.md)

## What changed

- Shared two tactic implementations across 1,484 modules. There were 1,154 copies of right-nested conjunction projection and 648 copies of transport followed by rewriting. The match required the same sequence of tactic operations up to whitespace and bound-variable names. Scoped imports preserve the `field`, `get` and `lift` spellings at existing call sites. The remaining local spellings delegate to the shared definitions. Tactics with other search orders or side effects keep their own implementations. [EA proof tactics](../../../../theories/self_consistency/EAProofTactics.v)
- Derived structural formula laws from local atomic laws in the ranked zero-replay and weak-target families. Another 301 block proofs in 135 modules now use the same renaming/substitution code for the quantifier and its lifted variables. Callers still name their body laws and any parameter-specific rewrites. Across the affected files, a static closure comparison found that each new import path ends in the two helper modules or in a module that client already reached. [Formula tactics](../../../../theories/self_consistency/EAFormulaTactics.v) · [Ranked family](../../../../theories/self_consistency/ArithmeticFusedZeroReplaySyntax.v) · [Weak target](../../../../theories/self_consistency/ArithmeticWeakTargetCodeSyntax.v)
- A paid window and its funding now give one common syntax-capacity theorem for every row through 432. The raw input is the 409-row specialization. The shifted and contractum clients use row 430. Both physical-beta theorems share one section for the site, original typed input and resource evidence. Each supplies its own classifier read. The public callback remains named `lower` in both. [Capacity](../../../../theories/self_consistency/ArithmeticDevelopedCompactPackage.v) · [Firing rules](../../../../theories/self_consistency/ArithmeticDevelopedPaidCopyClock.v)
- Registered the two existing changing-callee modules in the ordinary Dune theory and its audit. The added selectors cover the two-site composition and its original caller. [Caller link](../../../../theories/self_consistency/ArithmeticDevelopedEnclosingCallerLink.v)

## Pilot compilation cost

Four paired compilations per version and family used the same pinned compiler and dependency tree, alternating the two versions in ABBA order twice. Median compiler CPU time with `rocq compile -time` rose from 1.275 to 1.317 seconds for the ranked family and from 1.007 to 1.070 seconds for the weak target. A concurrent Dune build makes elapsed times noisier. The scoped automation reduces proof text and adds a small compilation cost in these two examples.

## Verification

The independent MM0 checker accepted both final certificates against their original joined specifications. The original and final relative-path joins of the main specification both hash to `c116d2901d0e68415ff6d6352817e086c0e8e7f12ae8b0a1c12826a737aa03f5`. A second run reproduced the public and private MMU signature comparison and both binary checks. Actionlint 1.7.12 passed on the repository workflow. [MM1 commands and tools](../mm1-frame-projections-2026-11-28/RESULTS.md)

The pinned Linux build passed the complete `@theories/self_consistency/audit` alias. A separate audit imported the named roots plus every edited module and printed all 1,420 selected declarations as closed. Rocq recursively checked 5,470 libraries. Its kernel context summary matched pristine revision `723cf2ec` byte for byte, including dependent functional extensionality. All 6,057 compiled source files other than the generated audit matched this checkout. The generated audit was checked against its recorded hash. [Commands, hashes, timings and kernel reports](checks.json)

Rocq compiled seven pre-cleanup files in a fresh namespace and checked that 19 final results inhabit their original types. All 19 printed closed assumption reports. Rocq’s argument declarations for `at_firing` and `at_argument` also matched in order, spelling and scope. The authoritative comparison ran in `compatibility-verified`, with its own proof objects and logs.

The Mac incremental run reached its two-hour limit. Its cache-backed retry was interrupted after Linux completed the full audit and the same six focused targets. The Mac cache retains the modules it finished. Early local experiments exposed a qualification error and an out-of-scope hint. A separate comparison attempt encountered incompatible cached imports. The fresh namespace comparison used one coherent final dependency tree. The first exploratory Linux launcher had a Python syntax error before invoking Rocq. Two preliminary compatibility processes later shared a temporary output directory. The archived comparison was repeated independently in a new directory.
