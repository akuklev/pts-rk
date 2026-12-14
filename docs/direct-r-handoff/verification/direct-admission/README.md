# Converted neutral operator and flat classifier size

The original source gives a variable the type `(λX:U₀. Π _:U₀.X) Uⱼ`. Conversion types that same variable at `Π _:U₀.Uⱼ`, so it can be applied to `U₀`. The construction supplies a genuine accepted certificate for every j. At j = 3, Rocq proves that **every descendant** of this particular source certificate has a conclusion different from the required product formation in the current context. The search fails closed if its fuel runs out. The actual formation has a separate original derivation. [Source, exhaustive check and reconstruction](../../../../theories/self_consistency/direct_witness/admission/Neutral.v)

A closed PTS program takes the source-code index and its structural generator. It reads the current context from the application, the rank of the argument from the β equality, and the context proof from the variable. It writes the two sort certificates, the extended context and the product certificate. Its output is β-equal to the code of the separately constructed original formation for every j. For executable replay, the three physical address reads are specialized on the accepted source. A separate theorem proves agreement with the unspecialized program whenever this specialization succeeds. Removing the application children makes specialization reject. [Writer](../../../../theories/self_consistency/direct_witness/admission/Formation.v) · [Specialization and negative control](../../../../theories/self_consistency/direct_witness/admission/Stage.v)

## Cost of the actual consistency classifier

The published formula has a branch with 46 bounded quantifiers. The original scanner embeds the compiled body twice at each quantifier. This gives a 64 TiB lower bound by counting syntax nodes alone. The sharper measurement counts the actual flat wire bytes for the rank, variable and binary constructors. The cost of the quoted program is affine in the number of forks of its first-order encoding. Each enclosing program clause has monotone cost, so a prefix of seven real checker clauses gives the following lower bounds on the **whole classifier**. [Branch count](../../../../theories/self_consistency/direct_witness/admission/Flat.v) · [Wire cost](../../../../theories/self_consistency/direct_witness/admission/Wire.v) · [Prefix comparison and checked integers](../../../../theories/self_consistency/direct_witness/admission/Prefix.v)

| Direct compilation of the published formula | Minimum bytes |
| --- | ---: |
| Original | 18,665,715,602,247,599,846,246,989,980,039,593,112,817,464,793 |
| One body occurrence per bounded quantifier | 106,095,582,193 |

The second compiler initializes its accumulator to true and visits indices 0 through the bound, inclusive. For every formula and represented environment its output is exactly the original Boolean observation. Its rank-five classifier admits a ground attacker at every accepted pair and at the ordinary positive proof control. Both byte bounds exceed the stock checker's unsigned 32-bit input length. A different binary encoding, a β-convertible spelling, or an independently checked shared representation needs its own resource analysis. The flat bounds concern neither normal-form size nor a theoretical lower bound for all direct consistency proofs. [Compiler correctness](../../../../theories/self_consistency/direct_witness/admission/Compact.v) · [Rank and specialization](../../../../theories/self_consistency/direct_witness/admission/Ground.v) · [Checker entry points](../../../../normsubst-typechecker/typechecker.wat)

## Verification

The 9 registered modules have 24 closed assumption reports. Four independent ascriptions pin the missing row, the program that writes that row, both byte bounds and the revised literal attacker. The kernel checked 12 libraries directly. The other 330 loaded libraries matched accepted object hashes. The resulting context matched the fresh 150-library pristine build. The verifier also checks the loaded library names against the earlier H/R and Hilbert exclusions. [Independent ascriptions](Inspect.v) · [Receipt](receipt.json) · [Source and verification archive](evidence.tar.gz)

Nine flat subject/classifier pairs went through the stock normalizing-substitution Wasm module. It accepted the closed neutral application at its true rank and rejected the wrong rank. It accepted the unspecialized reader at its dependent function type. The 522,338-byte specialized writer term and the independently built 1,087,052-byte expected formation had the same normal output hash. Changing the rank in the expected formation changed its hash. For a small bounded existential, both exact subject-length predictions matched the files, at 302,053 and 370,633 bytes. The wrong universe for that classifier was rejected. [Cases](Replay.v) · [Checker harness](check.mjs)

Run from the repository root in the pinned environment. Supply the actual registered build's `default/theories` directory. The verifier builds a fresh pristine comparison by default.

```sh
bash tools/check-rocq-dev.sh theories/self_consistency/direct_witness/admission/{Formation,Stage,Ground,Prefix}.vo
python3 -B docs/direct-r-handoff/verification/direct-admission/verify.py "$PWD/_build/rocq-dev/default/theories" --wat2wasm wat2wasm
```
