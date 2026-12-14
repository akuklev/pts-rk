# Finite tables and rank-one erasure in Step 2

One closed certificate of the actual sixteen-rule source obstructs a single finite compositional table that validates every tested open judgment at all admitted valuations, respects typed beta at the tested lambdas, and interprets the literal Bottom as empty. The table may be chosen after seeing this certificate and its supplied tower. The obstruction holds for every finite numerical cap on the values in rank-one fibres. For a decidable table, bounded search returns a value in its interpretation of Bottom. [Single-certificate theorem](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/SingleCertificate.v) · [Numerical table and bounded witness](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/FiniteHenkin.v)

## Why a finite bound fails

Write $D$ for the interpretation of $U_0$. Original sort typing gives $D$ as a member of its own decoded fibre, and gives the code for $U_1$ as another member. If those codes coincide, the formation of $\Pi X:U_0.X$ puts the code for Bottom in that same fibre. Emptiness of Bottom then makes its code distinct from $D$. Thus the proof obtains two distinguishable inputs in either case. Membership here is a decoding relation on numerical values.

For a code $X$ in $U_1$, write $R(X)=\Pi d:U_0.X$. The literal product rule gives $R(X):U_1$ again because $\max(0+1,1)=1$. A list of distinct values of $X$ gives an equally long list of distinct constant functions in $R(X)$ by evaluating each at one admitted input. Given a function $f$ in $R(X)$ that distinguishes the two inputs, $f$ is a further value outside that list. The term $\lambda d.\lambda e.f(d)$ preserves this distinction for the next step. A typed projection starts the induction. For every $k$ the proof constructs a rank-one code and a duplicate-free list of $k$ values in its fibre. This uses only the denotations of the indicated lambdas and their typed beta equations. [Rank-one growth proof](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/FiniteHenkin.v)

The model hypotheses specify a fixed universe code per sort, a product code determined by domain and fibre, numerical application, and membership. Lambda codes may inspect the original annotated syntax and the environment. Membership soundness and beta are required only for tests and admitted arguments. There is no fullness or eta premise. A single bound on all rank-one values suffices for the contradiction. The finite-list version assumes an exhaustive external list, and the tower corollary uses the project's exact numerical function `Bounds.tower (source_number / 2) 2`.

## Connection to the checker

All fourteen tests have derivations in `ExplicitJudgments.typ` and project to the original `Typing.typ` with `Ranks.RankSorts`. Each open test is closed by abstracting its original context. A typed beta equality puts that closed proof in its fourth premise. Symmetry, transitivity and conversion collect these premise trees under one closed derivation of `Bottom : U₁`. The occurrence theorem follows the actual premise lists of `ExplicitProofChecker.node`. The binary decoder recovers the very same quoted tree. Both checker verdicts are proved symbolically, including `proof_of_bottom source_number = false`. Any hypothetical derivation of `t : Bottom` can also carry this whole subtree by reflexivity and conversion while preserving its subject and successful Bottom verdict. [Tests](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/RankOneTests.v) · [Assembly and verdicts](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/SingleCertificate.v)

## Dependent application and bounded EA

The same closed identity family $\lambda X:U_1.\lambda x:X.x$ accepts both $A=U_0\to U_0$ and $B=U_0\to A$ as type arguments. Original substitution gives $A\to A$ and $B\to B$ as the respective result types. These have different simple arrow depths. The theorem `no_fixed_simple_result` applies to any assignment preserving ordinary arrow depth. The separate `ErasedDepthEA.depth_deduction` is actual `ElementaryArithmetic.derives []` data. For arbitrary base depth $h$ and finite bound, it rejects every common result slot up to that bound because the two right-branch depths are $h+2$ and $h+3$. Its formula is built from the literal classifiers of the two checked applications. [Source depth comparison](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/RankOneTests.v) · [EA deduction](../../../../../theories/self_consistency/manuscript_step2/finite_soundness/ErasedDepthEA.v)

Step 2 remains open. The infinite-width argument is a metatheorem about this proposed standard finite semantics. A proof-sensitive partial-truth construction can restrict valuations to reachable demands or change the interpretation with the remaining stage. Such a construction still needs a bounded EA proof that dependent substitution and beta transport the required observations across stages, together with separation of Bottom at the root. An erasure that specializes its result to its type operand also falls outside the fixed-result obstruction.

The fresh Rocq 9.2.0 build closed all 15 marked assumption reports. Recursive checking covered 239 libraries for the candidate and 150 for pristine Ranks. The complete kernel contexts match, including the inherited dependent functional extensionality entry. All compiler and kernel stages exited zero. The archive includes the exact compiled sources, object hashes, commands, timings and development diagnostics. [Receipt](result.json) · [Acceptance archive](acceptance.tar.gz)

## Replay

From the repository root, give the driver a new absolute scratch directory.

```sh
python3 docs/direct-r-handoff/verification/step2-parallel-continuation/finite-soundness/replay.py /private/tmp/finite-soundness-fresh
```
