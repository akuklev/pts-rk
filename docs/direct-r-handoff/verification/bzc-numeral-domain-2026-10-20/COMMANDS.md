# Internal numeral domain and iteration totality — 20 October 2026

Checkout `/Users/akuklev/air/pts-rk`, branch `main`, initial HEAD
`73c4303dca2228bb6b3a8ec6ba5099a86da00bb0` (the separate paper commit).
Existing dirty work is preserved. No staging, commit, push, merge or PR
update is performed by this BZC task. The reference ZFC_model is compared
against its frozen PR #1 revision `ffa7131`.

## New proof boundary

- MaterialNumeralDomain constructs a least singleton-iteration domain
  inside H. Seed/successor laws, singleton closure, subset induction and
  induction for syntactically bounded predicates are internal BZC proofs.
  The predicate subset exists by bounded Separation and its closure is
  actually proved, not assumed as the target theorem.
- MaterialIterationTotality proves totality of the ORIGINAL
  carrier_iteration_certificate from totality of the one-step graph.
  It uses internal bounded induction, not a native reference sequence.
- MaterialNumeralTripling constructs the original triple-successor function,
  the Cartesian bound and candidate powerset, and the bounded-recursion
  graph with proved totality. bounded_tripling_exists constructs the
  domain/powerset as well, retaining only seed membership in H and singleton
  closure of H. With an empty seed these are the original numeral operations.
  Uniqueness is proved for the STEP, not yet for the recursive relation.
- NumeralDomainAgreement separately checks that the reference omega_codes
  satisfies the domain certificate and every accepted domain equals it,
  assuming empty seed and containment of omega_codes in H. These native
  Ens results are NOT imported by the material deductions above.

No new material proof path invokes Choice, native soundness, unbounded
Separation or Replacement. The public material theorems still have theory
BZC; source dependency auditing does not silently change that theory to BZ.
The full model still uses Choice. Recursive uniqueness, the internal
envelope/empty-seed bridge, remaining semantic cases and whole-model BZC
soundness are open. No strengthening of the GCH convention is made.

## Environment and baseline

```sh
export PATH=/Users/akuklev/.local/share/pts-rk-ci/bin:$PATH
export OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam
export OPAMSWITCH=pts-rk-ci
opam exec -- rocq c --version
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-sort.RTSnx1 @theories/BZC_model/audit
```

Baseline exit 0, empty output (cached success, not a fresh assumptions run),
recorded in baseline.log and baseline-exit-code.txt. Existing pinned Rocq
9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2, Dune 3.23.1;
no installation. version.log records Rocq; the preceding separation audit
contains the full pinned tool inventory.

## Development attempts

Each build command is `opam exec -- dune build
--build-dir=/tmp/pts-rk-bzc-sort.RTSnx1 TARGETS`, from the repository root
with the environment above. Combined output was retained with `> LOG 2>&1`;
the shell saved `$?`, printed the last log lines and returned that status.

| Log | Targets | Exit/result |
|---|---|---|
| build-01.log | theories/BZC_model/MaterialNumeralDomain.vo | 0, domain, closure and subset induction |
| build-02.log | theories/BZC_model/MaterialNumeralDomain.vo | 1, missing BoundedFormulaTransport import |
| build-03.log | theories/BZC_model/MaterialNumeralDomain.vo | 1, nested shifts not all rewritten in predicate closure |
| build-04.log | theories/BZC_model/MaterialNumeralDomain.vo | 0, bounded-predicate induction |
| build-05.log | theories/BZC_model/MaterialIterationTotality.vo | 0, original iteration base/successor laws |
| build-06.log | theories/BZC_model/MaterialIterationTotality.vo | 0, internally derived recursive totality |
| build-07.log | theories/BZC_model/MaterialNumeralTripling.vo | 0, original step function and total recursive graph construction |
| build-08.log | theories/BZC_model/NumeralDomainAgreement.vo | 1, uninferred Prop placeholder in formula agreement |
| build-09.log | theories/BZC_model/MaterialNumeralTripling.vo | 1, extra closing parenthesis in full-construction theorem |
| build-10.log | theories/BZC_model/NumeralDomainAgreement.vo | 1, build-09 still held Dune's lock; no compiler run, lock not removed |
| build-11.log | theories/BZC_model/MaterialNumeralTripling.vo theories/BZC_model/NumeralDomainAgreement.vo | 1, native agreement's repeat split unfolded EQ; material full construction succeeds |
| build-12.log | theories/BZC_model/NumeralDomainAgreement.vo | 1, implicit formula-agreement application not inferred |
| build-13.log | @theories/BZC_model/audit | 1, duplicate local hypothesis name |
| build-14.log | @theories/BZC_model/audit | 0, all four modules and the complete incremental BZC audit |

No timeout or interruption. After build-09 finished, builds were serialized
or combined in one Dune invocation. Compiler fixes preserve the statements:
imports, repeated renaming, syntax, explicit formula arguments, directed
conjunction splitting, and local names. No admitted or aborted proof remains.

## Fresh verification

The new absolute directory was allocated by
`mktemp -d /tmp/pts-rk-bzc-numerals.XXXXXX`:
`/tmp/pts-rk-bzc-numerals.odd7Cz`.

```sh
bash docs/direct-r-handoff/verification/bzc-numeral-domain-2026-10-20/RUN.sh
```

RUN.sh records exact expanded commands, combined output and exit status for
each stage. It hashes the new proof/build files before and after verification.
The fresh build is:

```sh
opam exec -- dune build -j 2 --build-dir=/tmp/pts-rk-bzc-numerals.odd7Cz \
  @theories/ZFC_model/audit @theories/BZC_model/audit
```

AUDIT.v prints twelve public types and their transitive assumptions, including
unchanged original_typing_sound. Recursive rocq check includes the original
model/core and all four new modules. A separate core inventory is compared
with the retained pre-edit baseline. Static checks cover all BZC staged
targets, scoped whitespace, and new-source admissions/axioms/unsafe flags.
The frozen ZFC diff and CI shell syntax are checked too.

All verification stages finished with exit 0. The fresh combined build
emitted 909 closed assumption reports; the separate public audit printed
all twelve requested types and twelve closed assumption reports. Recursive
kernel checking passed. Its only global-context axiom is the existing
upstream functional_extensionality_dep, with no type-in-type, unsafe
(co)fixpoints or assumed positivity. The independent core inventory is
byte-identical to the retained baseline. All 54 BZC modules have staged CI
targets. Frozen-ZFC, shell-syntax, scoped-whitespace and new-source integrity
checks passed; the before/after proof/build source hashes are identical.

Replaying RUN.sh with the same directory may reuse cached compilation;
allocate another fresh absolute directory for a subsequent source-assumption
run.

No full staged CI or remote CI result is claimed by this task.

## Next actual proof obligation

Prove recursive-value uniqueness for the original iterationValueF using
internal bounded separating relations and the constructed candidate powerset.
The source BoundedRecursion.recursion_separator_laws explains the intended
argument, but its native nat induction is not the internal derivation.
Use the new bounded numeral induction; prove the corresponding property
subset closed, retaining original pair/singleton encoding. Then obtain the
full recursive function laws and continue variable lookup and internal
typing/validity, membership and binder soundness. The hierarchy/cardinal/GCH
bridges still need internal proofs.

A suitable bounded invariant at index i is: there exist v in V and R in Q
such that valueF(i,v), iterationClosedF(R), and every y in V with application
R i y equals v. Build R by the ORIGINAL slice_filter_certificate, not by
collecting a native sequence of separators. The base needs an empty seed;
the successor uses singleton injectivity and one-step uniqueness, already
available for the triple-successor graph. Such a separator will force all
accepted bounded recursive values at i to agree. Its existence/closure
must be proved internally, not assumed as a new global-data law.

Next exact build command in the pinned environment:

```sh
opam exec -- dune build --build-dir=/tmp/pts-rk-bzc-numerals.odd7Cz \
  theories/BZC_model/MaterialNumeralTripling.vo
```
