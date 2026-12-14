# Reachable six-rule deletion

`ManuscriptReachInduction.Endpoint.run` derives the guarded goal from a prepared bank, its numerical geometry and the original typing row. `Endpoint.at_request` instantiates that goal at one reachable request. Both apply to all six typing rules, including a retained lambda under an arbitrary number of binders. [Endpoint](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/induction/Endpoint.v)

```coq
Endpoint.run :
  forall G p next x,
  Prepared.bank G p next ->
  derives G (Geometry.frame p) ->
  derives G (TypingInduction.judgment p x) ->
  derives G (Request.goal State.formula p x).

Endpoint.at_request :
  forall G p next x w,
  Prepared.bank G p next ->
  derives G (Geometry.frame p) ->
  derives G (TypingInduction.judgment p x) ->
  derives G (Eq (w 0) Zero) ->
  (forall i, i < 16 -> derives G (Le (w i) (p 25))) ->
  derives G (Request.test State.formula p x w) ->
  derives G (Invariant.inputs p x w) ->
  derives G (Invariant.answer p x w).
```

The lambda branch opens the raised operand certificate, whose code is at most the square of the old operand certificate. It transfers the operand and price guards to the actual body request. At physical certificate slot 5, `Body.assemble` invokes the guarded body hypothesis on the selected credit registers. The body answer supplies the literal typing, label and rewrite rows for the parent write. [Guard construction](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/induction/Lambda.v) · [Body invocation](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/abstraction/Body.v)

## Local acceptance

The macOS audit froze 31 registered modules. All 54 assumption probes closed, including both endpoint declarations. A second probe checked both exact types displayed above, and the evidence contains the types of 60 public declarations. The VM-enabled kernel checked 63 objects directly, including every selected module. The other 3,181 of the 3,244 loaded objects matched accepted SHA-256 digests. The kernel context matched the 150-library pristine check rebuilt from revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. [Receipt](receipt.json) · [Prior compact-typing acceptance](../compact-typing/prepared/receipt.json)

The source supplement contains all 31 targets, the Dune registrations, and the additional project sources needed beyond the preceding frozen closure. The execution archive contains `interfaces.v`, `public-types.log`, `reports.log`, the per-object coverage, exact commands and their exit codes. Both archives passed member-by-member readback. [Frozen source supplement](sources.tar.gz) · [Execution evidence](macos-evidence.tar.gz)

To repeat the check against a registered Dune build of the frozen sources, run these commands from the repository root. [Audit script](../compact-typing/audit.py)

```bash
base=docs/direct-r-handoff/verification/step2-parallel-continuation
scratch=$(mktemp -d "$PWD/_build/reachable-deletion-recheck.XXXXXXXX")
tar -xzf "$base/reachable-deletion/macos-evidence.tar.gz" -C "$scratch" scope.txt source-freeze.json
python3 "$base/compact-typing/audit.py" pristine "$PWD" "$scratch"
python3 "$base/compact-typing/audit.py" candidate "$PWD" "$scratch" \
  --source-list "$scratch/scope.txt" --previous "$base/compact-typing/prepared" \
  --default "$PWD/_build/nov30-source-pass-scope/build/default" \
  --report ManuscriptReachInduction.Endpoint.run --report ManuscriptReachInduction.Endpoint.at_request
```

## Open dependent substitution and physical contraction

`ManuscriptReachSubstitution.Dependent.universal : derives [] sentence` closes 19 object quantifiers. Its bounded matrix takes the raw, six-typing and label models and two typing judgments paired with the labels on their own certificate keys. The body is typed under the extended type and grade contexts. The operand is typed at the binder's domain and grade in the outer contexts. [Dependent](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/substitution/Dependent.v)

`Dependent.construct` produces the substituted subject, label and classifier, each at most `iterate 153 ((V + W) + L)` for six, raw and label widths `V,W,L`. The output packet contains all three original cutoff-zero substitution rows. The new physical proof key occurs in the six-typing judgment for the resulting subject and classifier, the label row for the resulting mark, and the rewrite row from the old body and operand keys. The result retains the body grade. [Output witnesses](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/substitution/Output.v) · [Literal packet rows](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/packet/Rows.v)

`ManuscriptReachPhysical.Fired.from_joint` applies at a flag-one pass link whose operator has the literal abstraction certificate key. It takes the four shared models and physical firing evidence, including the paired operator and operand and the two grade numeral rows. It allocates the bank and gives the continuation a bounded classifier with its original cut and a written contractum certificate. `Fired.contract` is the version for an already prepared bank with the price and width guards. [Physical endpoint](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/compact_typing/reachable/physical/Fired.v)

The local supplement directly kernel-checked all 33 focus modules, including setup and the physical client. Of 3,291 objects loaded, 42 were checked directly and 3,249 matched accepted SHA-256 digests. All 40 assumption reports closed. The kernel context matched the 150-library pristine baseline above. Five independent type ascriptions checked the substitution and firing endpoints. Four definitional equalities checked the three cut rows, the shared key and the two widths. Both archives passed member-by-member readback. [Supplement receipt](beta/receipt.json) · [Frozen source supplement](beta/sources.tar.gz) · [Execution evidence and exact interfaces](beta/macos-evidence.tar.gz)
