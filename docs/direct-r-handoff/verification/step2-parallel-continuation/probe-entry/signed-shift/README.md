# Shifting a written six-rule conversion under an arbitrary binder

Import `ManuscriptSignedShift.Existence`. All numerical inequalities and checker memberships below are deductions in the original object EA. The flag `b=false` selects a contextual step and `b=true` selects a signed conversion.

## Source and destination

`Existence.construct G V H W R b n e s t k x y` takes six premises.

- The original raw model `W,R` and the six-rule model `V,H` over it.
- `k ≤ n`.
- The actual `Context[n;e;s;t]` or `Tree[n;e;s;t]` in the six-rule table.
- Both original raw rows `Shift[k;s;x]` and `Shift[k;t;y]`.

It proves `derives G (Existence.result (Add V W) b n e x y)`. The bounded output contains a new original model, its receiving six-rule model, and the formula

```
∃ e′ ≤ e·e,  Context[Succ n;e′;x;y]      (b = false)
∃ e′ ≤ e·e,  Tree[Succ n;e′;x;y]         (b = true)
```

Both receiving widths are `iterate 576 (V+W)`. Both table codes are at most `iterate 584 (V+W)`.

`Allocated.at_receiver` returns that last existential directly in arbitrary supplied receivers. It accepts `V,W ≤ z`, a raw model of width `U`, a six-rule model of width `T` over it, and `Schedule.receiver z ≤ U,T`. The receiver is `iterate 576 z`. The lemma allocates two intermediate original models. `Endpoint.original` accepts the same operation with a preassembled `ShiftFrame.setup`. `Endpoint.shifted` accepts the input endpoint shifts in the intermediate shift table.

## Induction and β

`Induction.walk` constructs the new certificate and both endpoint shifts from the source six-rule row and the cutoff test alone in a funded set of models. The strong induction uses the original written certificate as its decreasing field. Its child request includes the cutoff. Entering the right side of a Π or λ increments the depth and cutoff together. Application preserves both on its right side. The two halves of transitivity obtain the same shifted midpoint by original Shift functionality.

`ScopedShift.contractum` recovers the old contractum scope from its original body, argument and substitution. `BetaRows.shifted_substitution` constructs the shifted substitution at the stored result. It obtains a substitution for the shifted body and operand by totality, then uses original Shift/Substitute commutation to identify that result with the shifted contractum. `Install.install` replays the original seven contextual and four signed clauses. `Edges.certificate` bounds the newly serialized proof by the square of its exact input code, including the annotation, body and operand of the β ticket.

## Replay

The registered check is `bash tools/check-rocq-dev.sh theories/self_consistency/manuscript_step2/probe_entry/signed_shift/Existence.vo`. The source-only check uses an empty output directory and the pinned Rocq environment.

```sh
python3 stage.py /absolute/path/to/new-stage
python3 /absolute/path/to/new-stage/verify.py 4
```

The staged probe prints the public types and named assumption reports. The checker covers every staged source/object pair, checks all recursive libraries with VM compilation, and compares the full kernel context with pristine `PTSrk.Ranks`. The pristine sources are matched against commit `723cf2ec61c737ae82ba33d2e7db44f650122b0e`.

The cold macOS stage used Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. Its first 1,800-second compile reached 2,025 of the 2,030 project modules. A Dune restart began recompiling earlier objects and was interrupted. The recovery replayed the affected module builds in Dune's working directory with the recorded compiler arguments. The archive includes the failed commands and the successful replay. Five named probes finished in the first bounded probe process. A second probe checked the other fourteen and imported all seventeen public modules for recursive kernel checking.

All 19 assumption reports closed. The recursive kernel checked 2,230 libraries against 150 in the pristine root with identical assumption contexts. The manifest covers 2,030 project source/object pairs. [Receipt](receipt.json) · [Raw evidence](kernel-evidence.tar.gz)
