# Six-rule typed deletion

`ManuscriptDeletionJoint.Six.run` supplies all six cases of `Walk.run` on the same quantified deletion request. Given the old six judgment, fixed banks, its funding formula and two input services, it derives `Invariant.goal p x`. Opening that goal at an admitted request yields one bounded proof number for the new typing judgment, the label row and the structural rewrite.

The new product handler reads the two old component erasures from the physical `ax_pi` row. It opens the subject's actual substitution to obtain the raised operand and both component substitutions. `FamilyCut.substitute` computes the receiving erasures at depths `n` and `n+1`. `Product.resident` installs the product certificate. [Product handler](../ProductFunding.v)

With digit `v = p30`, the product handler requires `p0 ≤ v` and `iterate 1280 v ≤ p12`. Its site input is an erasure of the active operand `u` in the receiving six bank and `u ≤ 2^(2^(v + Succ p0))`. The bound on the substituted full product is derived from the physical typing row and the receiving operand judgment. It is at most `iterate 108 v`, which puts the component erasure construction within `iterate 620 v`.

## What a firing caller still owes

* **Global bank.** Supply the old six model, `Services.fixed p`, `Bank.ready p`, `Six.widths p` and the ambient formula `S`. These widths include `p0 ≤ v`, payload `p20 = iterate 1088 v`, raw `p12 ≥ iterate 1280 v`, six `p14 ≤ iterate 1536 v` and labels `p16 ≥ iterate 1792 v`. The comparison with `p0` is on the whole source six bank. A small certificate in a larger processed bank supplies only a bound on that certificate.
* **Active operand.** At product, application and conversion, `Six.operand S` supplies a witness `z` with `Code[n;u;z]` in the receiving six bank, the full operand bound above, and `z ≤ 2^(2^(v+n))`. The caller must seed this evidence at the actual hit and carry it through the retained binders of the quantified request. [Operand service](Six.v)
* **Lambda entry.** `LambdaRule.access (Six.setup S)` supplies the shortened declaration lookup, its erasure, compact classifier and label shifts, a compact copy of the active paired proof at its existing key, and the extension and insertion width bounds. [Exact entry fields](../LambdaRule.v)

These are input services. The deduction constructs the output six judgment, label and structural rewrite in all six cases. Instantiating both services and the global bank on a general physical hit remains open.

## Local check

One pinned Rocq 9.2 compiler checked `ProductRule`, `ProductFunding` and `ManuscriptDeletionJoint.Six`. The four printed assumption reports were closed. From the repository root, the successful development commands were

```sh
work=_build/arith-marked-pass/typed/deletion-walk-incremental
python3 "$work/product-check.py" ProductRule
python3 "$work/product-check.py" ProductFunding
python3 "$work/joint-check.py" Six
```

Candidate/pristine acceptance is pending. [Receipt](../verification/product-joint.json) · [Compiler arguments and logs](../verification/product-joint-logs.tar.gz)
