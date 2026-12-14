# Pricing conversion under an arbitrary deletion cutoff

`Startup.initialize` takes the original input ledger, the three priced root cuts and the prepared bank. It supplies both the existing `Step.prices` and the stronger raw-operand reserve used throughout the traversal. With root operand height `r`, old certificate height `h`, and `Q(i) = 2^(2^i)`, its output-key ceiling is

```text
Q(136 + 256(r+h+1) + 8h + 64h) = Q(256r + 328h + 392).
```

At a visit with monetary height `d`, `Reserve.extra w r d h` records that the real operand `w 5` fits `Q(r)` and that `136 + 256(r+h+1) + 8h ≤ d`. Applications and conversions keep `r,d` and descend on the old proof. A retained binder raises `r,d` by one while the old height falls by one. The sum `r+h` is therefore conserved under a binder. `Reserve.lambda` prices its actual shifted full operand and `Reserve.application` pays the earlier hidden-product reserve.

`Reserve.erased` prices the actual six-rule operand Code at `Q(256(r+1))`. The signed transformation uses `Profile.limit(256(r+1),j) = Q(256(r+1)+16j+24)` at the predecessor `j`. `Reserve.signed` proves that this fits `Q(d)`. No erasure-height register is carried between visits.

`Prices.peel` supplies the common predecessor bound for the typing and signed child slots of the old conversion. `Prices.child_at` reads the real classifier substitution to pay the recursive child's hidden output classifier. `Prices.rebuild` charges the literal `CConversion[C;w13;q;e]` at 13 extra pairing-height levels and proves its bound at `Q(d+64h)`. The branch supplies a selected child key `q` and the signed transformation's key `e` with its promised price; the price library accounts for their use in the parent certificate.

The receipt covers three single-job incremental Rocq compiles with eight closed assumption reports. It records compiler arguments and source, output and object hashes. [Verification receipt](verification/receipt.json)
