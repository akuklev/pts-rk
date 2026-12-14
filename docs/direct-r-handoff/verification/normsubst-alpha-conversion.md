# Sources on α-conversion and substitution

Example 1.3 of Shuhray’s three-page *Alpha-conversion* note gives
λx.z =α λz.↑z. The explicit weakening skips the newly bound z. In a context
ending in z, both bodies denote index 1. Table 3 lifts an operation through a
binder by fixing the bound variable and weakening the images of outer
variables. In the PTSrk checker the cutoff increases in a binder’s body.
Its annotated domain stays in the outer context. [Literate checker](../../../normsubst-typechecker/typechecker.lkt) · [Paper on explicit weakening](https://arxiv.org/abs/1812.10008) · [Author’s LiveJournal discussion](https://66george.livejournal.com/497755.html)

The file linked by Pavel Shuhray is byte-for-byte identical to `99.v` in the
repository accompanying Georgy Cherevichenko’s *Ordinary substitution
corresponds to de Bruijn substitution*. Its main theorem shows that
translation of untyped lambda terms commutes with simultaneous substitution
when the target names are distinct. Rocq 9.2 compiled the file and checked it
independently with `rocq check`. `Print Assumptions maintheorem` lists the
variable type, its decidable equality, a fresh-name function and its
freshness property. [Shuhray’s post](https://proofassistants.stackexchange.com/questions/4277/ordinary-substitution-really-corresponds-to-de-bruijns-substitution) · [Paper](https://doi.org/10.5281/zenodo.19543843) · [Coq theorem](https://github.com/George66/Substitutions/blob/e5f1cbff92b98f664ab86f1e8397dca2c4a5fb57/99.v#L1620-L1623)

The second proof expresses substitution under a binder by cyclic permutations
of indices. Its Table 3 gives both rotations, and Theorem 0.27 establishes
the correspondence for single substitution. For the PTSrk checker a general
correctness proof would also have to cover annotated dependent products and
the β-contractions caused by applying a replaced head to its operands.
[Second paper](https://doi.org/10.5281/zenodo.22309827) · [Author’s Dreamwidth note](https://66george.dreamwidth.org/455192.html)
