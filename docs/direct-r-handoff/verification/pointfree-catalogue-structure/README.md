# The structure of the pointfree catalogue

The pointfree checker has four starting terms. Each has a telescope, an ordered
list of parameters in which a later parameter may depend on earlier ones.

| Family | Parameters, in order | Body | Initial lambdas |
| --- | --- | --- | ---: |
| Π-type combinator $P$ | $A,B,x$ | $B\,x$ | 2 |
| Identity | $A,x$ | $x$ | 2 |
| Constant | $A,B,x,y$ | $x$ | 4 |
| Substitution | $A,B,C,f,g,x$ | $f\,x\,(g\,x)$ | 6 |

For instance, the Π-type combinator denotes $\lambda A.\lambda B.\Pi(x:A).B\,x$. The full annotations
come from the corresponding telescope. Two operations complete the catalogue.
First, take a term’s declared type and make a template for it, giving its
independently variable universe slots rank parameters. A bare universe already
has an instruction. Second, expose the first product following the initial
lambdas, turning that one binder into a lambda in a new declaration. Exposure
supplies the underlying family as a term one can pass to a combinator. Both
operations are performed when generating the catalogue. [Bunder and Dekkers, Definition 7.3](https://lmcs.episciences.org/839/pdf#page=11)

| Family | Computational body, including exposed product | Body giving the result type | Prefix ending in a universe | Total |
| --- | ---: | ---: | ---: | ---: |
| Π-type combinator $P$ | 2 | 0 | 9 | 11 |
| Identity | 1 | 3 | 3 | 7 |
| Constant | 1 | 5 | 12 | 18 |
| Substitution | 1 | 7 | 22 | 30 |
| Total | 5 | 15 | 46 | 66 |

The last group uses eleven distinct nonempty telescope prefixes. For a prefix
of length $n$, choose how many of its binders are lambdas, from zero to $n$.
The remaining binders are products and the body is $\mathcal U_d$. For identity, the
other two bodies are $x$ (the implementation) and $A$ (its result type).
They account for one and three entries respectively. The third body $\mathcal U_d$
accounts for the final three. [Telescope descriptions](../../../../theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex) · [Executable generator](StructuralCatalogue.kt)

## Building products by application

Every catalogue subject beginning with a product has the form $\Pi(A:\mathcal U_a).B$.
If its exposed family $F=\lambda(A:\mathcal U_a).B$ has type $\Pi(A:\mathcal U_a).\mathcal U_q$, then

$$
   P_{0,q}\;\mathcal U_a\;F
      \rightsquigarrow_\beta^* \Pi(A:\mathcal U_a).F\,A
      \rightsquigarrow_\beta \Pi(A:\mathcal U_a).B .
$$

The first index is zero because $\mathcal U_a:\mathcal U_0$. The result has rank
$\max(1,q)$. For identity take $F=\lambda(A:\mathcal U_a).\Pi(x:A).A$ and $q=a+1$.
This constructs the closed type of identity with the existing Π-type
combinator and ordinary application.

Fourteen of the 66 subjects begin with a product. The previously checked
61-shape calculus already derives two of those fourteen and three further
lambda-rooted shapes, P4, K13 and K14. For each of its twelve remaining
product-rooted subjects, the exposed family is retained. The same product
construction therefore gives a basis of $7+5+12+25=49$ rank-indexed
shapes. The Rocq theorem preserves the subject and type of every closed
catalogue judgement in both directions. Its corollary recovers a pointfree
application tree reducing to the original annotated subject. Minimality is
open. [61-shape calculus](../../../../theories/CombinatoryLogic-rk/CatalogueCompact.v) · [49-shape proof](../../../../theories/CombinatoryLogic-rk/CatalogueProductCompression.v)

## A possible four-family instruction set

A different design gives each instruction a whole telescope. Its four
operations return a universe, project a parameter, apply two families
pointwise and form a dependent product pointwise. Compiling a lambda extends
the telescope by one parameter. The domain and codomain families still need
closed typed certificates. Constructing those certificates uniformly is the
open completeness obligation for this instruction set. [Telescope proposal](../../../../theories/CombinatoryLogic-rk/FORMULATION.md#5-a-four-family-telescope-candidate)

## Reproducing the checks

Run these commands from the repository root with the project's Rocq,
Kotlin and Wasm toolchains available.

```sh
bash tools/check-rocq-dev.sh theories/CombinatoryLogic-rk/CatalogueProductCompression.vo
export PTSRK_ROCQ_THEORIES="$PWD/_build/rocq-dev/default/theories"
bash pointfree-typechecker/etc/check-wasm.sh
```

In the following commands, set `checker` to the `pointfree.jar` under the
verification directory printed by the last command and `collections` to the
`kotlinx-collections-immutable-jvm-0.4.0.jar` used for that build.

```sh
study=docs/direct-r-handoff/verification/pointfree-catalogue-structure
work=$(mktemp -d)
kotlinc -Werror -cp "$checker:$collections" "$study/StructuralCatalogue.kt" -d "$work/study.jar"
java -cp "$work/study.jar:$checker:$collections" ptsrk.pointfree.study.StructuralCatalogueKt
```

The generator compared all 66 symbolic descriptors, including rank arities,
with the shipped table. The retained counts by family were 7, 5, 12 and 25.
All fourteen product expansions agreed on both normal forms for five rank
vectors each. The independent Wasm run matched 17 telescope bytes and 264
descriptor bytes against Kotlin and compared 5,277 certificates. Rocq
also checked the 396 concrete subject/type pairs produced by Kotlin.

At $a=0$ the identity-type leaf is `0e00`. Its expansion is
`020001000100000f0000`. Wasm returned identical subject/type bytes for these
two forms at ranks 0, 1, 7, 254, 255, 256, 65,280 and $2^{80}$.

For the shape count one can append the following to a temporary copy of the
[shape enumeration](../../../../pointfree-typechecker/etc/CatalogueShapes.v)
and compile it with the same Rocq library paths.

```coq
From PTSrk.Combinatory Require Import CatalogueProductCompression.
Definition kept_shapes := filter CatalogueProductCompression.keep (generate 14).
Example number_of_kept_shapes : length kept_shapes = 49.
Proof. vm_compute. reflexivity. Qed.
Example every_kept_shape l : CatalogueProductCompression.keep l = true ->
  In (shape l) kept_shapes.
Proof.
  intro h. exact (proj2 (filter_In CatalogueProductCompression.keep (shape l) (generate 14))
    (conj (every_shape_is_generated l)
      (eq_trans (CatalogueProductCompression.keep_depends_only_on_shape (fun _ => 0) l) h))).
Qed.
```

Fresh Rocq 9.2 builds and recursive kernel checks with VM checking enabled
passed for the equivalence, applicative recovery and exhaustive count. All
four declarations are closed under the global context. The kernel context
matched the independent pristine `PTSrk.Ranks` build at
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`. Original type correctness,
subject reduction (both forms) and the rank signature also had identical
individual assumption reports.

The 4 December run used Rocq 9.2, OCaml 4.14.2, Dune 3.23.1, Kotlin 2.4.0,
JBR 25.0.3, WABT 1.0.39 and Node 20.2.0. The fresh target build took 17
seconds. The two target kernel checks used `rocq check -silent -o -bytecode-compiler yes`
on the compiled proof and count modules. Both exited 0, as did the pristine
check and both assumption-report comparisons. The commands and logs are in
`/private/tmp/ptsrk-pointfree-schemes.ky95Cc`. During count-proof development,
implicit inference of the filtered list was interrupted and a profiling run
timed out after 25 seconds. The displayed proof supplies the list explicitly.
