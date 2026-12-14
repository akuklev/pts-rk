# Application at a shifted codomain

Import `Write Product` from `ManuscriptShiftedApplication`. For an original application `s : T`, let `T0` be the type before crossing the binder and `X` its selected full tag. The original rule's raw body is `a 5`, its raw operand is `a 7`, and the selected full body and operand are `B` and `t 11`. The two input shifts have directions `Shift[0;T0;a 5]` and `Shift[0;X;B]`. The [Rocq signatures](signatures.txt) give the full argument order.

**Direct write.** `Write.from_outside` takes the original application view, a formation of `T0` at the codomain grade code `bc`, the two shifts, the recursive six/label certificates for the selected children, product grade rows, funded models and scopes. It returns a formation of the original application result at the same physical proof `p`, together with the actual paired application certificate.

```coq
derives G
  (And (Faithful.formed Q P tags d C T bc p X mark g)
       (CertificateLabels.paired L K V H (a 2) D E
          (ApplicationWrite.proof v) x l X g))
```

Here `v = ApplicationBridge.registers a t D E ac bc A B cp cq i j r`. The operator and operand certificates use the same type and grade contexts as the write. `Cut.original` reads the raw substitution in the actual rule-6 premises and proves `Eq T T0`. `Cut.full` constructs `Substitute[0;t 11;B;X]` at the receiving raw checker from the full shift and scopes. The scope of the selected application yields operand scope, and the full operator-classifier scope yields body scope. The receiving raw width is funded at `iterate 5760 M` from the scope checker width `M`. The six and label writes use the existing 256-level payment above the receiving raw width. Both shift tables may be independent of that receiver.

**Independent result formation.** `Write.from_root` selects the comparison digit at the sum of the two supplied formation heights from the original `RankWindow`. It returns the same certificate on parent wires `x,l` at the requested classifier and grade. Each height must fit the initial source code. The formation proof numbers are unrestricted by that code.

**Selected product.** `Product.from_children` specializes `SelectedProduct.choose` to cutoff zero. Its first conjunct supplies the exact `Cut.provenance` consumed by `Write.from_provenance`. Its second conjunct supplies the regenerated product's height and formation on the same proof number. `Product.for_site` aligns the source depth, context, displayed grade and both codomain fields to parsed application registers using EA equalities. The component shifts on original and full domains at zero and on both families at one, the measured target children and formation frame, and the two child tagger inputs remain caller data. Outside the selected product case, the caller supplies the original and full weakening rows for the same selected formation.

The [receipt](receipt.json) covers the three new modules against the accepted newest-variable and selected-product closures. The [archive](evidence.tar.gz) contains exact commands, final compile logs, signatures, source, the kernel input inventory and pristine-context comparison output. With the recorded pinned caches, replay by running `python3 verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/shifted-application/check.py` from the repository root.
