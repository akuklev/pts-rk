# Original proof packets on one tower segment

`Certificate.scheduled_root` assembles an object-EA deduction at row `base + k·L` for an original proof code of serialized length `L`. All sixteen source rules have concrete builders. For each fixed `k ≥ 814`, `Certificate.operations k` constructs the entire builder table. `Certificate.closed_814` proves the twelve-universal, bounded-matrix scheduler sentence in object EA. Its type takes no rule providers. [Certificate.v](../../../theories/self_consistency/manuscript_step2/source_induction/Certificate.v)

The caller supplies one original least checker at carrier `V`, an ordinary `Tree[c;j]` row, its matching `Binary[c;p;L]` row, and one tower segment. The segment must contain a starting digit at least `V` and extend through the requested row. The output existentially selects the actual digit there and returns the completed packet at that digit. The theorem takes the segment and the starting bound as inputs. [PacketSchedule.v](../../../theories/self_consistency/manuscript_step2/source_induction/PacketSchedule.v)

## Source induction and storage

1. Inverting the original binary clause for a pair recovers its two constituent serializations and the exact equation `L = 1 + L₁ + L₂`. Two applications at a literal proof node expose its original child-list serialization. [SourceLengths.v](../../../theories/self_consistency/manuscript_step2/source_induction/SourceLengths.v)
2. At the digit indexed by the child-list length, the bounded induction query reads each proper source child. The collector preserves the order, the head and tail codes and all completed children at that same digit. It uses the existing strong induction on original proof codes. The strict binary-length inequalities justify the separate tower schedule. [LiteralChildren.v](../../../theories/self_consistency/manuscript_step2/source_induction/LiteralChildren.v)
3. The gap from list length to parent length funds one block of `k` exponentiations. Every local builder receives the same incoming capacity for all siblings, the exact source rule evidence and its output budget. Generated auxiliary proof sizes enter the charge within this block. The recursive calls follow only original children. [Assembler.v](../../../theories/self_consistency/manuscript_step2/source_induction/Assembler.v)
4. The packet uses eleven bounded witnesses, including the original least-model carrier and table, with a separate bound for the whole table capacity. It retains `Tree[c;j]` with the input proof code. A typing packet has a physical classifier formation tree. An equality packet has both physical typing trees at the displayed classifier and a formation tree for it. A context packet retains the physical legality proof. The prefix projection recovers the last declaration's strict formation subtree and predecessor legality when given the original depth numeral rows. [OriginalPackets.v](../../../theories/self_consistency/manuscript_step2/source_induction/OriginalPackets.v) · [PacketRows.v](../../../theories/self_consistency/manuscript_step2/source_induction/PacketRows.v) · [SortRows.v](../../../theories/self_consistency/manuscript_step2/source_induction/SortRows.v)

## Implemented rule operations

| Source tag | Fixed block sufficient here | Construction |
| --- | ---: | --- |
| 0, 1 | 6 | Retain original context proof in a bounded table. |
| 2 | 48 | Construct the zero numeral and the physical classifier of the displayed sort. |
| 3 | 814 | Trace the actual lookup back to its declaration, transport its formation tree once, and store the named classifier beside the original variable proof. |
| 4 | 34 | Extract original context legality and graft sort formation for the product's displayed grade. |
| 5 | 534 | Select the original maximum and numeral, then graft the product classifier from the two original formation premises. |
| 6 | 377 | Invert product formation in the operator packet, use the operand and observed substitution, and regenerate the instantiated classifier tree. |
| 7, 8, 9, 10 | 6 | Select the converted classifier, duplicate the typed endpoint, exchange endpoints, or join the outer endpoints. |
| 11 | 795 | Graft the literal redex, cut the observed body and family, then materialize the three resulting proofs. |
| 12 | 795 | Build both products and their sort classifier. The changed-binder collector uses 160 levels, followed by 635 for the physical proofs and packet table. |
| 13 | 814 | Form both lambdas, convert the right lambda to the displayed left product, and form the product classifier. |
| 14 | 795 | Compare the two instances of the dependent family, convert the right application to the left instance, then store both endpoint trees and classifier formation. |
| 15 | 34 | Graft an original typing conversion for each endpoint and retain the original signed source root. |

The constants are sufficient bounds. For tag 12, the literal input vector gives all eleven raw guards. The two completed signed children supply the physical proofs of the changed declaration, its equality and the old-context codomain. Goodall’s `ProductSite.collect` constructs the auxiliary shifts, scopes, lookups and cancellations. The assembler builds the right product under the changed declaration, the left product under the original declaration, and the physical `U_m : U_0` tree. It writes all three with the original equality proof into one bounded original checker. [BinderSite.v](../../../theories/self_consistency/manuscript_step2/source_induction/BinderSite.v) · [ProductRule.v](../../../theories/self_consistency/manuscript_step2/source_induction/ProductRule.v) · [Binder construction](../binder-construction/README.md)

The lambda, dependent application and equality conversion implementations use the existing EA product-grade construction, the archived projected application reduction and the signed conversion graft respectively. [LambdaRule.v](../../../theories/self_consistency/manuscript_step2/source_induction/LambdaRule.v) · [ApplicationRule.v](../../../theories/self_consistency/manuscript_step2/source_induction/ApplicationRule.v) · [ArchiveRules.v](../../../theories/self_consistency/manuscript_step2/source_induction/ArchiveRules.v)

For tag 11, `BetaRule.beta_builder` reads the four original children in order. Original lambda formation and application construct the left endpoint. The two literal substitutions select the contractum and its classifier for `Cut.both`. The proof returns the two endpoint typings and classifier formation alongside the input equality proof code in the same checker. [Beta construction](../../../theories/self_consistency/manuscript_step2/source_induction/BetaRule.v)

For tag 13, Goodall’s builder types the right lambda at its natural product, derives the product equality in the direction needed for conversion, and returns both endpoints at the displayed left product. The changed-context trees use 761 levels from the common child carrier, and materialization and storage use 53 more. [Builder and checked scheduler type](../binder-construction/lambda-equality/README.md) · [Binder-side receipt](../binder-construction/lambda-equality/receipt.json)

For tag 14, the literal application-equality clause names the substitution at the left operand. Feynman’s builder uses both signed children, obtains the comparison with the right instance, and types the right application at the named left classifier. [Rule-14 builder](../../../theories/self_consistency/manuscript_step2/source_induction/ApplicationEquality.v) · [Comparison and evidence](application-equality/)

## Arbitrary variable lookup

`VariableFormation.at_lookup` accepts the original `Natural[ds;m]`, `Context[m;C]`, `Lookup[C;i;X]`, `Succ i ≤ m`, and `Tree[b;cj ds C]` at a checker of width `Q`. In any supplied original checker of width `W ≥ Complete.carrier (Price.destination Q)`, it returns bounded witnesses for a grade `g` and a physical tree `C ⊢ X : U_g`. Both `ds` and `X` are the caller’s original codes. [Physical theorem](../../../theories/self_consistency/manuscript_step2/source_induction/VariableFormation.v)

The nested EA induction follows the original lookup index. Its seven bounded witnesses are the declaration’s depth code and value, prefix context, declared type, grade code and value, and original formation proof code. At index zero, inversion of the context proof finds that original declaration subtree. At a successor, inversion of the observed lookup gives the predecessor lookup and its exact unit shift. Inversion of the original extension yields the predecessor’s context proof. Each induction step extends the map of older variables through one declaration and composes the unit shift with the accumulated offset. All seven witnesses stay within `Q`. [Context inversion](../../../theories/self_consistency/manuscript_step2/source_induction/VariableContext.v) · [Bounded induction](../../../theories/self_consistency/manuscript_step2/source_induction/VariableTrace.v)

The checker and offset tables are allocated once. Updating the replacement depth and term uses the recovered declaration scope. The typing transport reads the original declaration tree once at the whole-suffix offset `Succ i`. Physical expansion then yields the formation tree for the observed classifier. The formation width fits within 303 levels of `Q`; six further levels pay for the packet table. The exported variable builder fits the common 814-level schedule. [Transport and replay](../../../theories/self_consistency/manuscript_step2/source_induction/VariableSuffix.v) · [Unconditional variable builder](../../../theories/self_consistency/manuscript_step2/source_induction/VariableRule.v)

## Acceptance and replay

On Linux, the joined acceptance rebuilt 63 pinned sources, including all 24 source-induction modules and the rule-13 and rule-14 builders. All 135 compilation assumption reports and five independently issued endpoint reports closed. The kernel directly checked 161 libraries and matched the other 4,443 objects by digest to earlier native kernel receipts. All 4,604 loaded objects and their import digests were accounted for. The kernel context matched the freshly rebuilt pristine upstream context, including inherited dependent functional extensionality. [Linux receipt](linux/acceptance.json) · [Commands, logs and coverage](linux/evidence.tar.gz)

The independent macOS replay rebuilt the 24 local modules with Rocq 9.2, OCaml 4.14.2 and Dune 3.23.1. All 59 compilation assumption reports closed. It kernel-checked the local roots and 74 additional libraries and matched all 4,506 other objects to accepted digests. Both kernel context summaries matched the fresh pristine check at revision `723cf2ec61c737ae82ba33d2e7db44f650122b0e`. [macOS receipt](acceptance.json) · [Commands, sources, logs and dependency hashes](evidence.tar.gz)

An independent replay against the full binder suite checked the tag-12 collector and original product-equality builder at the exact scheduler types. Both assumption reports closed. The twelve shared source hashes agreed in that replay. The joined run directly checked 18 objects and matched 3,214 to prior receipts, covering all 3,232 loaded objects. [Interface](../binder-construction/raw-sites/Interface.v) · [Checked signatures](../binder-construction/raw-sites/checked-statements.txt) · [Joined receipt](../binder-construction/raw-sites/join.json)

On the Linux worker, `pool` is the directory containing the pinned November cache and `pkg` is the absolute directory containing the Linux driver, source manifest and archive. The driver checks the pinned toolchain and all 63 source hashes, builds in a new directory, and writes its commands, logs, dependency coverage and result there. [Linux driver](linux/verify.py) · [Source hashes](linux/sources.json) · [Source snapshot](linux/sources.tar.gz)

```bash
work=$(mktemp -d "$pool/variable-source.XXXXXXXX")
mkdir "$work/snapshot"
tar -xzf "$pkg/sources.tar.gz" -C "$work/snapshot"
source "$pool/nov29-pass.tXWo3ekb/env.sh"
python3 "$pkg/verify.py" "$work" "$work/snapshot"
```

For the macOS replay, use the recorded switch and dependency caches. The driver creates a fresh absolute build directory and refreshes the local receipt. The development archive retains the incremental compiler diagnostics for the binder adapter and the arbitrary-index proof. [Driver](verify.py) · [Dependency paths](loadpath.json) · [Development logs](development.tar.gz) · [Earlier fourteen-rule acceptance](fourteen-rule-acceptance.tar.gz) · [Earlier twelve-rule acceptance](twelve-rule-acceptance.tar.gz)

```bash
mkdir -p _build/manuscript-source-induction
python3 verification/step2-parallel-continuation/source-induction/verify.py "$PWD/_build/manuscript-source-induction"
```
