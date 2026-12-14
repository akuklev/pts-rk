# Original application with the newest-variable codomain

Import `Write` from `ManuscriptNewestApplication`. The branch is original rule 6 at domain `U b` and codomain `#0`. The full product supplied by the operator child has domain `U b`, body `#0` and grade fields `ac,b`. The [Rocq interface](signatures.txt) gives the complete argument order.

`Write.at_height` takes the original application at measured height `h`, a selected rule-6 view, and an independent formation of its result at height `k`. With the two child six/label certificates, numeric grades, funded receiver models and the scope of the selected full operand, it returns

```coq
derives G (CertificateLabels.paired L K V H (a 2) D E
  (ApplicationWrite.proof v) x l A' g')
```

Here `v = ApplicationBridge.registers a t D E ac b (unary TSort b) (unary TVar (nc 0)) cp cq i j r`. The original operator and operand proofs are `t 7,t 8`. Their selected subject and label wires are `t 9,t 10` and `t 11,t 12`. The recursive six proofs have physical identifiers `cp,cq`.

`Physical.at_node` uses `Newest.at_height` and the encoded second slot to prove that `t 8` types the actual original result at `U b`, with strict height below `h`. The selected tagger row on that identifier fixes the full result of the cut to `t 11`. `SelectedCut.selected` constructs the original `Substitute[0;t 11;#0;t 11]` in the receiver of the six write. It serializes the scoped full operand and pays the address from `Workspace.price B` for the scope checker width `B`. `RootBudget.compare` takes the actual smaller height from the depth table and obtains the sum-of-heights digit from the original `RankWindow`, with both incoming heights bounded by the initial source code. The comparison identifies the selected full classifier and decoded grade. `ApplicationBridge.wires` and `FormationWrite.at_equal` retain the same six proof number on the two original root wires.

`Write.from_original` takes the parent full subject scope, the actual original tree, the height-table price and the parent code bound. It derives the operand scope by application inversion and the parent height by `Original.from_tree`. Its first conjunct uses `Newest.formation` to return the measured original result formation at cap `c`. Its second conjunct gives the pair above. The independently chosen formation proof can have any code with the supplied affordable height. At the physical operand's own classifier, `Write.at_operand` gives the pair directly with classifier `t 11` and grade `j`.

The recursive operator and operand pairs and their product grade rows remain caller inputs. Each theorem concerns this one domain and codomain shape. The [receipt](receipt.json) records the focused kernel check against the prior application closure and its archived pristine context. The kernel input inventory, exact commands, compile logs and source snapshot are in [the evidence archive](evidence.tar.gz). With the pinned caches available, run `python3 verification/step2-parallel-continuation/arithmetic-elaboration/source-six/typing/newest/check.py` from the repository root for single-job replay.
