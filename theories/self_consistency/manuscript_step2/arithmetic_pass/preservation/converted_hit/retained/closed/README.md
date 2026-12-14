# A firing application with a retained abstraction

The weak and strong object-EA sentences use the physical 53-register firing input. The processed operator's key is

```text
CConversion[A0; callerProduct;
  CAbstraction[ca; cb; A; b; B; CAbstraction[ca'; cb'; A'; b'; B'; k]];
  ep]
```

The body at slot five of the outer abstraction is itself an abstraction. The leaf test reads k from slot five of this inner abstraction and accepts the sort, variable and product tags. The five fields preceding k are symbolic. Their quantifiers follow the existing positive firing registers, at indices 62 through 66 for the weak sentence and 65 through 69 for the strong sentence.

The weak conclusion stores one key for the typing and label rows of the two processed output wires at the old classifier and grade. The strong case adds the original-to-processed operator erasure edge and its old operator-key ticket to the premises. Its extra conclusion is a forward signed edge from the old application erasure to the selected erasure of the processed output. Each conclusion charges its key to the original application certificate in the scheduled tables.

`Physical.matrix` proves boundedness before universal closure. `Physical.scoped` proves the absence of free variables. `Dispatch.cases` eliminates the physical leaf disjunction and applies the existing forward signed construction. The register-level ascriptions expand both parent tickets using the eight original application fields. [Sentence](Physical.v) · [Register ascriptions](verification/Literal.v)

`Endpoint.universal false` and `Endpoint.universal true` derive the two sentences in empty-context EA. Both were compiled against the physical `ManuscriptRetainedFire.Endpoint.from_hit`, including the independent 67- and 70-register ascriptions. The focused run recorded nine closed assumption reports. [Endpoint](Endpoint.v) · [Literal checks](verification/Ascription.v) · [Compiler receipt](verification/receipt.json)
