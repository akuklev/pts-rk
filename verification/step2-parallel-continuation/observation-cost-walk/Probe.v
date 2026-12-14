From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Envelope.
From ObserverExpansion Require WalkMass WalkCost WalkAccounts WalkProgram WalkCostGraft CostGraft.
From ManuscriptCostedExpansion Require ScratchPrice.
From ManuscriptCostedExpansion Require PairedProbe.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition arbitrary_accumulator G V H R W K t a b q d xs ds ys es e p k m j
 (graph_model:derives G(WalkProgram.model V R W H))(cost_model:derives G(CostProgram.model(Payment.width V)K))
 (row:derives G(ask H V(WalkProgram.row t a b q d xs ds ys es e)))
 (src:derives G(ask K(Payment.width V)(wt t q d p k)))(bank:derives G(ask K(Payment.width V)(wt false xs ds m j))):
 derives G(WalkAccounts.out(Payment.width V)K t q e ys es p k m j):=
 WalkCost.quantitative G V H R W K t a b q d xs ds ys es e p k m j graph_model cost_model row src bank.
Definition from_arbitrary_cost_table G V H R W U K T a b q d ys es e p k
 (graph_model:derives G(WalkProgram.model V R W H))(source:derives G(CostProgram.model U K))
 (dest:derives G(CostProgram.model(ScratchPrice.width V k)T))
 (walk:derives G(ask H V(WalkProgram.row true a b q d(atom GEmpty)(atom GEmpty)ys es e)))
 (input:derives G(ask K U(wt true q d p k))):
 derives G(Payment.witness(ScratchPrice.width V k)T(Succ(Mul k(numeral 5)))Tree[q;CostGraft.witness ys e es;p]):=
 ScratchPrice.actual_walk G V H R W U K T a b q d ys es e p k graph_model source dest walk input.
Print Assumptions arbitrary_accumulator.
Print Assumptions from_arbitrary_cost_table.
Print Assumptions WalkMass.project.
Print Assumptions WalkCost.quantitative_at.
Print Assumptions WalkCostGraft.from_walk.
Print Assumptions WalkCostGraft.from_walk_at.
Print Assumptions ScratchPrice.from_source.
Print Assumptions ScratchPrice.join_observed.
Print Assumptions PairedProbe.at_written_graft.
Print Assumptions PairedProbe.from_priced_contractum.
