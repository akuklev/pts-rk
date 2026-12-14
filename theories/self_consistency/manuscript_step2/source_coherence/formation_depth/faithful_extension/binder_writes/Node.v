(** Prepare local lookup publication directly from an original product or
    abstraction guard and the semantic prefix, on one prescribed schedule. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticClauseInvariant
 ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFaithfulBinderWrites Require AtBinder Write.
From ManuscriptFaithfulReceiver Require Schedule Scheduled.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition rule (lambda:bool):=if lambda then RuleGraph.abstraction else RuleGraph.product.
Theorem number G W R lambda a (guard:derives G(RuleGraph.guard W R(rule lambda)a)):
 derives G(row W R Natural[a 0;a 2]).
Proof.
 destruct lambda;unfold rule,RuleGraph.guard in guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
  ArithmeticCheckerRules.rule_lambda make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values
  map ArithmeticClauseInvariant.formulas] in guard;
 pose proof(and_left _ _ _ guard)as h;
 rewrite ArithmeticHornInstanceSyntax.predicate_inst,ArithmeticCallSyntax.invoke_subst in h;exact h.
Qed.

Theorem prepare G lambda t tags a q R W P V K D E A g U L S H
 (world:Agreement.trace G t tags)(enter:FormationChoice.selected G t tags(a 0)(a 1)(a 4) A g)
 (guard:derives G(RuleGraph.guard(t 20)(t 21)(rule lambda)a))
 (prefix:derives G(Contract.context t tags q R W P V K(a 0)(a 1)D E))
 (dst:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (donor:derives G(model U L(Succ U)))(typed:derives G(TypingProgram.model S L(Succ U)H))
 (wf:derives G(VariablePremises.wf S H(a 2)D E))
 (rw:le G(Schedule.fee(Scheduled.seed t S))W)(sw:le G(Schedule.fee(Scheduled.seed t S))V):
 Write.inputs G t tags q R W P V K(a 0)(a 1)(a 4)D E A g(Schedule.board(Scheduled.seed t S)).
Proof.
 pose(z:=Scheduled.seed t S).
 assert(sfit:le G S z)by apply ArithmeticDigitBounds.extend_left.
 refine(Write.Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world _ prefix enter).
 exact(AtBinder.from_prefix G z t tags(a 0)(a 1)(a 4)(a 2)W P V K D E A g world enter
  (number _ _ _ _ _ guard)dst six(ArithmeticAdditionCancellation.extend_right _ _ _)
  (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 wf)sfit)
  (transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 wf)sfit)rw sw U L S H donor typed wf).
Qed.
Print Assumptions number.
Print Assumptions prepare.
