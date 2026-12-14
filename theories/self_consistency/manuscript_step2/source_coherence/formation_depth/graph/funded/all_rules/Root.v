(** The original binary row pays for the receiver at the actual parent digit. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticTowerSyntax
 ArithmeticSuccessorDeductions.
From SourceInduction Require SourceLengths.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Application Principal Reserve Packet Staged.
From ManuscriptFormationStages Require StagePrice ChildList.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedAll Require Complete PrincipalStage.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation pos := (SourceLengths.index 814).
Local Abbreviation tree W R p j := (fact R (Succ W) Tree [p;j]).

Lemma three G W R a p q bits L (raw:derives G(model W R(Succ W)))
 (bin:derives G(SourceLengths.binary_row W R(Application.code a p q)bits L)):
 derives G(Le(Succ(Succ(Succ Zero)))L).
Proof.
 eapply(ChildList.child_list G W R(RuleGraph.label RuleGraph.application a)(nc 6)
   (codes[a 0;a 1;a 4;a 5;a 6;a 7])(codes[p;q])bits L _ raw bin).
 intros J f mv b l row gap. eapply transitive;[|exact gap].
 do 3 apply ArithmeticSuccessorDeductions.successor_monotone;apply zero.
Qed.

Theorem principal G W R a body regs cs q bits L h M b T start base out
 (x:=Principal.site a body) (p:=PrincipalStage.key a body regs cs)
 (c:=PrincipalStage.parent a body regs cs q)
 (raw:derives G(model W R(Succ W)))
 (bin:derives G(SourceLengths.binary_row W R c bits L))
 (segment:derives G(ArithmeticTowerSyntax.segment h M b T))
 (last:derives G(Le(pos start L)h))
 (first:derives G(digit T b(pos start Zero)base))
 (finish:derives G(digit T b(pos start L)out))
 (initial:derives G(Le W base))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application x))
 (fn:derives G(tree W R p(PrincipalStage.goal a body regs cs)))
 (arg:derives G(tree W R q(tj(a 0)(a 1)(a 7)(a 4)))):
 derives G(Reserve.typed out(a 0)(a 1)(a 8)c).
Proof.
 apply(Reserve.put G out _ _ _ c(StagePrice.cost W c)).
 - eapply(Reserve.at_three G h M b T start Zero L base out W c segment
     (three _ _ _ x p q bits L raw bin)last first finish initial).
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 bin)initial).
 - exact(PrincipalStage.from_slots G W R a body regs cs q raw guard fn arg).
Qed.

(** The operator can also be the measured result of an arbitrary earlier rule. *)
Theorem from_operator G W R a p q bits L h M b T start base out
 (c:=Application.code a p q)
 (raw:derives G(model W R(Succ W)))
 (bin:derives G(SourceLengths.binary_row W R c bits L))
 (segment:derives G(ArithmeticTowerSyntax.segment h M b T))
 (last:derives G(Le(pos start L)h))
 (first:derives G(digit T b(pos start Zero)base))
 (finish:derives G(digit T b(pos start L)out))
 (initial:derives G(Le W base))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (op:derives G(ManuscriptFormationOperator.Packet.typed base(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (arg:derives G(tree W R q(tj(a 0)(a 1)(a 7)(a 4)))):
 derives G(Reserve.typed out(a 0)(a 1)(a 8)c).
Proof.
 apply(Reserve.put G out _ _ _ c(StagePrice.cost base c)).
 - eapply(Reserve.at_three G h M b T start Zero L base out base c segment
     (three _ _ _ a p q bits L raw bin)last first finish(reflexive _ _)).
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 bin)initial).
 - exact(Staged.produce G W R base (StagePrice.cost base c) a p q Complete.remaining raw initial
     (reflexive _ _)guard op arg).
Qed.

Print Assumptions principal.
Print Assumptions from_operator.
