(** If the unchanged operator is identified by its reflexivity proof, the
    ordinary typing slot immediately below it supplies product formation. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRules Require Classifier Ports.
From ManuscriptMeasuredCongruence Require Input.
From ManuscriptEqualityFamily Require Endpoint.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation node:=RuleGraph.reflexivity_rule.
Definition product (a:env):=binary TPi(a 4)(a 5).
Definition operator (a:env):env:=fun i=>nth i[a 0;a 1;a 2;Zero;a 6;product a]Zero.
Definition key a p:=RuleGraph.digit node(operator a)[p].
Theorem from_tickets G W R small lo out a op arg
 (inner:derives G(Ports.ticket W R small lo node(operator a)[op]))
 (site:Input.data G W R lo out a(key a op)arg):
 derives G(Input.result out a(key a op)arg).
Proof.
 pose(child:=Ports.child G W R small lo node(operator a)[op] 0 eq_refl ltac:(cbn;lia) inner).
 pose(formed:=Trace.specialize G Joint.extra small op(a 0)(a 1)(a 6)(product a)W R
   (and_left _ _ _ inner)(and_left _ _ _ child)(and_right _ _ _ child)).
 eapply(ManuscriptEqualityFamily.Endpoint.from_classifier _ _ _ _ _ _ _ _ site).
 exact(ManuscriptMeasuredRules.Classifier.grow _ _ _ _ _ _ _ _ (Ports.grow _ _ _ _ _ _ _ _ inner)
  (Conversion.premise G node(operator a)[op]0)formed).
Qed.
Print Assumptions from_tickets.
