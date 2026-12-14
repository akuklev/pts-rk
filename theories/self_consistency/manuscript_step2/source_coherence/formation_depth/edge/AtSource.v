(** Hand the site interpreter, with both table widths already paid, to a
    caller at the actual formation-end digit. *)
From Stdlib Require Import List.
From ManuscriptFormationEdge Require Site Physical Interpreter Trace.
From ManuscriptHeightEquality Require Formation Resources TraceEntry.
From ManuscriptUntaggedEquality Require SourceSeed PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticTreeCodes
 ArithmeticDomainSyntax ArithmeticDoubleTowerDomain ArithmeticCheckerArithmetization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation pi:=(binary TPi).
Definition action G (a:env):Type:=forall z cs c j r Z,
 facts G (a 20)(a 21)(Site.inputs z)->derives G(fact(a 21)(Succ(a 20))Children[cs;codes(Site.goals13 z)])->
 derives G(Eq(pair_term j(pair_term r cs))c)->derives G(Le c(a 8))->
 Interpreter.receiver G a(Physical.height cs)(z 2)(pi(z 5)(z 6))(pi(z 4)(z 6))Z->derives G Z.
Theorem from_formation G e q R H Z (frame:derives G(PriorOccurrence.frame e))
 (mark:derives G(ArithmeticBoundedDigits.digitF(e 14)(e 13)(Formation.stop e)q))
 (tables:derives G(Formation.rows e q R H))
 (use:forall J f Tag S K v,let a:=SourceSeed.params(act f(Formation.checker e q R H))Tag S K v in
  mv G J f->derives J(Resources.data a)->action J a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Trace.at_tables _ _ _ _ _ _ frame mark tables).
 intros J f Tag S K v a move data prices.
 apply(use _ _ Tag S K v move data).
 pose proof(move _ (and_left _ _ _ frame))as old;rewrite model_rename in old.
 intros z cs c j r F;exact(Interpreter.lambda_conversion J a (a 20)(a 21) z cs c j r F data old
  (and_left _ _ _ prices)(and_right _ _ _ prices)).
Qed.
Theorem at_entry G a (ready:derives G(TraceEntry.entry a)):action G a.
Proof. intros z cs c j r Z;exact(Trace.lambda_site G a z cs c j r Z ready). Qed.
Theorem from_matrix G Z (cut:derives G(ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (accepted:derives G(embed ArithmeticCheckerArithmetization.A))
 (use:forall J f a,mv G J f->a 20=rename_term f(Var 0)->a 7=rename_term f(Var 1)->
  derives J(TraceEntry.entry a)->action J a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TraceEntry.from_matrix G Z cut accepted).
 intros J f a m width proof ready;exact(use J f a m width proof ready(at_entry J a ready)).
Qed.
Print Assumptions from_formation.
Print Assumptions at_entry.
Print Assumptions from_matrix.
