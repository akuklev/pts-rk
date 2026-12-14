(** The original trace pays for the generated edge before its existing
    formation-end digit. No stage is indexed by the generated proof. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationEdge Require Site Physical Interpreter.
From ManuscriptHeightEquality Require Formation TraceEntry Resources.
From ManuscriptUntaggedEquality Require PriorOccurrence SourceSeed.
From ManuscriptPassSize Require TraceWindow.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCutTreeBudget ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration
 ArithmeticTermTowerBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticNumeralDeductions ArithmeticRawExponentBudget
 ArithmeticBoundedDigits ArithmeticTreeCodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation pi:=(binary TPi).
Lemma paid G e q (F:derives G(PriorOccurrence.frame e))
 (mark:derives G(digit(e 14)(e 13)(Formation.stop e)q)):derives G(Le(Physical.raw_space(e 0))q).
Proof.
 pose(raw:=and_left _ _ _ F).
 pose(root:=and_left _ _ _ (and_right _ _ _ F)).
 pose(L:=ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw root).
 pose(fields:=and_right _ _ _ (and_right _ _ _ F)).
 pose(seg:=and_left _ _ _ fields). pose(point:=and_right _ _ _ fields).
 pose(width:=and_left _ _ _ (and_right _ _ _ point)).
 eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 768 _ _ _ width)|].
 eapply(ArithmeticSourceWindowBudget.repeated 768 _ _ _ _ _ _ _ _ _ seg);[| |exact(and_left _ _ _ point)|exact mark].
 - eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|].
   apply ArithmeticAdditionOrder.right_monotone.
   eapply transitive;[apply(ArithmeticNumeralDeductions.order 814 768);lia|].
   apply ArithmeticRawExponentBudget.factor_right.
   eapply transitive;[apply(ArithmeticNumeralDeductions.order 76 1);lia|exact L].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(PriorOccurrence.inside _ _ Zero F(zero _ _))].
Qed.
Lemma raw_credit G a (ready:derives G(TraceEntry.entry a)):
 derives G(Le(Physical.raw_space(a 20))(a 0)).
Proof. exact(paid _ (TraceEntry.initial a) _ (and_left _ _ _ ready)
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))). Qed.
Lemma allocated_depth e q R H f Tag S K z:
 let a:=SourceSeed.params(act f(Formation.checker e q R H))Tag S K z in
 a 18=Workspace.price(a 0).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
(** The callback to Formation.prepare receives both prices on the very
    tables chosen by Formation.receive. *)
Definition room (a:nat->term):=And(Le(Physical.raw_space(a 20))(a 0))(Le(Physical.depth_space(a 20))(a 18)).
Theorem at_tables G e q R H Z (F:derives G(PriorOccurrence.frame e))
 (mark:derives G(digit(e 14)(e 13)(Formation.stop e)q))(tables:derives G(Formation.rows e q R H))
 (use:forall J f Tag S K v,let a:=SourceSeed.params(act f(Formation.checker e q R H))Tag S K v in
 mv G J f->derives J(Resources.data a)->derives J(room a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(r:=paid _ _ _ F mark).
 eapply(Formation.prepare _ _ _ _ _ _ F mark tables).
 intros J f Tag S K v move data;apply(use _ _ Tag S K v move data).
 pose proof(move _ r)as bill;cbn[rename_formula]in bill;rewrite Physical.raw_ren in bill.
 apply and_intro;[exact bill|].
 unfold room,Physical.depth_space;rewrite allocated_depth;apply ArithmeticTermTowerBounds.monotone,bill.
Qed.
Theorem lambda_site G a z cs c j r Z (ready:derives G(TraceEntry.entry a))
 (gd:facts G (a 20)(a 21)(Site.inputs z))
 (ls:derives G(fact(a 21)(Succ(a 20))Children[cs;codes(Site.goals13 z)]))
 (root:derives G(Eq(pair_term j(pair_term r cs))c))(charged:derives G(Le c(a 8)))
 (use:Interpreter.receiver G a(Physical.height cs)(z 2)(pi(z 5)(z 6))(pi(z 4)(z 6))Z):derives G Z.
Proof.
 assert(depth:derives G(Le(Workspace.price(a 0))(a 18)))by(do 7 eapply and_right;exact ready).
 pose(price:=raw_credit _ _ ready).
 pose(frame:=and_left _ _ _ ready).
 eapply(Interpreter.lambda_conversion G a (a 20)(a 21)z cs c j r Z
  (and_left _ _ _ (and_right _ _ _ ready))(and_left _ _ _ frame)price _ gd ls root charged use).
 Unshelve. eapply transitive;[apply ArithmeticTermTowerBounds.monotone,price|exact depth].
Qed.
Print Assumptions paid.
Print Assumptions raw_credit.
Print Assumptions allocated_depth.
Print Assumptions at_tables.
Print Assumptions lambda_site.
