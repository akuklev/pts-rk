(** Split on the source occurrence before choosing a rule for its target.
    The equal index borrows the operand. Both strict indices emit variable. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticClauseRenaming ArithmeticArgumentPruning.
From ManuscriptFullCutWalk Require Site History Donor.
Require ManuscriptFullCutWalk.Variable.
From ManuscriptFullCutObserver Require Seal Tables Schema Survivor.
From ManuscriptFundedStructural Require Stage.
From ManuscriptShiftInduction Require Selected.
From ManuscriptFormationGraph Require CutState RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutVariable Require Hit.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation node:=RuleGraph.variable.
Local Abbreviation site G e v s a ps:=(ManuscriptFullCutWalk.Site.site G Tables.X true e v s node a ps).
Local Abbreviation answer e v s:=(Selected.answer ManuscriptFullCutObserver.Schema.K e(v 0)(v 1)(v 3)s).

Theorem at_layout G e v s a ps n g tape w m (src:site G e v s a ps)
 (D:Stage.data G node true e v s a ps n g tape w m)
 (past:derives G(History.past Seal.observer e s)):derives G(answer e v s).
Proof.
 eapply(ManuscriptFullCutWalk.Variable.cases G e v s a ps n g tape w m _ D).
 - intros J f mv hit _ _;rewrite Selected.moved.
   exact(Hit.answer_at _ _ _ _ _ _ _ _ _ _ _
    (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv src)
    (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D)hit).
 - intros J f mv code j bump changed idx;rewrite Selected.moved.
   pose(site':=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ mv src).
   pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
   pose(P:=Donor.history_move _ _ _ _ _ _ mv past).
   exact(ManuscriptFullCutObserver.Survivor.from_case _ _ _ _ _ _ _ _ _ _ _ code j site' d P bump changed idx).
Qed.

Theorem at_source G e v s a ps (src:site G e v s a ps)
 (past:derives G(History.past Seal.observer e s)):derives G(answer e v s).
Proof.
 eapply(ManuscriptFullCutWalk.Variable.at_site G Tables.X e v s a ps _ src).
 intros J f move n g I l next tape w m D;rewrite !Selected.moved.
 exact(at_layout _ _ _ _ _ _ _ _ _ _ _
  (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ next
   (ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ move src))D
  (Donor.history_move _ _ _ _ _ _ next(Donor.history_move _ _ _ _ _ _ move past))).
Qed.
Print Assumptions at_source.
