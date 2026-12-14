(** Execute the context child at its original cut credit. Its actual output
    height leaves the operand height available for the borrowed weak call. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticInductionSyntax
 ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticClauseRenaming ArithmeticDomainSyntax.
From ManuscriptFormationGraph Require Children CutBranches CutPlan CutCodomain CutWalk CutCredit CutState CutRequests RuleGraph.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFundedStructural Require Stage.
From ManuscriptFundedVariable Require Visit ContextChild.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation var_rule := RuleGraph.variable.

Section ContextChild.
Context {G e v s a ps n g tape w m} (D:Stage.data G var_rule true e v s a ps n g tape w m).
Lemma past : derives G (CutRequests.history Frame.rel e s).
Proof.
 pose(X:=Inputs.ambient Var).
 assert(fee:derives G(subst_formula e(And X(CutBranches.setup Var)))).
 { change(derives G(And(subst_formula e(Inputs.ambient Var))(subst_formula e(CutBranches.setup Var)))).
   rewrite CutBranches.setup_sub,Inputs.applied.
   exact(and_intro _ _ _ (and_intro _ _ _ (Stage.geometry D)(and_intro _ _ _ (Stage.fees D)
     (Inputs.put _ _ _ _ (Stage.roots D)))) (Stage.setup D)). }
 pose(A:=Dispatch.adapters Clauses.covered).
 pose(H:=BoundedWalk.all 8 (CutState.body Frame.rel)(And X(CutBranches.setup Var))
   (CutState.bounded_body _ (CutCodomain.bounded_relation _ Frame.bounded_opened))
   (CutWalk.advance Frame.rel X A) G e fee).
 apply all_intro,imp_intro,imp_intro;do 2 apply under.
 exact(ArithmeticDomainDeductions.fresh_all _ _ H).
Qed.

Theorem open_child Z (use:forall J f, mv G J f -> forall p h,
 derives J(CutState.stored(act f e)(rn f(cj(w 2)(w 3)))p h)->
 le J(Add h(rn f(e 11)))(rn f s)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(child:=Stage.children D 0 ltac:(cbn;lia)).
 pose(port:=ContextChild.port G true e v s w tape a _ m (Stage.setup D)(Stage.geometry D)(Stage.fees D)
   (Stage.ready D)(Stage.fields D)(Stage.history D)(Depth.crossings(Visit.decoded D))(Visit.seen D)
   (Stage.num D)(Stage.context_row D)(fst child)).
 eapply(Children.open_below _ _ _ _ _ _ (snd child));intros J f h mv0 lt dep.
 pose(req:=CutBranches.moved _ _ _ _ _ _ _ _ mv0(Stage.ready D)).
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ req).
 pose(low:=CutBranches.smaller _ _ true _ _ _ _ req lt).
 pose proof(mv0 _ (fst child))as src;rewrite fact_rename in src;cbn [map]in src.
 pose(done0:=CutRequests.call J Frame.rel true(act f e)(rn f s) _ _ h _ _ _ _ _
   (CutBranches.past_move _ _ _ _ _ _ mv0 past)low src dep
   (CutBranches.seed _ _ _ _ _ _ req)(reflexive _ _)
   (transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ low)(and_right _ _ _ bounds))
   (port J f h mv0 lt dep)).
 eapply(CutState.take _ _ _ _ _ done0);intros I next p b more stored paid.
 set(j:=fun i=>next(f i)).
 assert(move:mv G I j)by(intros F H;unfold j;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(more _ (mv0 _ H))).
 rewrite ArithmeticDomainSyntax.rename_formula_comp. apply(use I j move p b).
 - unfold CutState.stored,act,j in stored|-*; cbv beta in stored|-*.
   rewrite !ArithmeticEquality.rename_term_comp in stored;exact stored.
 - pose proof(more _ (and_left _ _ _ bounds))as outer.
   change(le I b(CutCredit.cut(rn next(rn f(v 7)))(rn next(rn f(e 11)))(rn next h)))in paid.
   pose(strict:=CutCredit.donor I _ _ _ _ _ (more _ lt)paid).
   change(le I(CutCredit.cut(rn next(rn f(v 7)))(rn next(rn f(e 11)))(rn next(rn f(v 2))))(rn next(rn f s)))in outer.
   pose(fit:=ArithmeticCallBounds.forget_successor _ _ _(transitive _ _ _ _ strict outer)).
   unfold CutCredit.weak in fit;rewrite !ArithmeticEquality.rename_term_comp in fit;exact fit.
Qed.
End ContextChild.
Print Assumptions open_child.
