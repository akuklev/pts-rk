(** Follow the actual old body child at the same occurrence. The
    receiver's service clock and the predecessor of h may differ. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptDeletionWalk Require Rules Abstraction LambdaRule.
From ManuscriptPricedOneConversion Require Lambda.
From ManuscriptRetainedEntry Require Entry View Credit.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedChain Require Spine Reached Point.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation ctx:= (Rules.coords intro_lam).
Definition level layers kind:=forall G p x w s d h,
 Reached.site G p x w->Step.prices G p x w d h->derives G(Eq(x 0)(Spine.code layers kind s))->
 derives G(Step.selected p x w d h).
Lemma raised G p a w t s d h n kind (ih:level n kind)
 (ambient:derives G(subst_formula p Entry.ambient))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (site:View.data G p a w t)(prices:Step.prices G p(ctx a)w d h)
 (child:derives G(Eq(a 8)(Spine.code n kind s))):
 derives G(Step.selected p(ctx a)w d h).
Proof.
 apply(Step.from_view G p a w t d h site prices).
 intros J f m i j;cbv zeta;intros live credit pred cost.
 pose proof(m _ ambient)as fund;rewrite ArithmeticFormulaActions.rename_subst_formula in fund.
 pose proof(m _ old)as src;rewrite model_ren in src.
 pose proof(m _ child)as key;cbn [rename_formula]in key;rewrite Spine.code_ren in key.
 exact(ih J(act f p)(Abstraction.body_row(act f a))(Credit.state(act f a)(act f w)(act f t)i)
 (act f s)(Succ(rn f d))j(Reached.child _ _ _ _ _ _ fund src live credit)cost key).
Qed.
Theorem from_packet G p a w s d h n kind (ih:level n kind)
 (ambient:derives G(subst_formula p Entry.ambient))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (data:LambdaRule.packet G p a w)(guard:derives G(Request.test State.formula p(ctx a)w))
 (prices:Step.prices G p(ctx a)w d h)(child:derives G(Eq(a 8)(Spine.code n kind s))):
 derives G(Step.selected p(ctx a)w d h).
Proof.
 eapply(Entry.from_packet G p a w _ ambient old data guard);intros J f m t live;rewrite Step.selected_ren.
 pose proof(m _ ambient)as fund;rewrite ArithmeticFormulaActions.rename_subst_formula in fund.
 pose proof(m _ old)as src;rewrite model_ren in src.
 pose proof(m _ child)as key;cbn [rename_formula]in key;rewrite Spine.code_ren in key.
 pose(paid:=Step.move _ _ _ _ _ _ _ _ m prices).
 assert(eq:derives J(Eq(ctx(act f a)0)(rn f(ctx a 0)))).
 { change(derives J(Eq(ctx(act f a)0)(rn f(Lambda.key(a 3)(a 4)(a 5)(a 6)(a 7)(a 8))))).
   rewrite Lambda.key_ren;apply eq_reflexivity. }
 exact(raised J(act f p)(act f a)(act f w)t(act f s)(rn f d)(rn f h)n kind ih fund src live
 (Point.prices_at _ _ _ _ _ _ _ paid eq)key).
Qed.
Print Assumptions from_packet.
