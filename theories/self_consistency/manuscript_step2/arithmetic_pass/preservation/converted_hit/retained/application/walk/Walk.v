(** Bounded induction on the original six-rule certificate. Both
    application hypotheses may be specialized independently in their
    physical shortened contexts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Rules Services ApplicationData.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Entry.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedWalk Require Driver.
From ManuscriptApplicationEntry Require View.
From ManuscriptApplicationDomain Require Domain.
From ManuscriptApplicationPrice Require Clocks.
From ManuscriptApplicationBranch Require Branch.
From ManuscriptApplicationWalk Require Request Dispatch Binder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Lemma child_moved G J p a fn f (mv:moves G J f)(ih:derives G(Request.goal p(ApplicationData.child fn a))):
 derives J(Request.goal(act f p)(ApplicationData.child fn(act f a))).
Proof.
 pose proof(mv _ ih)as rec;unfold Request.goal in rec;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in rec.
 eapply(eq_rect _ (derives J)rec _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros i _;apply View.child_ren.
Qed.
Lemma application:Dispatch.branch elim_app.
Proof.
 intros G p a w d h r site price strong room good kids raw ih.
 pose(both:=Domain.application_children G(p 33)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)good).
 assert(rec:forall fn,derives G(Request.goal p(ApplicationData.child fn a))).
 { intros [];[exact(ih 0 _ eq_refl)|exact(ih 1 _ eq_refl)]. }
 assert(allowed:forall fn,derives G(Domain.good(p 33)(ApplicationData.child fn a 0))).
 { intros [];[exact(and_left _ _ _ both)|exact(and_right _ _ _ both)]. }
 apply(Branch.at_site G p a w r d h site price strong kids raw).
 intros J f m I g mv t clock j fn;cbv zeta;intros reached paid extra.
 pose(child:=child_moved _ _ _ _ fn _ mv(child_moved _ _ _ _ fn _ m(rec fn))).
 pose proof(m _ (allowed fn))as member;rewrite Domain.good_ren,View.child_ren in member.
 pose proof(mv _ member)as selected;rewrite Domain.good_ren,View.child_ren in selected.
 exact(Request.invoke _ _ _ _ _ _ _ child(Reached.zero reached)(Reached.fits reached)
    (mv _ (m _ room))selected(Reached.service reached)paid extra).
Qed.
Lemma cases k(member:In k types):Dispatch.branch k.
Proof.
 destruct k;cbn in member;try solve[exfalso;intuition discriminate].
 all:try exact Binder.retained;try exact application.
 all:intros G p a w d h r site price extra room good kids raw ih.
 - exact(Point.leaf _ _ _ _ _ _ Leaves.sort_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.variable_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.product_leaf(fun _=>codes[a 3;a 4;a 5;a 6])site price(eq_reflexivity _ _)).
 - apply false_elim;eapply Domain.no_conv;exact good.
Qed.
Theorem run G p x w d h r (site:Reached.site G p x w)(price:Step.prices G p x w d h)
 (extra:derives G(Clocks.extra w r d h))(room:derives G(Le(p 21)(p 25)))
 (source:derives G(Domain.good(p 33)(x 0))):derives G(Step.selected p x w d h).
Proof.
 assert(funded:derives G(subst_formula p Driver.ambient)).
 { change(derives G(And(subst_formula p(Services.fixed Var))(And(subst_formula p Entry.ambient)(Le(p 21)(p 25))))).
   rewrite Services.fixed_sub;exact(and_intro _ _ _ (Reached.fixed site)(and_intro _ _ _(Reached.ambient site)room)). }
 pose(all:=TypingInduction.over_typing Request.schema Driver.ambient Request.small(Dispatch.dispatch cases)
 G p x(Reached.old site)funded(Reached.typing site)).
 exact(Request.invoke G p x w d h r all(Reached.zero site)(Reached.fits site)room source(Reached.service site)price extra).
Qed.
Print Assumptions application.
Print Assumptions run.
