(** Internally select the shortened derivation at arbitrary retained depth.
    The old Rule certificate supplies termination; a bounded source predicate
    restricts which instructions can occur on its principal body path. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticFormulaActions ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionWalk Require Invariant Rules Services Abstraction LambdaRule.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Entry View Credit.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedWalk Require Access Schema Driver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma child_moved D G J p a f (m:moves G J f)
 (ih:derives G(Schema.goal D p(Abstraction.body_row a))):
 derives J(Schema.goal D(act f p)(Abstraction.body_row(act f a))).
Proof.
 pose proof(m _ ih)as h;unfold Schema.goal in h;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in h.
 eapply(eq_rect _ (derives J)h _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;unfold Abstraction.body_row,Abstraction.child_fields,TypingInduction.regs;
 cbn [nth rename_term];unfold TypingProgram.extend;rewrite ?ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma retained D (law:Access.laws D):Driver.branch D intro_lam.
Proof.
 intros G p a w d h site cost room good children raw ih.
 pose(env:=Reached.fixed site);pose(b:=Services.raw_banks _ p env).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(cbn;auto)ltac:(cbn;tauto)
  (transitive _ _ _ _ (LookupBanks.sz _ _ b)(LookupBanks.zw _ _ b))).
 pose(rank:=and_intro _ _ _ (cp _ _(raw 0 _ _ eq_refl))
   (and_intro _ _ _ (cp _ _(raw 1 _ _ eq_refl))(cp _ _(raw 2 _ _ eq_refl)))).
 assert(data:LambdaRule.packet G p a w) by exact((env,and_left _ _ _(Reached.service site),rank,children 0 _ _ eq_refl,Reached.fits site)).
 pose(source:=Access.child D law _ _ _ good);pose(rec:=ih 0 _ eq_refl).
 eapply(Step.from_packet _ _ _ _ _ _ (Reached.ambient site)(Reached.old site)data
  (and_right _ _ _(Reached.service site))cost).
 intros J f m t _. pose(rec':=child_moved D _ _ p a _ m rec).
 pose proof(m _ source)as allowed;rewrite Access.good_ren in allowed.
 intros I g mv i j;cbv zeta;intros live credit pred next.
 pose proof(mv _ allowed)as yes;rewrite Access.good_ren in yes.
 eapply(Schema.invoke D I (act g(act f p))(Abstraction.body_row(act g(act f a)))
   (Credit.state(act g(act f a))(act g(act f w))(act g t)i)(Succ(rn g(rn f d)))j
   (child_moved D _ _ _ _ _ mv rec')(Credit.zero credit)(Credit.fits credit)).
 - exact(mv _ (m _ room)).
 - exact yes.
 - exact(and_intro _ _ _(Credit.inputs credit)(Credit.guard credit)).
 - exact next.
Qed.
Lemma cases D (law:Access.laws D) k (member:In k types):Driver.branch D k.
Proof.
 destruct k;cbn in member;try solve[exfalso;intuition discriminate].
 all:try exact(retained D law).
 all:intros G p a w d h site price room good children original ih.
 - exact(Point.leaf _ _ _ _ _ _ Leaves.sort_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.variable_leaf(fun _=>codes[a 3])site price(eq_reflexivity _ _)).
 - exact(Point.leaf _ _ _ _ _ _ Leaves.product_leaf(fun _=>codes[a 3;a 4;a 5;a 6])site price(eq_reflexivity _ _)).
 - apply false_elim;exact(Access.application _ law _ _ _ good).
 - apply false_elim;exact(Access.conversion _ law _ _ _ good).
Qed.
Theorem run D (law:Access.laws D) G p x w d h (site:Reached.site G p x w)(price:Step.prices G p x w d h)
 (room:derives G(Le(p 21)(p 25)))(source:derives G(Access.good D p(x 0))):derives G(Step.selected p x w d h).
Proof.
 assert(funded:derives G(subst_formula p Driver.ambient)).
 { change(derives G(And(subst_formula p(Services.fixed Var))(And(subst_formula p Entry.ambient)(Le(p 21)(p 25))))).
   rewrite Services.fixed_sub;exact(and_intro _ _ _ (Reached.fixed site)(and_intro _ _ _(Reached.ambient site)room)). }
 pose(all:=TypingInduction.over_typing (Schema.schema D)Driver.ambient (Schema.small D(Access.small D law))
  (Driver.dispatch D(cases D law))G p x(Reached.old site)funded(Reached.typing site)).
 exact(Schema.invoke D G p x w d h all(Reached.zero site)(Reached.fits site)room source(Reached.service site)price).
Qed.
Print Assumptions retained.
Print Assumptions run.
