(** Transport a retained binder's two prices across the literal raw and
    marked substitutions. The old and new rank observations may be independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticUniformLambdaView ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampProgram ArithmeticFusedSymbolicRetainedGrades ArithmeticDevelopedReturnedBinderOrigin
 ArithmeticDevelopedOffsetBinderGrades ArithmeticFusedOccurrenceCopyInterface ArithmeticRankedRedexProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticDevelopedNestedArgumentPrice ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassConstructors ArithmeticStampCopyProgram ArithmeticFusedPathDeclarationNestedReturn ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticOccurrenceCopyCarrier.
Module ArithmeticDevelopedRawRetainedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sel p n k t l g:=(ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g).
Local Abbreviation scope p n t:=(ArithmeticCheckerFacts.fact(p 3)(Succ(p 1))Scope[n;t]).
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation read p:=(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)).
Local Abbreviation view:=ArithmeticDevelopedReturnedBinderOrigin.at_view.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation box:=ArithmeticDevelopedNestedArgumentPrice.box. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Definition change p q cb n d e x xl g h A t l root flag B u a out last:=
 And(bank p)(And(bank q)(And(cm cb)(And(row p d n x xl g h)(And(scope p n x)
 (And(row p d(Succ n)(lam A t)l root flag)(And(row q e n(lam B u)a out last)
 (And(cp cb Zero x xl(lam A t)l(lam B u)a)(sel p(Succ n)Zero(lam A t)l g)))))))).
Lemma change_ren p q cb n d e x xl g h A t l root flag B u a out last f:
 rename_formula f(change p q cb n d e x xl g h A t l root flag B u a out last)=
 change(rr f p)(rr f q)(rr f cb)(rn f n)(rn f d)(rn f e)(rn f x)(rn f xl)(rn f g)(rn f h)(rn f A)(rn f t)(rn f l)(rn f root)(rn f flag)(rn f B)(rn f u)(rn f a)(rn f out)(rn f last).
Proof. unfold change;cbn[rename_formula];rewrite !ArithmeticUniformStampObservers.models_ren,ArithmeticOccurrenceCopyDescent.models_ren,!ArithmeticUniformStampObservers.row_ren,ArithmeticCheckerFacts.fact_rename,
 ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma source_view G p q cb n d e x xl g h A t l root flag B u a out last al bl ag bg dom ah bh i j
 (step:derives G(change p q cb n d e x xl g h A t l root flag B u a out last))
 (old:derives G(part p d(Succ n)A t l root al bl ag bg dom ah bh))(known:derives G(read p(Succ n)(lam A t)l i j)):
 derives G(read q n(lam B u)a i j).
Proof.
 assert(r0:derives G(row p d(Succ n)(lam A t)l root flag))by(field step).
 pose(rd:=view G p d(Succ n)(lam A t)l root flag A t al bl ag bg dom ah bh dom bg(eq_reflexivity _ _)r0 old(and_intro _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _))).
 assert(mp:derives G(bank p))by(field step).
 pose(comp:=ArithmeticDevelopedOffsetBinderGrades.agree G(ArithmeticUniformRankedNodes.pars p)(ArithmeticUniformRankedNodes.pars p)(Succ n)(Succ n)(lam A t)l i j dom bg ltac:(field mp)ltac:(field mp)known rd).
 eapply(ArithmeticUniformLambdaView.observe G q e n B u a out last _ ltac:(field step)ltac:(field step)).
 intros J f al1 bl1 ag1 bg1 dom1 ah1 bh1 more dst.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ step)as st;rewrite change_ren in st.
 pose proof(more _ old)as old0;rewrite ArithmeticUniformLambdaView.parts_ren in old0.
 pose(prices:=ArithmeticFusedSymbolicRetainedGrades.through J(rr f p)(rr f q)(rr f cb)(rn f d)(rn f n)(rn f x)(rn f xl)(rn f g)(rn f h)(Succ(rn f n))(rn f A)(rn f t)(rn f l)(rn f root)
 (rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f ah)(rn f bh)(rn f e)(rn f n)(rn f B)(rn f u)(rn f a)(rn f out)al1 bl1 ag1 bg1 dom1 ah1 bh1 Zero
 ltac:(field st)ltac:(field st)ltac:(field st)ltac:(field st)ltac:(field st)old0 dst ltac:(field st)ltac:(field st)).
 eapply(view J(rr f q)(rn f e)(rn f n)(lam(rn f B)(rn f u))(rn f a)(rn f out)(rn f last)(rn f B)(rn f u)al1 bl1 ag1 bg1 dom1 ah1 bh1(rn f i)(rn f j));
 [apply eq_reflexivity|field st|exact dst|].
 apply and_intro;apply symmetry;eapply transitivity;[exact(more _ (and_left _ _ _ comp))|exact(and_left _ _ _ prices)|exact(more _ (and_right _ _ _ comp))|exact(and_right _ _ _ prices)].
Qed.
Theorem through G p q cb n d e x xl g h A t l root flag B u a out last i j
 (step:derives G(change p q cb n d e x xl g h A t l root flag B u a out last))(known:derives G(read p(Succ n)(lam A t)l i j)):
 derives G(read q n(lam B u)a i j).
Proof.
 eapply(ArithmeticUniformLambdaView.observe G p d(Succ n)A t l root flag _ ltac:(field step)ltac:(field step)).
 intros J f al bl ag bg dom ah bh more src;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ known)as k;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren,ArithmeticBinaryConstructors.binary_rename in k.
 eapply(source_view J(rr f p)(rr f q)(rr f cb)(rn f n)(rn f d)(rn f e)(rn f x)(rn f xl)(rn f g)(rn f h)(rn f A)(rn f t)(rn f l)(rn f root)(rn f flag)
 (rn f B)(rn f u)(rn f a)(rn f out)(rn f last)al bl ag bg dom ah bh(rn f i)(rn f j));[lift more step change_ren|exact src|exact k].
Qed.
Local Abbreviation stamp:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation cpmark:=ArithmeticStampCopyProgram.model.
Local Abbreviation syntax:=ArithmeticCheckerFacts.model.
Lemma at_operator_view G p q grid (v:nat->term) n d e gh agf outG outF A t B u i j al bl ag bg dom ah bh
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(syntax(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(cpmark(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (src:derives G(part p d n(v 7)(v 11)(stamp beta v)gh al bl ag bg dom ah bh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (actual:derives G(obs grid beta v))(output:derives G(row q e n(v 12)(v 13)outG outF))
 (before:derives G(Eq(v 11)(lam A t)))(after:derives G(Eq(v 12)(lam B u)))
 (known:derives G(read p(Succ n)(v 11)(v 17)i j)):derives G(read q n(v 12)(v 13)i j).
Proof.
 pose(header:=and_left _ _ _ src);pose(child:=and_right _ _ _ src).
 pose(grade:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ header)).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ header)).
 pose(actions:=and_right _ _ _ (and_right _ _ _ actual)).
 assert(copy0:derives G(cp(box grid)Zero(v 8)(v 10)(lam A t)(v 17)(lam B u)(v 13))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actions)| |exact(and_left _ _ _ actions)];eqs. }
 assert(old:derives G(row p d(Succ n)(lam A t)(v 17)bg bh)).
 { eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|apply eq_reflexivity|exact before|].
   pose(br:=and_left _ _ _ (and_right _ _ _ child)).
   apply and_intro;[|apply and_intro];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ br)| |exact(and_left _ _ _ (and_right _ _ _ br))| |exact(and_right _ _ _ (and_right _ _ _ br))];eqs. }
 assert(select:derives G(sel p(Succ n)Zero(lam A t)(v 17)(v 15))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child)))];eqs. }
 pose(new:=ArithmeticUniformLambdaView.move G q e e n n(v 12)(lam B u)(v 13)outG outF(eq_reflexivity _ _)(eq_reflexivity _ _)after output).
 assert(step:derives G(change p q(box grid)n d e(v 8)(v 10)(v 15)agf A t(v 17)bg bh B u(v 13)outG outF)).
 { unfold change;repeat first[assumption|exact(and_intro _ _ _ raw marks)|apply and_intro]. }
 pose(k:=ArithmeticFusedOccurrenceCopyInterfaceUse.point G(ArithmeticUniformRankedNodes.pars p)(Succ n)(v 11)(v 17)(lam A t)(v 17)i j(symmetry _ _ _ before)(eq_reflexivity _ _)known).
 pose(read0:=through G p q(box grid)n d e(v 8)(v 10)(v 15)agf A t(v 17)bg bh B u(v 13)outG outF i j step k).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(ArithmeticUniformRankedNodes.pars q)n(lam B u)(v 13)(v 12)(v 13)i j after(eq_reflexivity _ _)read0).
Qed.
Theorem at_application G p q grid (v:nat->term) n d e gh fh agf outG outF A t B u i j
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(syntax(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(cpmark(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (op:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (actual:derives G(obs grid beta v))(output:derives G(row q e n(v 12)(v 13)outG outF))
 (before:derives G(Eq(v 11)(lam A t)))(after:derives G(Eq(v 12)(lam B u)))
 (known:derives G(read p(Succ n)(v 11)(v 17)i j)):derives G(read q n(v 12)(v 13)i j).
Proof.
 eapply(ArithmeticUniformLambdaView.observe G p d n(v 7)(v 11)(stamp beta v)gh fh _ mp op).
 intros J f al bl ag bg dom ah bh more src;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ actual)as act;rewrite ArithmeticLiftedPassFunctionality.observations_ren in act.
 cbn[stamp]in src;unfold bind in src;rewrite !ArithmeticCallSyntax.pair_rename in src.
 eapply(at_operator_view J(rr f p)(rr f q)(rr f grid)(rr f v)(rn f n)(rn f d)(rn f e)(rn f gh)(rn f agf)(rn f outG)(rn f outF)
  (rn f A)(rn f t)(rn f B)(rn f u)(rn f i)(rn f j)al bl ag bg dom ah bh).
 all:try first[exact src|exact act|lift more mp ArithmeticUniformStampObservers.models_ren|lift more mq ArithmeticUniformStampObservers.models_ren|lift more raw ArithmeticCheckerFacts.model_rename|
 lift more marks ArithmeticStampCopyProgram.model_rename|lift more operand ArithmeticUniformStampObservers.row_ren|lift more sc ArithmeticCheckerFacts.fact_rename|
 lift more output ArithmeticUniformStampObservers.row_ren|lift more known ArithmeticFusedPathDeclarationNestedReturn.read_ren].
 all:first[solve[pose proof(more _ before)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h]|
 solve[pose proof(more _ after)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h]].
Qed.
End ArithmeticDevelopedRawRetainedReturn.
Print Assumptions ArithmeticDevelopedRawRetainedReturn.at_application.
