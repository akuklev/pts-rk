(** Propagate a selected declaration's price through the signed application
    spine in the destination itself. Each induction hypothesis takes the
    compact typing of its operator, reconstructed from the parent's rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticNeutralSpineGrade ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineTerminal
 ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineClosed ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedDependentReturn
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedRetainedSelectedDomain ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedClassifierNormal
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticRankedOccurrenceInduction ArithmeticDiscreteOrder ArithmeticTypedProductGrades ArithmeticSourceModelWitnesses
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticOriginalApplicationOccurrences ArithmeticFusedCompactSpineChild ArithmeticFusedSpineCapturedPrice
 ArithmeticFusedSortGradeInduction ArithmeticFusedSelectedSpineLeaf ArithmeticTypedSourceLeafPackets.
Module ArithmeticFusedFundedSpinePrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation recpt:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation dest:=ArithmeticFusedSpineCapturedPrice.checker. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation frame:=ArithmeticFusedOccurrenceCopySpineFrame.frame.
Definition source(e:fs):=HereditaryNormalParameters(e 26)(e 27)(e 28)(e 29)(e 30)(e 31)(e 32)(e 33).
Definition action(e:fs)(_:term)t T (_:term)u(_:term):=Imp(typed(source e)(e 1)(e 2)t T)(Or(inert(e 25)u)(priced(dest e)(e 24)(e 1)(e 2)T)).
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive action _ _ _ _).
 - intros;apply bounded_imp;[apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded]|].
   apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply bounded_and;
   [apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.classified_bounded]].
 - intros p q d n t l g h E;unfold action,source,dest;repeat rewrite E;reflexivity.
 - intros;unfold action;cbn[rename_formula];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticNeutralSpineGrade.priced_ren;reflexivity.
 - intros;unfold action;cbn[subst_formula];rewrite ArithmeticFusedSortGradeInduction.typed_sub,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticNeutralSpineGrade.priced_sub;reflexivity.
Defined.

Lemma price G Q M w n k C D A B g rank f T (mq:derives G(conditions Q))(mm:derives G(conditions M))
 (sq:derives G(size Q w))(paid:derives G(funds w M))(rt:derives G(recpt M n k C D A B g))(number:derives G(num M g rank))
 (fn:derives G(ty Q(Succ n)C f T))(lk:derives G(fact(syntax_table M)(Succ(syntax_bound M))Lookup[C;k;T])):
 derives G(priced M rank(Succ n)C T).
Proof.
 apply and_intro;[exact(ArithmeticDevelopedClassifierNormal.fixed G Q M w(Succ n)C f T mq mm sq paid fn)|].
 eapply(ArithmeticTypedEnvironment.class_intro G M rank(Succ n)C T g rank);
 [exact number|apply reflexive|exact(ArithmeticFusedSelectedDependentReturn.formation G M n k C D A B g T mm rt lk)].
Qed.

Theorem through G X e w n D A B g t T l u a (Q:=source e)(M:=obs X)(dest0:dest e=M)(depth:e 1=Succ n)
 (mx:derives G(ready X))(mq:derives G(conditions Q))(sq:derives G(size Q w))(paid:derives G(funds w M))
 (rt:derives G(recpt M n(e 3)(e 2)D A B g))(number:derives G(num M g(e 24)))(room:derives G(Le(e 6)(e 25)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))(head:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))
 (row:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))(copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a))
 (small:derives G(typed Q(e 1)(e 2)t T)):derives G(Or(inert(e 25)u)(priced M(e 24)(e 1)(e 2)T)).
Proof.
 pose(mm:=and_left _ _ _ mx).
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 eapply imp_elim;[rewrite <-dest0;eapply(ArithmeticFusedOccurrenceCopySpineFold.through G motive X e t T l u a mx ct cc _ head row copy)|exact small].
 Unshelve. constructor.
 all:intros J h z Y m ez ey f x E o uf ux bl br fr branch previous;subst Y;destruct fr as [src fn arg left right top copied].
 all:assert(dst1:dest z=rename_parameters h M)by(rewrite <-dest0;unfold dest;repeat rewrite ez;reflexivity).
 all:assert(src1:source z=rename_parameters h Q)by(unfold source,Q;repeat rewrite ez;reflexivity).
 all:assert(cap:derives J(Le(app uf ux)(z 25)))by(eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3(and_left _ _ _ copied)))|unfold box;rewrite !ez;exact(m _ room)]).
 all:change(derives J(Imp(typed(source z)(z 1)(z 2)(app f x)E)(Or(inert(z 25)(app uf ux))(priced(dest z)(z 24)(z 1)(z 2)E)))).
 all:rewrite src1,dst1;apply imp_intro.
 all:pose(qj:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters h Q))).
 all:pose(mj:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters h M))).
 all:pose(ij:=ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename):derives J(inc(rename_parameters h Q)(rename_parameters h M))).
 all:pose(kid:=ArithmeticFusedCompactSpineChild.operator _ (rename_parameters h Q)(rename_parameters h M)(z 1)(z 2)f x E(pi(o 0)(o 1))
   (under _ _ _ qj)(under _ _ _ mj)(under _ _ _ ij)(here _ _)(under _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src))))).
 all:assert(id:derives J(inc(rename_parameters h M)(rename_parameters h M)))by
   (apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mj)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mj)|apply and_intro;apply reflexive]]).
 - eapply or_elim;[apply under;exact previous|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under,under;exact cap|apply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|]].
     eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply under,under;exact cap].
   + eapply and_right;eapply(ArithmeticFusedSpineCapturedPrice.propagate _ (ren h X)(rename_parameters h M)(z 24)(z 1)(z 2)f x E o).
     * apply under,under;exact mj.
     * apply under,under;exact id.
     * apply under,under;exact src.
     * rewrite(ez 1),depth,(ez 2),(ez 24);cbn[rename_term].
       eapply(price _ (rename_parameters h Q)(rename_parameters h M)(rn h w)(rn h n)(rn h(e 3))(rn h(e 2))(rn h D)(rn h A)(rn h B)(rn h g)(rn h(e 24))f(pi(o 0)(o 1))).
       all:try(apply under,under;first[exact qj|exact mj|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
        lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|lift m rt ArithmeticFusedPathDeclarationProductReceipt.receipt_ren|unfold num in number;lift m number fact_rename]).
       -- apply under;rewrite <-(ez 2);change(Succ(rn h n))with(rn h(Succ n));rewrite <-depth,<-(ez 1);exact(and_left _ _ _ kid).
       -- rewrite <-(ez 2),<-(ez 3);match goal with |-derives (?H::?J) _=>field(here J H)end.
 - change(derives J(Imp(typed(source z)(z 1)(z 2)f(pi(o 0)(o 1)))(Or(inert(z 25)uf)(priced(dest z)(z 24)(z 1)(z 2)(pi(o 0)(o 1))))))in previous.
   rewrite src1,dst1 in previous.
   eapply or_elim;[exact(imp_elim _ _ _ (under _ _ _ previous)kid)|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under,under;exact cap|apply here]|apply or_right].
   eapply and_right;eapply(ArithmeticFusedSpineCapturedPrice.propagate _ (ren h X)(rename_parameters h M)(z 24)(z 1)(z 2)f x E o).
   + apply under,under;exact mj.
   + apply under,under;exact id.
   + apply under,under;exact src.
   + apply here.
Qed.
End ArithmeticFusedFundedSpinePrice.
Print Assumptions ArithmeticFusedFundedSpinePrice.through.
