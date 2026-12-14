(** A surviving variable stays inert along the copied operator spine. At a
    capture, start from the actual lookup declaration and propagate its
    numerical price through each original application, using the typing of
    its read result. The ambient bound also covers a subsequent read history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticNeutralSpineGrade ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineTerminal
 ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineClosed ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedDependentReturn
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedRetainedSelectedDomain ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedClassifierNormal
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticRankedOccurrenceInduction ArithmeticDiscreteOrder ArithmeticTypedProductGrades
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticOriginalApplicationOccurrences ArithmeticFusedSpineDependentFormation ArithmeticFusedSortGradeInduction
 ArithmeticRankedLookupInterfaces.
Module ArithmeticFusedSpineCapturedPrice.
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
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ranks:=ArithmeticTypedProductGrades.bounds.

Definition checker(e:fs):=HereditaryNormalParameters(e 16)(e 17)(e 18)(e 19)(e 20)(e 21)(e 22)(e 23).
Definition action(e:fs)(_ _:term) T (_:term) u (_:term):=Or(inert(e 25)u)(priced(checker e)(e 24)(e 1)(e 2)T).
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive action _ _ _ _).
 - intros;apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply bounded_and;
   [apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.classified_bounded]].
 - intros p q d n t l g h E;unfold action,checker;repeat rewrite E;reflexivity.
 - intros;unfold action;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticNeutralSpineGrade.priced_ren;reflexivity.
 - intros;unfold action;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticNeutralSpineGrade.priced_sub;reflexivity.
Defined.

Lemma selected_operator G X M w n k C D A B g rank f y T o (mx:derives G(ready X))(mm:derives G(conditions M))
 (sq:derives G(size(obs X)w))(paid:derives G(funds w M))(rt:derives G(recpt(obs X)n k C D A B g))(number:derives G(num(obs X)g rank))
 (src:derives G(orig X(Succ n)C f y T o))(lk:derives G(fact(syntax_table(obs X))(Succ(syntax_bound(obs X)))Lookup[C;k;pi(o 0)(o 1)])):
 derives G(priced M rank(Succ n)C(pi(o 0)(o 1))).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx).
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 pose(well:=ArithmeticFusedSelectedDependentReturn.formation G Q n k C D A B g(pi(o 0)(o 1))mq rt lk).
 apply and_intro.
 - eapply(ArithmeticDevelopedClassifierNormal.fixed G Q M w(Succ n)C f(pi(o 0)(o 1))mq mm sq paid);field(and_left _ _ _ (and_right _ _ _ src)).
 - eapply(ArithmeticTypedEnvironment.class_intro G M rank(Succ n)C(pi(o 0)(o 1))g rank);
   [exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl number)|apply reflexive|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl well)].
Qed.

Lemma propagate G X M rank n D f x T o (mm:derives G(conditions M))(incl:derives G(inc(obs X)M))
 (src:derives G(orig X n D f x T o))(price:derives G(priced M rank n D(pi(o 0)(o 1)))):
 derives G(And(ranks(o 3)(o 5)rank)(priced M rank n D T)).
Proof. exact(ArithmeticNeutralSpineGrade.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm incl(and_left _ _ _ (and_right _ _ _ src))price). Qed.

Theorem through G X e w n D A B g t T l u a (M:=checker e)(depth:e 1=Succ n)
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (rt:derives G(recpt(obs X)n(e 3)(e 2)D A B g))(number:derives G(num(obs X)g(e 24)))(room:derives G(Le(e 6)(e 25)))
 (ct:derives G(ArithmeticFusedSelectedTypedMarkTable.model X(e 0)))(cc:derives G(ArithmeticOccurrenceCopyDescent.models(box e)))
 (head:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(row:derives G(ArithmeticFusedSelectedTypedMark.row X(e 0)(e 1)(e 2)t T l))
 (copy:derives G(cp(box e)(e 3)(e 4)(e 5)t l u a)):derives G(Or(inert(e 25)u)(priced M(e 24)(e 1)(e 2)T)).
Proof.
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G (obs X) M (and_left _ _ _ mx)mm(ArithmeticFusedRetainedSelectedDomain.covers G (obs X) M w sq paid)).
 eapply(ArithmeticFusedOccurrenceCopySpineFold.through G motive X e t T l u a mx ct cc _ head row copy).
 Unshelve. constructor.
 all:intros J h z Y m ez ey f x E o uf ux bl br fr;subst Y;destruct fr as [src fn arg left right top copied].
 all:assert(model_eq:checker z=rename_parameters h M)by(unfold checker,M;repeat rewrite ez;reflexivity).
 all:assert(cap:derives J(Le(app uf ux)(z 25)))by(eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3(and_left _ _ _ copied)))|unfold box;rewrite !ez;exact(m _ room)]).
 all:intros branch previous.
 all:change(derives J(Or(inert(z 25)(app uf ux))(priced(checker z)(z 24)(z 1)(z 2)E))) .
 - eapply or_elim;[exact previous|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact cap|apply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|]].
     eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|apply under;exact cap].
   + rewrite model_eq, (ez 24). eapply and_right;eapply(propagate _ (ren h X)(rename_parameters h M)(rn h(e 24))(z 1)(z 2)f x E o).
     * apply under;lift m mm conditions_rename.
     * apply under;lift m incl ArithmeticTypedSourceTransfer.includes_rename.
     * apply under;exact src.
     * rewrite(ez 1),depth,(ez 2);cbn[rename_term].
       eapply(selected_operator _ (ren h X)(rename_parameters h M)(rn h w)(rn h n)(rn h(e 3))(rn h(e 2))(rn h D)(rn h A)(rn h B)(rn h g)(rn h(e 24))f x E o).
       all:try (apply under;first[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
         lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|lift m rt ArithmeticFusedPathDeclarationProductReceipt.receipt_ren|unfold num in number;lift m number fact_rename|
         rewrite(ez 1),depth,(ez 2)in src;exact src]).
       rewrite <-(ez 2),<-(ez 3);match goal with |-derives (?H::?J) _=>field(here J H)end.
 - change(derives J(Or(inert(z 25)uf)(priced(checker z)(z 24)(z 1)(z 2)(pi(o 0)(o 1)))))in previous.
   eapply or_elim;[exact previous|apply or_left;eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact cap|apply here]|apply or_right].
   eapply and_right;eapply(propagate _ (ren h X)(checker z)(z 24)(z 1)(z 2)f x E o).
   + rewrite model_eq;apply under;lift m mm conditions_rename.
   + rewrite model_eq;apply under;lift m incl ArithmeticTypedSourceTransfer.includes_rename.
   + apply under;exact src.
   + apply here.
Qed.
End ArithmeticFusedSpineCapturedPrice.
Print Assumptions ArithmeticFusedSpineCapturedPrice.through.
