(** Recover the physical body and strict grade from the signed operator
    and the actual lower checker, whose classifier is independently observed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticSelectedStampWitness
 ArithmeticUniformSweepBetaSource ArithmeticDevelopedRegisteredOperator ArithmeticFusedCompactVariableOrigin ArithmeticCapturedLowerEntry
 ArithmeticCapturedLiteralEntry ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticFactTransport ArithmeticGreedyClassifierGrades ArithmeticDevelopedSweptClassifier ArithmeticNormalizedProgram ArithmeticTypingFunctionality
 ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticDevelopedSignedLowerCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Lemma compare_types G P Q n D t U V (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (a:derives G(ty P n D t U))(b:derives G(ty Q n D t V)):derives G(Eq U V).
Proof.
 eapply(ArithmeticDevelopedSweptClassifier.together G P Q _ (ArithmeticTypedSourceTransfer.joint _ _ mp)mq).
 intros J f M more cfg ip iq.
 eapply(ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg));
 eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _);[exact ip|lift more a ArithmeticTypedEnvironmentSyntax.typing_rename|exact iq|lift more b ArithmeticTypedEnvironmentSyntax.typing_rename].
Qed.
Lemma at_mark G X Z K n D A t U l C ca i root input al0 bl0
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))
 (signed:derives G(op X Z n D(lam A t)U l))(mark0:derives G(Eq l(ArithmeticRankedRedexProgram.binder_stamp root input al0 bl0)))
 (sd:derives G(sorted K n D A ca i))(tb:derives G(ty K(Succ n)(xt D A)t C)):
 derives G(And(node X Z(Succ n)(xt D A)t C bl0)(Eq i input)).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z true n D A  t U l _ (and_left _ _ _ signed)(and_right _ _ _ signed)).
 intros J f a price g W al bl more stamp ann typed0 _ body.
 cbn[rename_formula];rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ mark0)as actual;cbn[rename_formula]in actual;unfold ArithmeticRankedRedexProgram.binder_stamp in actual;rewrite !ArithmeticCallSyntax.pair_rename in actual.
 pose(same:=transitivity _ _ _ _ (symmetry _ _ _ stamp)actual).
 pose(old_price:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ same)).
 pose(bodymark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ same)).
 pose(Q:=obs(rx f X));pose(K1:=rename_parameters f K).
 assert(mq:derives J(conditions Q))by(lift more mx conditions_rename).
 assert(mk1:derives J(conditions K1))by(lift more mk conditions_rename).
 assert(bt:derives J(ty K1(Succ(rn f n ))(xt(rn f D)(rn f A ))(rn f t )(rn f C))).
 { pose proof(more _ tb)as b;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in b;exact b. }
 pose(classifier:=compare_types _ _ _ _ _ _ _ _ mq mk1 typed0 bt).
 pose(grade:=ArithmeticGreedyClassifierGrades.agree J Q K1(rn f n )(rn f D)(rn f A )(rn f A )a(rn f ca)price(rn f i)mq mk1(eq_reflexivity _ _)ann ltac:(lift more sd ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 pose(known:=transitivity _ _ _ _ (symmetry _ _ _ grade)old_price).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact body];eqs|].
 exact known.
Qed.
Lemma from_typing G X Z K p old s r d F D U C ca i
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(fr:frame G p old s d r F)
 (signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))U(r 4)))
 (sd:derives G(sorted K(s 1)D(r 2)ca i))(tb:derives G(ty K(Succ(s 1))(xt D(r 2))(r 3)C)):
 derives G(And(node X Z(Succ(s 1))(xt D(r 2))(r 3)C(r 11))(Le(Succ i)(s 6))).
Proof.
 pose(ret:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr);pose(mark0:=and_left _ _ _ ret).
 assert(strict:derives G(Le(Succ(r 14))(s 6)))by(field ret).
 pose(result:=at_mark G X Z K(s 1)D(r 2)(r 3)U(r 4)C ca i(s 6)(r 14)(r 10)(r 11)mx mk signed mark0 sd tb).
 apply and_intro;[exact(and_left _ _ _ result)|].
 exact(ArithmeticOrderDeductions.left_equality _ _ _ _ (successor _ _ _ (symmetry _ _ _ (and_right _ _ _ result)))strict).
Qed.
Theorem at_frame G X Z K p old s r d F D U C z returned T ca i cb j xr h yr script
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(fr:frame G p old s d r F)
 (signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))U(r 4)))
 (entry:derives G(lower K(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script)):
 derives G(And(node X Z(Succ(s 1))(xt D(r 2))(r 3)C(r 11))(Le(Succ i)(s 6))).
Proof.
 pose(dom:=and_left _ _ _ (and_right _ _ _ entry)).
 pose(cod:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
 assert(sd:derives G(sorted K(s 1)D(r 2)ca i)).
 { apply and_intro;[exact(and_left _ _ _ dom)|]. field entry. }
 pose proof(and_left _ _ _ cod)as tb.
 exact(from_typing G X Z K p old s r d F D U C ca i mx mk fr signed sd tb).
Qed.
End ArithmeticDevelopedSignedLowerCallee.
Print Assumptions ArithmeticDevelopedSignedLowerCallee.at_frame.
