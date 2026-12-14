(** A retained lambda in the physical callee's body forces a product in
    the original caller's classifier, before the outer substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticDevelopedRegisteredOperator ArithmeticFusedSelectedTypedMarkView
 ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedSelectedLeafClassifier ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticDevelopedCertifiedShift ArithmeticDevelopedDomainGap
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticNormalizedApplicationOrigin ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedRetainedCallerProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation named:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma at_callee G X Z n D A t U l k B C (callee:derives G(signed X Z n D(lam A t)U l))(body:derives G(shape true t))
 (outer:derives G(named k U(pi B C))):derives G(prod C).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)U l _ (and_left _ _ _ callee)(and_right _ _ _ callee)).
 intros J f rule w more depth ctx subj classifier mark header kids;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 pose(shapeU:=transitivity _ _ _ _ classifier(and_left _ _ _ (and_right _ _ _ header))).
 pose proof(more _ outer)as op;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in op.
 pose(children:=ArithmeticDevelopedDomainGap.identify J(rn f k)(rn f U)(pi(rn f B)(rn f C))(w 0)(w 4)(rn f B)(rn f C)op shapeU(eq_reflexivity _ _)).
 pose(bid:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 assert(child:derives J(ArithmeticFusedSelectedTypedMark.row(rx f X)(rn f Z)(Succ(w 17))(xt(w 18)(w 0))(rn f t)(w 4)(w 8))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs. }
 exact(ArithmeticDevelopedSelectedLeafClassifier.shifted_product J(Succ(rn f k))(w 4)(rn f C)(and_right _ _ _ children)
  (ArithmeticDevelopedRegisteredLeaf.lambda_product J(rx f X)(rn f Z)(Succ(w 17))(xt(w 18)(w 0))(rn f t)(w 4)(w 8)
  ltac:(pose(h:=and_left _ _ _ callee);lift more h ArithmeticFusedSelectedTypedMarkTable.model_ren)child ltac:(lift more body ArithmeticFusedOccurrenceCopyHead.shape_ren))).
Qed.
Lemma at_read G Q n k x U raw script W (mq:derives G(conditions Q))(product:derives G(prod U))(actual:derives G(row Q n k x U raw script W)):
 derives G(prod W).
Proof.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G U _ product);intros J f A B more eq;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 eapply(ArithmeticCapturedBinderRows.project J(rename_parameters f Q)false(rn f n)(rn f k)(rn f x)(rn f U)A B(rn f raw)(rn f script)(rn f W)_
  ltac:(lift more mq conditions_rename)eq ltac:(lift more actual ArithmeticCapturedBinderRows.row_ren)).
 intros I g lifted ar br ha hb L H next before after trace shifted left right;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 exact(ArithmeticFusedPathDeclarationRecoveredProduct.put I _ L H after).
Qed.
Theorem at_caller G X Z n D A t U l k m E fn x W o
 (mx:derives G(conditions(obs X)))(callee:derives G(signed X Z n D(lam A t)U l))(body:derives G(shape true t))
 (caller:derives G(src X m E fn x W o))(outer:derives G(named k U(pi(o 0)(o 1)))):derives G(prod W).
Proof.
 pose(fields:=and_left _ _ _ (and_right _ _ _ caller)).
 eapply(at_read G(obs X)m Zero x(o 1)(o 6)(o 7)W mx (at_callee G X Z n D A t U l k(o 0)(o 1)callee body outer)).
 apply and_intro;field fields.
Qed.
End ArithmeticDevelopedRetainedCallerProduct.
Print Assumptions ArithmeticDevelopedRetainedCallerProduct.at_caller.
