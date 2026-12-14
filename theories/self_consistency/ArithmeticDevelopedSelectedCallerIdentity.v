(** A callee which returns variable zero makes the original caller's result
    classifier equal to the classifier of its right child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticDevelopedRegisteredOperator ArithmeticFusedSelectedTypedMarkView
 ArithmeticDevelopedSelectedCodomain ArithmeticDevelopedSelectedClassifierSquare ArithmeticDevelopedSelectedQueryReturn ArithmeticDevelopedCertifiedShift
 ArithmeticFusedOccurrenceCopyChoice ArithmeticProjectedRawInput ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedPathDeclarationVariableLaw ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedRegisteredDomain ArithmeticDevelopedRootOperand
 ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedOperandHeadCases ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition
 ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSourcePolicy ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticFusedSelectedPathStart
 ArithmeticSourceModelWitnesses ArithmeticFusedSelectedSortHead ArithmeticFusedMarkedCallerReturn ArithmeticFusedSymbolicDeclarationRead ArithmeticTypedModelSyntax ArithmeticOccurrenceRouteAlternatives ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
Module ArithmeticDevelopedSelectedCallerIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation named:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Theorem at_signed G X Z n D A t U label m E fn x W o cutoff box
 (mx:derives G(conditions(obs X)))(mh:derives G(model(box 0)(box 1)(Succ(box 0))))
 (callee:derives G(signed X Z n D(lam A t)U label))(selected:derives G(pick box Zero t))
 (caller:derives G(src X m E fn x W o))(outer:derives G(named cutoff U(pi(o 0)(o 1))))(domain:sc G m(o 0)):
 derives G(Eq W(o 0)).
Proof.
 eapply(ArithmeticDevelopedSelectedQueryReturn.original G X m E fn x W o mx caller).
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)U label _ (and_left _ _ _ callee)(and_right _ _ _ callee)).
 intros J f k w more depth ctx subj classifier label0 hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct k as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 pose(Q:=obs(rx f X));pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(ex:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ ctx ann);pose(dep:=successor _ _ _ depth).
 pose(basic:=and_left _ _ _ hdr);pose(cal:=and_right _ _ _ hdr).
 pose(e0:=transitivity _ _ _ _ classifier(and_left _ _ _ cal)).
 pose(eq0:=transitivity _ _ _ _ e0(ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (symmetry _ _ _ ann)(eq_reflexivity _ _))).
 assert(typed:derives J(ArithmeticTypedEnvironmentSyntax.typing Q(Succ(rn f n))(xt(rn f D)(rn f A))(rn f t)(w 4))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ basic))];eqs. }
 assert(mq:derives J(conditions Q))by(lift more mx conditions_rename).
 pose(old:=ArithmeticDevelopedSelectedCodomain.variable J(rr f box)Q(rn f n)(rn f D)(rn f A)(rn f t)(w 4)
  ltac:(lift more mh model_rename)mq ltac:(lift more selected ArithmeticFusedOccurrenceCopyChoice.picked_ren)typed).
 pose(inner:=ArithmeticDevelopedCertifiedShift.record J(syntax_bound Q)(syntax_table Q)Zero(rn f A)(w 4)(original_model _ _ mq)old).
 pose proof(more _ outer)as step;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in step.
 eapply(ArithmeticDevelopedSelectedClassifierSquare.at_product J(rn f m)(rn f cutoff)(rn f A)(w 4)(rn f(o 0))(rn f(o 1))
  (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more domain)inner).
 eapply(ArithmeticDevelopedCertifiedShift.open_witness J(rn f cutoff)(rn f U)(pi(rn f(o 0))(rn f(o 1)))_ step).
 intros K g R move row0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ eq0)as eq1;cbn[rename_formula]in eq1;rewrite ArithmeticBinaryConstructors.binary_rename in eq1.
 pose proof(and_right _ _ _ row0)as raw;rewrite ArithmeticBinaryConstructors.binary_rename in raw.
 eapply(ArithmeticDevelopedCertifiedShift.record K _ R _ _ _ (and_left _ _ _ row0));eapply ArithmeticFactTransport.transport;[|exact raw];eqs.
Qed.
Theorem at_caller G X Z n D A t U label m E fn x W o cutoff box
 (mx:derives G(conditions(obs X)))(mh:derives G(model(box 0)(box 1)(Succ(box 0))))
 (callee:derives G(signed X Z n D(lam A t)U label))(selected:derives G(pick box Zero t))
 (caller:derives G(src X m E fn x W o))(outer:derives G(named cutoff U(pi(o 0)(o 1)))):
 derives G(Eq W(o 0)).
Proof.
 pose(cap:=ArithmeticFusedSymbolicDeclarationRead.room(obs X)).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap);intros J f R N T H more _ _ _ _ mp.
 pose(X0:=rx f X);pose(Q:=obs X0);pose(P:=ArithmeticTypedModelSyntax.instance(rn f cap)R N T H).
 pose proof(more _ caller)as old;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old.
 assert(mq:derives J(conditions Q))by(lift more mx conditions_rename).
 assert(space:derives J(ArithmeticFusedMarkedCallerReturn.covers P Q)).
 { unfold ArithmeticFusedMarkedCallerReturn.covers,P,cap;rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren.
   apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
 assert(typed:derives J(ArithmeticTypedEnvironmentSyntax.typing Q(rn f m)(rn f E)(rn f x)(rn f(o 0))))by(pose(fields:=and_left _ _ _ (and_right _ _ _ old));field fields).
 pose(domain:=ArithmeticFusedSelectedSortHead.classifier_scope J Q P(rn f m)(rn f E)(rn f x)(rn f(o 0))mq mp space typed).
 eapply(at_signed J X0(rn f Z)(rn f n)(rn f D)(rn f A)(rn f t)(rn f U)(rn f label)(rn f m)(rn f E)(rn f fn)(rn f x)(rn f W)(rr f o)(rn f cutoff)(rr f box)mq
  ltac:(lift more mh model_rename));try first[exact old|exact domain|lift more selected ArithmeticFusedOccurrenceCopyChoice.picked_ren].
 - pose proof(more _ callee)as op;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in op;exact op.
 - pose proof(more _ outer)as named0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in named0;exact named0.
Qed.
Lemma repick G p k c t (eq0:derives G(Eq k c))(old:derives G(pick p k t)):derives G(pick p c t).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true p k t Zero Zero Zero);[exact old|].
 intros J f a more _ w;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 apply(ArithmeticFusedOccurrenceCopyChoice.select J(rr f p)(rn f c)(rn f t)(a 0)(and_left _ _ _ w)).
 pose(e:=more _ eq0);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ w)];eqs.
Qed.
Theorem registered_shift G X Z P w Q U D V T oh th (addr:nat->term) p n fn x C o u m raw label q y stamp A B
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))(law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq n(w 3)))
 (caller:derives G(src X(addr 0)(addr 1)fn x C o))
 (registered:derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w(addr 0)(addr 1)(addr 2)(addr 3)(addr 4)(addr 5)fn(o 10)u m(pi(o 0)(o 1))(o 9)(o 11)))
 (first:ArithmeticDevelopedOffsetInduction.bounds G p(addr 4)u m)(last:ArithmeticDevelopedOffsetInduction.bounds G p n raw label)
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key(addr 4)u m)(ArithmeticFusedOccurrenceCopyTree.key n raw label)))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))(store:derives G(ArithmeticLiftedPassConstructors.tables q))
 (edge:derives G(ArithmeticLiftedPassConstructors.seen q n raw label y stamp))(head:derives G(Eq y(lam A B))):
 derives G(named(w 4)V(pi(o 0)(o 1))).
Proof.
 assert(ck:derives G(conditions(obs X)))by field auth.
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by field auth.
 pose(inputs:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(copies:=ArithmeticDevelopedRegisteredOperandCopy.copies inputs).
 pose(cand:=ArithmeticDevelopedOperandHeadCases.at_root G X Z P w addr fn(pi(o 0)(o 1))(o 10)u m(o 9)(o 11)p n raw label q y stamp A B
  (and_left _ _ _ fund)level copies registered first last past leaf store edge head).
 pose(no:=ArithmeticDevelopedRegisteredLeafCallee.rigid G X(addr 0)(addr 1)fn x C o ck caller).
 assert(chosen:derives G(pick(ArithmeticFusedSelectedQuerySource.box w)(w 4)fn)).
 { eapply or_elim;[exact cand|apply false_elim;eapply imp_elim;[apply under;exact no|apply here]|exact(and_left _ _ _ (here _ _))]. }
 pose(source:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p addr fn(pi(o 0)(o 1))(o 10)u m(o 9)(o 11)n raw label(and_left _ _ _ fund)level registered first last past).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ registered))).
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)).
 assert(zero:derives G(Eq(addr 2)Zero)).
 { eapply(ArithmeticAdditionCancellation.cancel_left G(addr 2)Zero(w 0)).
   eapply transitivity;[apply symmetry;exact dep|eapply transitivity;[exact(and_left _ _ _ source)|apply symmetry,arithmetic,addition_zero]]. }
 exact(ArithmeticDevelopedRegisteredDomain.whole G X P w(addr 2)(addr 0)(addr 1)(addr 3)(addr 4)(addr 5)fn x C o V ck copies law loc caller
  (repick _ _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ source)))chosen)zero).
Qed.
End ArithmeticDevelopedSelectedCallerIdentity.
Print Assumptions ArithmeticDevelopedSelectedCallerIdentity.at_signed.
