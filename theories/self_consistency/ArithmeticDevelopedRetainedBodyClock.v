(** Read the retained body's actual grades from its signed chart, and
    compare them with the two grades demanded at the original caller. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTreeDeductions
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedLambdaComparison ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedSelectedBody ArithmeticFusedOccurrenceCopyInterface ArithmeticDevelopedCertifiedShift ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedRestoredCodomainGrades ArithmeticDevelopedCompactPackage ArithmeticDevelopedLowerSortReturn ArithmeticRankedLookupInterfaces ArithmeticFusedOperandStamp
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticTypingRowDescent ArithmeticTypedSourceTransfer
 ArithmeticDevelopedReturnedBinderGrades ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Module ArithmeticDevelopedRetainedBodyClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation gr:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation clock:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation past:=ArithmeticDevelopedLowerSortReturn.witness.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma at_chart G X Z q m n D A t U head fee left mark ai bi result
 (outer:derives G(signed X Z n D(lam A t)U(bind head fee left mark)))(ms:derives G(rank(src X)))
 (mq:derives G(rank q))(read:derives G(rd q m t mark ai bi))
 (go:forall J f B C ca cb,mv G J f->derives J(Eq(rn f U)(pi(rn f A)(pi B C)))->
  derives J(ty(obs(rx f X))(rn f n)(rn f D)(lam(rn f A)(rn f t))(rn f U))->
  derives J(gr(obs(rx f X))(Succ(rn f n))(xt(rn f D)(rn f A))B C ca(rn f ai)cb(rn f bi))->derives J(rename_formula f result)):
 derives G result.
Proof.
 pose(chart:=and_left _ _ _ outer).
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)U(bind head fee left mark)_ chart(and_right _ _ _ outer)).
 intros J f rule w more depth ctx subj classifier label0 hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 unfold bind in label0;rewrite !ArithmeticCallSyntax.pair_rename in label0.
 pose(endmark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ label0)).
 pose(basic:=and_left _ _ _ hdr);pose(cal:=and_right _ _ _ hdr).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(ex:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ ctx ann);pose(dep:=successor _ _ _ depth).
 pose(s0:=transitivity _ _ _ _ classifier(and_left _ _ _ cal)).
 pose(eq0:=transitivity _ _ _ _ s0(ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (symmetry _ _ _ ann)(eq_reflexivity _ _))).
 assert(typed:derives J(ty(obs(rx f X))(rn f n)(rn f D)(lam(rn f A)(rn f t))(rn f U))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ basic)];eqs. }
 assert(node:derives J(ArithmeticFusedSelectedTypedMark.row(rx f X)(rn f Z)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f t)(w 4)(rn f mark))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs. }
 eapply(ArithmeticDevelopedSelectedBody.from_observer J(rr f q)(rn f m)(rx f X)(rn f Z)(Succ(rn f n))(xt(rn f D)(rn f A))(rn f t)(w 4)(rn f mark)(rn f ai)(rn f bi)_
  ltac:(lift more chart ArithmeticFusedSelectedTypedMarkTable.model_ren)(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms)node
  (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mq)ltac:(lift more read ArithmeticFusedOccurrenceCopyInterface.reading_ren)).
 intros I g w0 move bounds data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(inner:=and_left _ _ _ (and_right _ _ _ data));pose(grades:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose proof(move _ eq0)as eq1;cbn[rename_formula]in eq1;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in eq1.
 pose(eq2:=ArithmeticBinaryConstructors.binary_equal I TPi _ _ _ _ (eq_reflexivity I(rn (fun z=>g(f z))A))inner).
 eapply(go I(fun z=>g(f z))(w0 0)(w0 4)(w0 3)(w0 9)(ArithmeticSourceStageSelection.compose _ _ _ _ _ more move)(transitivity _ _ _ _ eq1 eq2)).
 - pose proof(move _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in ty0;change(rm g(obs(rx f X)))with(rm g(rm f(obs X)))in ty0;rewrite ArithmeticCapturedBetaEndpoint.model_comp in ty0;exact ty0.
 - cbn[rename_term]in grades;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in grades;exact grades.
Qed.
Lemma change_input G k t s h (eq0:derives G(Eq t s))(old:derives G(link k t h)):derives G(link k s h).
Proof.
 eapply(ArithmeticDevelopedCertifiedShift.open_witness G k t h _ old);intros J f R more row;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ row)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ row)];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ eq0)]].
Qed.
Theorem compare G X Z K F T R budget v r n k E D fn x W o U L H a i b j parent A t head fee left mark q m ai bi
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(clock Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D(lam A t)))(old:derives G(orig X(Succ n)E fn x W o))
 (outer:derives G(signed X Z n D(lam A t)U(bind head fee left mark)))(weak:derives G(link k U(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(cut:derives G(Le k n))(result:derives G(Eq W(pi L H)))(request:derives G(gr Q(Succ n)E L H a i b j))
 (ih:past G M parent)(low:derives G(Le(Succ(o 3))parent))(ms:derives G(rank(src X)))(mq:derives G(rank q))(seen:derives G(rd q m t mark ai bi)):
 derives G(And(Eq i ai)(Eq j bi)).
Proof.
 eapply(at_chart G X Z q m n D A t U head fee left mark ai bi _ outer ms mq seen);intros J f B C ca cb more shape typed grades;cbn[rename_formula].
 pose(Y:=rx f X);pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose proof(more _ weak)as shift;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in shift.
 eapply(ArithmeticDevelopedRestoredCodomainGrades.at_replacement J Y(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(lam(rn f A)(rn f t))
  (rn f fn)(rn f x)(rn f W)(rr f o)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(rn f parent)(rn f A)B C(obs Y)ca(rn f ai)cb(rn f bi)).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - lift more paid ArithmeticFusedOperandStamp.row_ren.
 - pose proof(more _ place)as at0;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in at0;exact at0.
 - lift more old ArithmeticOriginalApplicationOccurrences.origin_ren.
 - eapply ArithmeticFactTransport.transport;[|exact typed];eqs.
 - exact(change_input _ _ _ _ _ shape shift).
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
 - exact(more _ cut).
 - pose proof(more _ result)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - lift more request ArithmeticRankedLookupInterfaces.grades_ren.
 - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih).
 - exact(more _ low).
 - apply ArithmeticTypedSourceTransfer.joint;pose(h:=and_left _ _ _ cfg);lift more h conditions_rename.
 - exact grades.
Qed.
Theorem calibrate G X Z K F T R budget v r n k E D fn x W o U L H a i b j parent A t head fee left mark p
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(clock Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D(lam A t)))(old:derives G(orig X(Succ n)E fn x W o))
 (outer:derives G(signed X Z n D(lam A t)U(bind head fee left mark)))(weak:derives G(link k U(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(cut:derives G(Le k n))(result:derives G(Eq W(pi L H)))(request:derives G(gr Q(Succ n)E L H a i b j))
 (ih:past G M parent)(low:derives G(Le(Succ(o 3))parent))(ms:derives G(rank(src X)))(mp:derives G(ArithmeticUniformStampObservers.models p)):
 ArithmeticDevelopedReturnedBinderGrades.calibrated G p(Succ n)t mark i j.
Proof.
 intros J f ai bi more seen.
 eapply(compare J(rx f X)(rn f Z)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f fn)(rn f x)(rn f W)
  (rr f o)(rn f U)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(rn f parent)(rn f A)(rn f t)(rn f head)(rn f fee)(rn f left)(rn f mark)
  (ArithmeticUniformRankedNodes.pars(rr f p))(Succ(rn f n))ai bi).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - lift more paid ArithmeticFusedOperandStamp.row_ren.
 - pose proof(more _ place)as at0;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in at0;exact at0.
 - lift more old ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(more _ outer)as op;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in op;
   unfold bind in op;rewrite !ArithmeticCallSyntax.pair_rename in op;exact op.
 - pose proof(more _ weak)as sh;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in sh;exact sh.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
 - exact(more _ cut).
 - pose proof(more _ result)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - lift more request ArithmeticRankedLookupInterfaces.grades_ren.
 - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih).
 - exact(more _ low).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - pose proof(more _ mp)as md;rewrite ArithmeticUniformStampObservers.models_ren in md;exact(and_left _ _ _ (and_right _ _ _ md)).
 - exact seen.
Qed.
End ArithmeticDevelopedRetainedBodyClock.
Print Assumptions ArithmeticDevelopedRetainedBodyClock.compare.
