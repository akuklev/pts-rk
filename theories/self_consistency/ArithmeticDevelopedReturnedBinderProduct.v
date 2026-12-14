(** At a physical firing retaining its lambda body, identify the body's
    signed row and read the returned binder at its observed classifier grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedPhysicalCallerGrades ArithmeticDevelopedReturnedProductGrades ArithmeticDevelopedReturnedBinderGrades ArithmeticDevelopedReturnedBinderOrigin
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticRankedRedexProgram
 ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyInterface ArithmeticBinaryConstructors
 ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedReturnGradeInduction ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCompactVariableOrigin
 ArithmeticTypingFunctionality ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSelectedTypedMarkTable ArithmeticDevelopedSelectedBody ArithmeticParallelPassBounds ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticDevelopedLowerSortReturn.
Module ArithmeticDevelopedReturnedBinderProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation call_rule:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Lemma child G X Z p old s r d F D C ca i cb j(mm:derives G(conditions(obs X)))(frame0:frame G p old s d r F)
 (signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))(formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j)):
 derives G(node X Z(Succ(s 1))(xt D(r 2))(r 3)C(r 11)).
Proof.
 pose(actual:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formation))).
 pose(code:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned G p old s d r F frame0)).
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z true(s 1)D(r 2)(r 3)(pi(r 2)C)(r 4)_ (and_left _ _ _ signed)(and_right _ _ _ signed)).
 intros J f a v g W al bl more stamp sorted ty ann body;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(Q:=obs(rx f X));pose(mc:=ltac:(lift more mm conditions_rename):derives J(conditions Q)).
 pose proof(more _ actual)as old0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in old0.
 pose(same:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mc)(normal_model _ _ mc)ty old0).
 pose proof(more _ code)as actual_stamp;cbn[rename_formula]in actual_stamp;unfold ArithmeticRankedRedexProgram.binder_stamp in actual_stamp;rewrite !ArithmeticCallSyntax.pair_rename in actual_stamp.
 pose(labels:=transitivity _ _ _ _ (symmetry _ _ _ stamp)actual_stamp).
 pose(id:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 eapply ArithmeticFactTransport.transport;[|exact body];eqs.
Qed.

Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation calibrated:=ArithmeticDevelopedReturnedBinderGrades.calibrated.

Local Abbreviation classifier:=ArithmeticDevelopedReturnedProductGrades.classifier.
Lemma at_classifier_observer G K M Y X Z q m v s t y script ct jt l L H da di db dj parent i j
 (mk:derives G(conditions K))(mm:derives G(conditions M))(mx:derives G(conditions(obs X)))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(classifier K s y script ct jt))(out:derives G(Eq(s 6)(pi L H)))
 (after:derives G(grades Y(s 0)(s 1)L H da di db dj))(ih:ArithmeticDevelopedLowerSortReturn.witness G M parent)(strict:derives G(Le(Succ(s 8))parent))
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(physical:derives G(rank q))
 (kid:derives G(node X Z(Succ(s 0))(xt(s 1)(s 3))t(s 4)l))(read:derives G(read0 q m t l i j)):
 derives G(And(Eq di i)(Eq dj j)).
Proof.
 eapply(ArithmeticDevelopedSelectedBody.from_observer G q m X Z(Succ(s 0))(xt(s 1)(s 3))t(s 4)l i j _ table source kid physical read).
 intros J f a more limits data;cbn[rename_formula].
 pose proof(and_left _ _ _ (and_right _ _ _ data))as declared.
 pose proof(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))as before.
 rewrite ArithmeticBinaryConstructors.binary_rename in before.
 pose proof(more _ out)as ends;cbn[rename_formula]in ends;rewrite ArithmeticBinaryConstructors.binary_rename in ends.
 pose(common:=ArithmeticDevelopedReturnedProductGrades.at_classifier J(rename_parameters f K)(rename_parameters f M)(obs(rx f X))(rename_parameters f Y)
 (rn f v)(act f s)(rn f y)(rn f script)(rn f ct)(rn f jt)(a 0)(a 4)(rn f L)(rn f H)
 (a 3)(rn f i)(a 9)(rn f j)(rn f da)(rn f di)(rn f db)(rn f dj)(rn f parent)
 ltac:(lift more mk conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mx conditions_rename)ltac:(lift more my conditions_rename)
 ltac:(lift more km ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift more fit ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)ltac:(lift more paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
 ltac:(lift more entry ArithmeticDevelopedReturnedProductGrades.classifier_ren)declared ends before ltac:(lift more after ArithmeticRankedLookupInterfaces.grades_ren)
 (ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)(more _ strict)).
 apply and_intro;apply symmetry;[exact(and_left _ _ _ common)|exact(and_right _ _ _ common)].
Qed.

Lemma at_observer G K M N Y X Z q m v s t x h y script l L H da di db dj parent i j
 (mk:derives G(conditions K))(mm:derives G(conditions M))(mx:derives G(conditions(obs X)))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(lower K s t x h y script))(out:derives G(Eq(s 6)(pi L H)))
 (after:derives G(grades Y(s 0)(s 1)L H da di db dj))(ih:derives G(past M N parent))(strict:derives G(Le(Succ(s 8))parent))
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(physical:derives G(rank q))
 (kid:derives G(node X Z(Succ(s 0))(xt(s 1)(s 3))t(s 4)l))(read:derives G(read0 q m t l i j)):
 derives G(And(Eq di i)(Eq dj j)).
Proof.
 exact(at_classifier_observer G K M Y X Z q m v s t y script(s 9)(s 10)l L H da di db dj parent i j
  mk mm mx my km fit paid(ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry)out after
  (ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)strict table source physical kid read).
Qed.

Lemma at_classifier G K M Y X Z p m v s t y script ct jt l L H da di db dj parent
 (mk:derives G(conditions K))(mm:derives G(conditions M))(mx:derives G(conditions(obs X)))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(classifier K s y script ct jt))(out:derives G(Eq(s 6)(pi L H)))
 (after:derives G(grades Y(s 0)(s 1)L H da di db dj))(ih:ArithmeticDevelopedLowerSortReturn.witness G M parent)(strict:derives G(Le(Succ(s 8))parent))
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(bank:derives G(ArithmeticUniformStampObservers.models p))
 (kid:derives G(node X Z(Succ(s 0))(xt(s 1)(s 3))t(s 4)l)):calibrated G p m t l di dj.
Proof.
 intros J f i j more seen.
 eapply(at_classifier_observer J(rename_parameters f K)(rename_parameters f M)(rename_parameters f Y)(rx f X)(rn f Z)(pars(act f p))(rn f m)(rn f v)
 (act f s)(rn f t)(rn f y)(rn f script)(rn f ct)(rn f jt)(rn f l)(rn f L)(rn f H)(rn f da)(rn f di)(rn f db)(rn f dj)(rn f parent)i j).
 all:try first[lift more mk conditions_rename|lift more mm conditions_rename|lift more mx conditions_rename|lift more my conditions_rename|
 lift more km ArithmeticTypedSourceTransfer.includes_rename|lift more fit ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
 lift more paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|lift more entry ArithmeticDevelopedReturnedProductGrades.classifier_ren|
 lift more after ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)|exact(more _ strict)|
 lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more source)|exact seen].
 - pose proof(more _ out)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof(more _ bank)as a;rewrite ArithmeticUniformStampObservers.models_ren in a;field a.
 - pose proof(more _ kid)as a;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in a;exact a.
Qed.
Lemma at_body G K M N Y X Z p m v s t x h y script l L H da di db dj parent
 (mk:derives G(conditions K))(mm:derives G(conditions M))(mx:derives G(conditions(obs X)))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(lower K s t x h y script))(out:derives G(Eq(s 6)(pi L H)))
 (after:derives G(grades Y(s 0)(s 1)L H da di db dj))(ih:derives G(past M N parent))(strict:derives G(Le(Succ(s 8))parent))
 (table:derives G(chart X Z))(source:derives G(rank(src X)))(bank:derives G(ArithmeticUniformStampObservers.models p))
 (kid:derives G(node X Z(Succ(s 0))(xt(s 1)(s 3))t(s 4)l)):calibrated G p m t l di dj.
Proof.
 exact(at_classifier G K M Y X Z p m v s t y script(s 9)(s 10)l L H da di db dj parent
  mk mm mx my km fit paid(ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry)out after
  (ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)strict table source bank kid).
Qed.

Theorem at_firing G X Z R P p q old s r d F D C ca i cb j K M N Y v z returned T xr h yr script
 L H ca0 av0 cb0 bv0 A t A1 t1 copy label flag
 (mm:derives G(conditions(obs X)))(mk:derives G(conditions K))(mc:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(paid:derives G(funds v M))
 (alg:ArithmeticUniformSweepProvenance.rules(clocked R P))(call:site G(clocked R P)p q d(call_rule old)s(r 9))
 (edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))
 (formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script))
 (output:derives G(Eq T(pi L H)))
 (after:derives G(grades Y(s 1)D L H ca0 av0 cb0 bv0))
 (ih:derives G(past M N(s 6)))(aligned:derives G(align s r))(cp:derives G(cert(worker p s r d)copy label flag))
 (end0:derives G(post p s r d label flag))(body0:derives G(Eq(r 3)(lam A t)))(result:derives G(Eq(r 9)(lam A1 t1))):
 derives G(read0(pars p)(s 1)(r 9)label av0 bv0).
Proof.
 pose(child0:=child G X Z p old s r d F D C ca i cb j mm fr signed formation).
 pose(strict:=and_left _ _ _ (ArithmeticDevelopedPhysicalCallerGrades.strict G X Z R P p q d old s r F D C ca i cb j mm alg call edges children fr signed formation)).
 pose(value:=at_body G K M N Y X Z p(Succ(s 1))v(slots(s 1)D z(r 2)C returned T ca i cb j)(r 3)xr h yr script(r 11)L H ca0 av0 cb0 bv0(s 6)
 mk mc mm my km mn fit paid entry output after ih strict(and_left _ _ _ signed)model0(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)child0).
 exact(ArithmeticDevelopedReturnedBinderGrades.from_binder G p s r d old F copy label flag A t A1 t1 av0 bv0 fr aligned cp end0 body0 result value).
Qed.
End ArithmeticDevelopedReturnedBinderProduct.
Print Assumptions ArithmeticDevelopedReturnedBinderProduct.at_firing.
