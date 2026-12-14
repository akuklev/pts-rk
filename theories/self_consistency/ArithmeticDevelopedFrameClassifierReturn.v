(** At a clocked application recover the raw beta observation and its ranked
    rows from the actual children. A single classifier read funds its return. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedRawJointReturn ArithmeticDevelopedRawCalleeFormation ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedEndpointPriceQuery
 ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticLiftedPassCases ArithmeticLiftedPassBeta ArithmeticLiftedPassProgram ArithmeticLiftedCopyBridge
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticRankedRedexProgram ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedLowerSortReturn ArithmeticTermTowerBounds ArithmeticTreeCodes
 ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedRegisteredOperandCopy ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedSourcePolicy
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup ArithmeticCapturedBetaEndpoint ArithmeticTypedEnvironmentSyntax ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticFusedPathDeclarationNestedReturn ArithmeticRankedOccurrenceInduction ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead.
Module ArithmeticDevelopedFrameClassifierReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application. Local Abbreviation cc:=ArithmeticLiftedPassBeta.coordinates.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation pass:=ArithmeticLiftedPassCases.observations.
Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation fit:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation cash:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation paid:=ArithmeticDevelopedRawCalleeFormation.fields. Local Abbreviation saved:=ArithmeticCapturedBinderRows.row. Local Abbreviation sorts:=ArithmeticDevelopedLowerSortReturn.witness.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation price:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation read p:=(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma observe G p q old s d r F Copy label flag R P (where0:site G(clocked R P)p q d(app old)s(r 9))
 (es:derives G(edges q old s r))(kids:derives G(call(clocked R P)p d old s r))(fr:frame G p old s d r F)
 (cp:derives G(cert(worker p s r d)Copy label flag)):derives G(pass(fields p)beta(cc s r label)).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled where0)).
 pose(kid:=ArithmeticLiftedPassEdges.children G(core R P)p d(app old)s _ _ _ _ _ _ kids).
 pose(mt:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)).
 pose(b:=ArithmeticLiftedCopyBridge.raw_equations G p q old s r store es).
 apply and_intro;[exact(ArithmeticLiftedPassBeta.left_label _ _ _ _ _ _ _ _ _ _ _ _ mt(and_left _ _ _ kid))|apply and_intro;[exact(and_right _ _ _ kid)|apply and_intro]].
 - exact(ArithmeticLiftedCopyBridge.fixed G p q old s d r F Copy label flag store es fr cp).
 - exact(ArithmeticLiftedPassBeta.switch _ _ _ _ _ _ _ _ (and_right _ _ _ b)(and_left _ _ _ b)(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)).
Qed.
Lemma change_mark G p d n t l b g k h (el:derives G(Eq l b))(eg:derives G(Eq g k))(old:derives G(row p d n t l g h)):
 derives G(row p d n t b k h).
Proof. apply and_intro;[|apply and_intro];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)| |exact(and_left _ _ _ (and_right _ _ _ old))| |exact(and_right _ _ _ (and_right _ _ _ old))];eqs. Qed.
Theorem at_frame G X Z K M Y p q old s d r F Copy label flag R P D U C z T ca i cb j yr script budget
 B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist V bnd c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(size:derives G(fit K budget))(fund:derives G(cash budget M))
 (where0:site G(clocked R P)p q d(app old)s(r 9))(es:derives G(edges q old s r))(kids:derives G(call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy label flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d label flag))
 (end0:derives G(Eq(r 9)(lam B u)))(known:derives G(signed X Z(s 1)D(lam(r 2)(r 3))U(r 4)))(model0:derives G(ArithmeticRankedRedexCases.model_at(src X)))
 (vk:derives G(inc V K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (limit:derives G(Le(normal_bound V)bnd))(declaration:derives G(paid K(s 1)D(r 2)(r 3)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K(s 1)D z(r 2)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K(s 1)D T c0 cost))
 (type_read:derives G(saved V(s 1)Zero z C yr script T))(last:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 i0 cb0 j0))(ih:sorts G M(s 6))
 (caller:derives G(orig X(Succ(s 1))E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(saved S(s 1)k arg(o 0)raw hist(r 2)))
 (child:derives G(price(obs X)S Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read p(s 1)(r 9)label i0 j0).
Proof.
 pose(b:=cc s r label).
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R P)p q(ArithmeticUniformSweepSite.enabled where0)).
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(mt:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)).
 pose(left:=change_mark _ _ _ _ _ _ _ _ _ _ mt(eq_reflexivity _ _)(and_left _ _ _ (ArithmeticUniformSweepBetaSource.left _ _ _ _ _ _ _ fr))).
 pose(right:=change_mark _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _ align)(and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr))).
 assert(op:derives G(signed X Z(s 1)D(lam(r 2)(r 3))U(ArithmeticLiftedPassProgram.function_label beta b))).
 {apply and_intro;[exact(and_left _ _ _ known)|]. eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ known)];eqs. }
 eapply(ArithmeticDevelopedRawJointReturn.at_fields G X Z K M Y p q b(s 1)D U C z T ca i cb j yr script budget d d(s 6)(r 5)(r 8)(s 10)flag B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist(s 3)(s 5)V bnd c0 cost).
 all:first[assumption|exact(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 where0)))|exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)|
 exact(observe G p q old s d r F Copy label flag R P where0 es kids fr cp)|exact(and_left _ _ _ post)|exact(and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r kids))].
Qed.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Ltac binary_up m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
Theorem at_signed G X Z K M Y p q old s d r F Copy label flag R P D U C z T yr script budget base
 B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist V bnd c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(size:derives G(fit K budget))(fund:derives G(cash budget M))
 (where0:site G(clocked R P)p q d(app old)s(r 9))(es:derives G(edges q old s r))(kids:derives G(call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy label flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d label flag))
 (end0:derives G(Eq(r 9)(lam B u)))(known:derives G(signed X Z(s 1)D(lam(r 2)(r 3))U(r 4)))(model0:derives G(ArithmeticRankedRedexCases.model_at(src X)))
 (vk:derives G(inc V K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (limit:derives G(Le(normal_bound V)bnd))(xk:derives G(inc(obs X)K))(basefit:derives G(fit(obs X)base))(basefund:derives G(cash base K))(product:derives G(Eq U(pi(r 2)C)))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K(s 1)D z(r 2)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K(s 1)D T c0 cost))
 (type_read:derives G(saved V(s 1)Zero z C yr script T))(last:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 i0 cb0 j0))(ih:sorts G M(s 6))
 (caller:derives G(orig X(Succ(s 1))E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(saved S(s 1)k arg(o 0)raw hist(r 2)))
 (child:derives G(price(obs X)S Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read p(s 1)(r 9)label i0 j0).
Proof.
 eapply(ArithmeticDevelopedRawCalleeFormation.at_signed G X Z K(s 1)D(r 2)(r 3)U(r 4)base _ mx mk xk basefit basefund known).
 intros J f C1 ca i cb j more prv bought;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ product)as actual;cbn[rename_formula]in actual;rewrite ArithmeticBinaryConstructors.binary_rename in actual.
 pose(cod:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ actual)prv)).
 pose proof(more _ type_read)as paid_read;rewrite ArithmeticCapturedBinderRows.row_ren in paid_read.
 assert(recv:derives J(saved(rm f V)(rn f(s 1))Zero(rn f z)C1(rn f yr)(rn f script)(rn f T))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ paid_read)];eqs|exact(and_right _ _ _ paid_read)]. }
 eapply(at_frame J(rx f X)(rn f Z)(rm f K)(rm f M)(rm f Y)(rr f p)(rr f q)old(rr f s)(rn f d)(rr f r)(ArithmeticOffsetSubstitutionSetup.rename_parameters f F)
  (rn f Copy)(rn f label)(rn f flag)R P(rn f D)(rn f U)C1(rn f z)(rn f T)ca i cb j(rn f yr)(rn f script)(rn f budget)
  (rn f B)(rn f u)(rn f L)(rn f H)(rn f ca0)(rn f i0)(rn f cb0)(rn f j0)(rn f E)(rn f fn)(rn f x)(rn f W)(rr f o)(rm f S)
  (rn f k)(rn f arg)(rn f raw)(rn f hist)(rm f V)(rn f bnd)(rn f c0)(rn f cost)).
 all:try first[exact bought|exact recv|lift more mx conditions_rename|lift more mk conditions_rename|lift more mm conditions_rename|lift more my conditions_rename|
 lift more km ArithmeticTypedSourceTransfer.includes_rename|lift more size ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|lift more fund ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ more where0)|lift more es ArithmeticLiftedPassEdges.call_edges_ren|lift more kids ArithmeticLiftedPassEdges.call_ren|
 exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr)|exact(more _ align)|lift more post ArithmeticUniformSweepBeta.post_ren|
 binary_up more end0|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more model0)|lift more vk ArithmeticTypedSourceTransfer.includes_rename|
 exact(more _ limit)|lift more argument ArithmeticFusedCompactVariableOrigin.typed_ren|lift more classifier ArithmeticWorkerBodyLabelledLambda.sorted_rename|
 binary_up more last|lift more after ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)|
 lift more caller ArithmeticOriginalApplicationOccurrences.origin_ren|lift more ms conditions_rename|lift more arg_read ArithmeticCapturedBinderRows.row_ren].
 - pose proof(more _ cp)as cp0;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,
   (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f))in cp0;exact cp0.
 - pose proof(more _ known)as op0;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in op0;exact op0.
 - pose proof(more _ space)as funding;cbn[rename_formula]in funding;rewrite ArithmeticTermTowerBounds.iterate_rename in funding;exact funding.
 - pose proof(more _ child)as req;rewrite ArithmeticDevelopedEndpointPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in req;exact req.
Qed.
Theorem at_registered G X Z K M Y p q old s d r F Copy label flag R P D U C z T yr script budget base
 B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist V bnd c0 cost P0 w Q U0 C0 oh th adr cut depth source uf mark
 (addr:=fun idx=>nth idx[Succ(s 1);E;adr;cut;depth;source]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P0 w Q U0 D U C0 oh th))(level:derives G(Eq(s 1)(w 3)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(size:derives G(fit K budget))(fund:derives G(cash budget M))
 (where0:site G(clocked R P)p q d(app old)s(r 9))(es:derives G(edges q old s r))(kids:derives G(call(clocked R P)p d old s r))
 (fr:frame G p old s d r F)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy label flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d label flag))
 (end0:derives G(Eq(r 9)(lam B u)))(registered:derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P0 w(Succ(s 1))E adr cut depth source fn(o 10)uf mark(pi(o 0)(o 1))(o 9)(o 11)))
 (start:ArithmeticDevelopedOffsetInduction.bounds G p depth uf mark)(stop:ArithmeticDevelopedOffsetInduction.bounds G p(s 1)(s 2)(s 4))
 (path:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key depth uf mark)(ArithmeticFusedOccurrenceCopyTree.key(s 1)(s 2)(s 4))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (vk:derives G(inc V K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (limit:derives G(Le(normal_bound V)bnd))(xk:derives G(inc(obs X)K))(basefit:derives G(fit(obs X)base))(basefund:derives G(cash base K))(product:derives G(Eq U(pi(r 2)C)))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K(s 1)D z(r 2)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K(s 1)D T c0 cost))
 (type_read:derives G(saved V(s 1)Zero z C yr script T))(last:derives G(Eq T(pi L H)))(after:derives G(grades Y(s 1)D L H ca0 i0 cb0 j0))(ih:sorts G M(s 6))
 (caller:derives G(orig X(Succ(s 1))E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(saved S(s 1)k arg(o 0)raw hist(r 2)))
 (child:derives G(price(obs X)S Y E D p(s 1)k arg(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(read p(s 1)(r 9)label i0 j0).
Proof.
 pose(op:=ArithmeticDevelopedRegisteredLeafCallee.at_firing G X Z P0 w Q U0 D U C0 oh th addr p q fn x W o uf mark R P d old s r
  auth level caller registered start stop path leaf where0 kids).
 pose(a:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 eapply(at_signed G X Z K M Y p q old s d r F Copy label flag R P D U C z T yr script budget base B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist V bnd c0 cost);
 first[assumption|field auth|exact(ArithmeticDevelopedRegisteredOperandCopy.price_model a)].
Qed.
End ArithmeticDevelopedFrameClassifierReturn.
Print Assumptions ArithmeticDevelopedFrameClassifierReturn.at_registered.
