(** At the registered root-depth firing, construct the checker containing the
    original tables, the actual typed normal body and its two grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticMaximumFunctionality ArithmeticInductionSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedRootFiring
 ArithmeticDevelopedFirstSelectedBeta ArithmeticDevelopedFirstFiring ArithmeticDevelopedUnchangedDepth ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedPathInvariant ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringDecrease ArithmeticDevelopedSourcePolicy ArithmeticUniformStampObservers
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticRankedRedexProgram
 ArithmeticFusedSelectedOrigins ArithmeticDevelopedFilteredDeadline ArithmeticFusedOccurrenceCopyDeep
 ArithmeticTypedModelSyntax ArithmeticGreedyClassifierGrades ArithmeticDevelopedRootReturn ArithmeticTermTowerBounds ArithmeticDevelopedBodyBudget ArithmeticDevelopedComponentChecker ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRootCallee ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootChecker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation suffix:=ArithmeticDevelopedFirstFiring.suffix.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation prep:=ArithmeticDevelopedRegisteredBeta.prepared.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation room:=ArithmeticDevelopedComponentChecker.price. Local Abbreviation width:=ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation full:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation exposure:=(ArithmeticDevelopedRootReturn.exposure_for full).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition supply G P v A(check:derives G(conditions P))
 (go:forall J f M,mv G J f->derives J(conditions M)->derives J(inc(rename_parameters f P)M)->
 derives J(room M(rn f v))->derives J(rename_formula f A)):derives G A.
Proof.
 pose(w:=Add(width P)(it 552 v)).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f R N T H more _ _ _ _ cfg.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn f w)R N T H).
 pose proof(more _ check)as check0;rewrite conditions_rename in check0.
 assert(inside:derives J(inc(rename_parameters f P)M))by(eapply ArithmeticGreedyClassifierGrades.inclusion;[exact check0|exact cfg|exact(more _ (ArithmeticAdditionCancellation.extend_right G(width P)(it 552 v)))]).
 pose proof(more _ (ArithmeticDigitBounds.extend_left G(width P)(it 552 v)))as fit;cbn[rename_formula]in fit;rewrite ArithmeticTermTowerBounds.iterate_rename in fit.
 apply(go J f M more cfg inside);apply and_intro;eapply transitive;[exact fit|apply ArithmeticTypedModelSyntax.syntax_cover|exact fit|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
Definition witnessed G X w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 exposure J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(go:witnessed G X w D V p s n t l u a A):derives G A.
Proof.
 eapply(supply G(obs X)(rank p)A(and_left _ _ _ (and_right _ _ _ gr)));intros J f M more cfg inside funds.
 pose proof(more _ hit)as loc;rewrite ArithmeticDevelopedFiringOrigin.point_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in loc.
 pose proof(more _ non)as no;change(derives J(Not(rename_formula f(shape true t))))in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 eapply(ArithmeticDevelopedRootReturn.at_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)
 (rr f p)(rr f q)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)M(rename_formula f A)).
 - apply ArithmeticInductionSyntax.rename_bounded;exact small.
 - lift more gr ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact loc.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
 - lift more r ArithmeticLiftedPassStorage.ready_ren.
 - lift more last ArithmeticLiftedPassInvariant.graph_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more b).
 - lift more app0 ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - exact no.
 - lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - exact(more _ root).
 - exact inside.
 - apply ArithmeticDevelopedRootReturn.fund_exposure;[rewrite <-ArithmeticUniformStampObservers.rank_ren;exact funds|exact(go J f M more cfg inside)].
Qed.
Definition signed_witnessed G X Z w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 ArithmeticDevelopedRootReturn.full_signed J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Theorem at_signed_origin G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(go:signed_witnessed G X Z w D V p s n t l u a A):derives G A.
Proof.
 eapply(supply G(obs X)(rank p)A(and_left _ _ _ (and_right _ _ _ gr)));intros J f M more cfg inside funds.
 pose proof(more _ hit)as loc;rewrite ArithmeticDevelopedFiringOrigin.point_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in loc.
 pose proof(more _ non)as no;change(derives J(Not(rename_formula f(shape true t))))in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 eapply(ArithmeticDevelopedRootReturn.at_signed_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)
 (rr f p)(rr f q)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)M(rename_formula f A)).
 - apply ArithmeticInductionSyntax.rename_bounded;exact small.
 - lift more gr ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact loc.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
 - lift more r ArithmeticLiftedPassStorage.ready_ren.
 - lift more last ArithmeticLiftedPassInvariant.graph_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more b).
 - lift more app0 ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - exact no.
 - lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - exact(more _ root).
 - exact inside.
 - apply ArithmeticDevelopedRootReturn.fund_signed;[rewrite <-ArithmeticUniformStampObservers.rank_ren;exact funds|exact(go J f M more cfg inside)].
Qed.
Definition observed G X Z P w D V p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 witnessed J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))
 (go:observed G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof.
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small allow S E call F cp N lambda ask).
 intros J f line more size gr hit mac ready0 fr step bd app0 non lam.
 eapply at_origin;[apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact ready0|exact step|exact bd|exact app0|exact non|exact lam|exact(more _ root)|exact(go J f line more hit)].
Qed.
End ArithmeticDevelopedRootChecker.
Print Assumptions ArithmeticDevelopedRootChecker.at_site.
