(** At the registered root return, the original caller product is the literal weakening of the physical callee classifier at the selected index. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticDevelopedHistoryDepth ArithmeticDevelopedDeclarationGate ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedCertifiedShift ArithmeticDevelopedRegisteredDomain ArithmeticDevelopedRootChecker ArithmeticDevelopedSourceChecks ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice.
Module ArithmeticDevelopedRootDomainReturn.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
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
Local Abbreviation full:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation pi:=(binary TPi).
Local Abbreviation law:=ArithmeticDevelopedDeclarationPolicy.law. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation stamp:=ArithmeticDevelopedCertifiedShift.witnessed.
Definition comparison G k V U H (tail:Type):=derives G(stamp k V(pi U H))->tail.
Local Abbreviation result_at:=(ArithmeticDevelopedRootReturn.exposure_at comparison full).
Local Abbreviation plain:=(ArithmeticDevelopedRootReturn.exposure_for full).
Lemma root_position G X Z P w p s n t l i j(hit:derives G(point X Z P w p(key n t l)i j s))(dst:bounds G p n t l)(root:derives G(Le n(w 3))):
 derives G(And(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5))(Eq(s 2)Zero)).
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 pose(limits:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(src:bounds G p(s 4)(s 8)(s 9))by(repeat split;field limits).
 pose(before:=ArithmeticDevelopedHistoryDepth.along G p(s 4)(s 8)(s 9)n t l src dst(and_right _ _ _ (and_right _ _ _ hit))).
 pose(dep:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc))).
 assert(order:derives G(Le(w 3)(s 4)))by(eapply right_equality;[apply symmetry;exact dep|apply ArithmeticAdditionCancellation.extend_right]).
 pose(eq0:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ (transitive _ _ _ _ before root)order).
 apply and_intro;[exact loc|eapply(ArithmeticAdditionCancellation.cancel_left G(s 2)Zero(w 3));eapply transitivity;[apply symmetry;exact dep|eapply transitivity;[exact eq0|apply symmetry,arithmetic,addition_zero]]].
Qed.
Lemma compare_using observe G X Z P w D V p s n t l u a M A
 (ck:derives G(conditions(obs X)))(machine:derives G(cm(box w)))(grant0:derives G(law X w V))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(z:derives G(Eq(s 2)Zero))
 (go:ArithmeticDevelopedRootReturn.exposure_using (fun G _ _=>comparison G) observe G X Z w D V p s n t l u a M A):ArithmeticDevelopedRootReturn.exposure_using (fun _ _ _ _ _ _ _ A=>A) observe G X Z w D V p s n t l u a M A.
Proof.
 intros J f N F L Y B more same history edge0 trail K g fn x C o uf ux bl br ext original selected.
 pose proof(more _ ck)as ck0;rewrite conditions_rename in ck0.
 pose proof(more _ machine)as mc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mc.
 pose proof(more _ grant0)as lg;rewrite ArithmeticDevelopedDeclarationPolicy.law_ren in lg.
 pose proof(more _ loc)as lc;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in lc.
 refine(go J f N F L Y B more same history edge0 trail K g fn x C o uf ux bl br ext original selected _).
 eapply(ArithmeticDevelopedRegisteredDomain.whole K(rx g(rx f X))(rp g(rp f P))(rr g(rr f w))(rn g(rn f(s 2)))(rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(s 3)))(rn g(rn f(s 4)))(rn g(rn f(s 5)))fn x C o(rn g(rn f V)));
 [lift ext ck0 conditions_rename|lift ext mc ArithmeticOccurrenceCopyDescent.models_ren|lift ext lg ArithmeticDevelopedDeclarationPolicy.law_ren|
 lift ext lc ArithmeticFusedSelectedIndexedPosition.anchor_ren|exact original|exact selected|exact(ext _ (more _ z))].
Qed.
Lemma compare G X P w D V p s n t l u a M A
 (ck:derives G(conditions(obs X)))(machine:derives G(cm(box w)))(grant0:derives G(law X w V))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(z:derives G(Eq(s 2)Zero))
 (go:result_at G X w D V p s n t l u a M A):plain G X w D V p s n t l u a M A.
Proof. exact(compare_using (fun J _ _ _ _=>ArithmeticDevelopedRootFiring.observed_for full J) G X Zero P w D V p s n t l u a M A ck machine grant0 loc z go). Qed.
Definition witnessed G X w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 result_at J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(paid:derives G(law X w V))(go:witnessed G X w D V p s n t l u a A):derives G A.
Proof.
 pose(pos0:=root_position G X Z P w p s n t l i j hit b root).
 assert(md:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 pose(mac:=and_right _ _ _ (and_right _ _ _ md)).
 eapply(ArithmeticDevelopedRootChecker.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam root).
 intros J f M more cfg inside.
 eapply(compare J(rx f X)(rp f P)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A));
 [lift more (and_left _ _ _ (and_right _ _ _ gr)) conditions_rename|lift more mac ArithmeticOccurrenceCopyDescent.models_ren|lift more paid ArithmeticDevelopedDeclarationPolicy.law_ren|
 lift more (and_left _ _ _ pos0) ArithmeticFusedSelectedIndexedPosition.anchor_ren|exact(more _ (and_right _ _ _ pos0))|exact(go J f M more cfg inside)].
Qed.
Definition observed G X Z P w D V p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 witnessed J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedDeclarationGate.permit X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))
 (go:observed G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof.
 pose(grant0:=ArithmeticDevelopedDeclarationGate.at_site G X Z P w base Q U D V T oh th p q allow).
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small(and_left _ _ _ grant0)S E call F cp N lambda ask).
 intros J f line more size gr hit mac ready0 fr step bd app0 non lam.
 eapply at_origin;[apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact ready0|exact step|exact bd|exact app0|exact non|exact lam|exact(more _ root)|lift more (and_right _ _ _ grant0) ArithmeticDevelopedDeclarationPolicy.law_ren|exact(go J f line more hit)].
Qed.
End ArithmeticDevelopedRootDomainReturn.
Print Assumptions ArithmeticDevelopedRootDomainReturn.at_site.
