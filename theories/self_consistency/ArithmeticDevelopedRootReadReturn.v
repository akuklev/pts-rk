(** At the actual root-depth firing, read both components of the caller product after substituting at the registered cutoff. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedRestoredRead ArithmeticDevelopedRootDomainReturn ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax.
Module ArithmeticDevelopedRootReadReturn.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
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
Local Abbreviation full:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation pi:=(binary TPi).
Local Abbreviation law:=ArithmeticDevelopedDeclarationPolicy.law. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation recovery:=ArithmeticDevelopedRestoredRead.recovery.
Definition read_at G n x k V U H (tail:Type):=derives G(link k V(pi U H))->recovery G n x k V U H->tail.
Local Abbreviation result_at:=(ArithmeticDevelopedRootReturn.exposure_in read_at full).
Local Abbreviation prior:=(ArithmeticDevelopedRootReturn.exposure_at ArithmeticDevelopedRootDomainReturn.comparison full).
Lemma address G X P w s (anchor:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (zero:derives G(Eq(s 2)Zero))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w)):
 derives G(And(Eq(s 3)(w 4))(Eq(s 0)(Succ(w 3)))).
Proof.
 assert(drop:forall v,derives G(Eq(Add v(s 2))v))by(intro v;eapply transitivity;[apply addition;[apply eq_reflexivity|exact zero]|apply arithmetic,addition_zero]).
 apply and_intro;[eapply transitivity;[exact(and_left _ _ _ anchor)|apply drop]|].
 eapply transitivity;[exact(and_left _ _ _ (and_right _ _ _ anchor))|eapply transitivity;[apply drop|exact level]].
Qed.
Lemma attach_using observe G X Z w D V p s n t l u a M A(cfg:derives G(conditions(obs X)))(origin:derives G(ty(obs X)(w 3)D(w 5)V))
 (site:derives G(And(Eq(s 3)(w 4))(Eq(s 0)(Succ(w 3)))))(go:ArithmeticDevelopedRootReturn.exposure_using read_at observe G X Z w D V p s n t l u a M A):
 ArithmeticDevelopedRootReturn.exposure_using (fun G _ _=>ArithmeticDevelopedRootDomainReturn.comparison G) observe G X Z w D V p s n t l u a M A.
Proof.
 intros J f N F L Y B more same route firing trail K g fn x C o uf ux bl br ext original chosen shift et el grades form cut.
 refine(go J f N F L Y B more same route firing trail K g fn x C o uf ux bl br ext original chosen shift _ et el grades form cut).
 pose(idx:=ext _ (more _ (and_left _ _ _ site)));pose(dep:=ext _ (more _ (and_right _ _ _ site))).
 pose proof(more _ origin)as op0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in op0.
 pose proof(more _ cfg)as cf;rewrite conditions_rename in cf.
 eapply(ArithmeticDevelopedRestoredRead.available K(obs(rx g(rx f X)))(rn g(rn f(w 3)))(rn g(rn f(w 4)))(rn g(rn f D))(rn g(rn f(s 1)))(rn g(rn f(w 5)))fn(rn g(rn f V))(o 0)(o 1)).
 - lift ext cf conditions_rename.
 - lift ext op0 ArithmeticTypedEnvironmentSyntax.typing_rename.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ original))))];repeat first[split|exact tt|exact dep|apply eq_reflexivity].
 - apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact dep|eapply left_equality;[apply successor;exact idx|exact cut]].
 - exact shift.
Qed.
Lemma attach G X w D V p s n t l u a M A(cfg:derives G(conditions(obs X)))(origin:derives G(ty(obs X)(w 3)D(w 5)V))
 (site:derives G(And(Eq(s 3)(w 4))(Eq(s 0)(Succ(w 3)))))(go:result_at G X w D V p s n t l u a M A):
 prior G X w D V p s n t l u a M A.
Proof. exact(attach_using (fun J _ _ _ _=>ArithmeticDevelopedRootFiring.observed_for full J) G X Zero w D V p s n t l u a M A cfg origin site go). Qed.
Definition witnessed G X w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 result_at J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(paid:derives G(law X w V))(go:witnessed G X w D V p s n t l u a A):derives G A.
Proof.
 pose(pos0:=ArithmeticDevelopedRootDomainReturn.root_position G X Z P w p s n t l i j hit b root).
 pose(site:=address G X P w s(and_left _ _ _ pos0)(and_right _ _ _ pos0)level).
 pose(operand:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant G X Z P w Q U D V T oh th gr)).
 eapply(ArithmeticDevelopedRootDomainReturn.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam root paid).
 intros J f M more cfg inside.
 eapply(attach J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A));
 [lift more (and_left _ _ _ (and_right _ _ _ gr)) conditions_rename|lift more operand ArithmeticTypedEnvironmentSyntax.typing_rename|exact(more _ site)|exact(go J f M more cfg inside)].
Qed.
Definition observed G X Z P w D V p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 witnessed J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
Local Abbreviation stamp_observer:=(fun J Y Z n D=>ArithmeticDevelopedRootFiring.stamped Y Z n D full J).
Definition signed_witnessed G X Z w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 ArithmeticDevelopedRootReturn.exposure_using read_at stamp_observer J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Theorem signed_at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(paid:derives G(law X w V))(go:signed_witnessed G X Z w D V p s n t l u a A):derives G A.
Proof.
 pose(pos0:=ArithmeticDevelopedRootDomainReturn.root_position G X Z P w p s n t l i j hit b root).
 pose(site:=address G X P w s(and_left _ _ _ pos0)(and_right _ _ _ pos0)level).
 pose(operand:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant G X Z P w Q U D V T oh th gr)).
 pose(md:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ gr)))).
 pose(mac:=and_right _ _ _ (and_right _ _ _ md)).
 eapply(ArithmeticDevelopedRootChecker.at_signed_origin G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam root).
 intros J f M more cfg inside.
 eapply(ArithmeticDevelopedRootDomainReturn.compare_using stamp_observer J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A));
 [lift more (and_left _ _ _ (and_right _ _ _ gr)) conditions_rename|lift more mac ArithmeticOccurrenceCopyDescent.models_ren|lift more paid ArithmeticDevelopedDeclarationPolicy.law_ren|
 lift more (and_left _ _ _ pos0) ArithmeticFusedSelectedIndexedPosition.anchor_ren|exact(more _ (and_right _ _ _ pos0))|].
 eapply(attach_using stamp_observer J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A));
 [lift more (and_left _ _ _ (and_right _ _ _ gr)) conditions_rename|lift more operand ArithmeticTypedEnvironmentSyntax.typing_rename|exact(more _ site)|exact(go J f M more cfg inside)].
Qed.
Definition signed_observed G X Z P w D V p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 signed_witnessed J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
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
 eapply at_origin;[apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact ready0|exact step|exact bd|exact app0|exact non|exact lam|exact(more _ root)|exact size|lift more (and_right _ _ _ grant0) ArithmeticDevelopedDeclarationPolicy.law_ren|exact(go J f line more hit)].
Qed.
Theorem signed_at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedDeclarationGate.permit X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))
 (go:signed_observed G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof.
 pose(grant0:=ArithmeticDevelopedDeclarationGate.at_site G X Z P w base Q U D V T oh th p q allow).
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small(and_left _ _ _ grant0)S E call F cp N lambda ask).
 intros J f line more size gr hit mac ready0 fr step bd app0 non lam.
 eapply signed_at_origin;[apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact ready0|exact step|exact bd|exact app0|exact non|exact lam|exact(more _ root)|exact size|lift more (and_right _ _ _ grant0) ArithmeticDevelopedDeclarationPolicy.law_ren|exact(go J f line more hit)].
Qed.
End ArithmeticDevelopedRootReadReturn.
Print Assumptions ArithmeticDevelopedRootReadReturn.at_site.
Print Assumptions ArithmeticDevelopedRootReadReturn.signed_at_site.
