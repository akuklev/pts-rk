(** When a registered application returns a lambda at the captured
    depth, its first physical beta also occurred at that depth. Recover
    the callee typing there before following the remaining suffix. *)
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
 ArithmeticTermTowerBounds ArithmeticDevelopedBodyBudget ArithmeticDevelopedComponentChecker ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRootCallee ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootReturn.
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
Local Abbreviation conditional:=ArithmeticDevelopedRootCallee.declaration.
Local Abbreviation complete:=ArithmeticFusedRetainedCalleeFormation.body_fields.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation room:=ArithmeticDevelopedComponentChecker.price.
Definition exposure_using extra observe G X Z w D V p (s:nat->term)n t l u a M A:=forall J f N F L Y B,mv G J f->derives J(Eq N(rn f(w 3)))->
 derives J(hist(rr f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(rr f p)N F L Y B)->
 suffix J(rr f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedRootFiring.selected_using extra observe J(rx f X)(rn f Z)(rr f w)(rr f p)(rr f s)(fields(rr f p))N(rn f D)(rn f V)(rename_parameters f M)(rename_formula f A).
Definition exposure_in extra body G X:=exposure_using extra(fun J _ _ _ _=>ArithmeticDevelopedRootFiring.observed_for body J)G X Zero.
Definition signed_exposure:=exposure_using (fun _ _ _ _ _ _ _ A=>A)(fun J Y Z n D=>ArithmeticDevelopedRootFiring.stamped Y Z n D conditional J).
Definition exposure_at (extra:list formula->term->term->term->term->Type->Type):=exposure_in(fun G _ _=>extra G).
Definition exposure_for:=exposure_at ArithmeticDevelopedRootFiring.plain.
Definition exposure:=exposure_for conditional.
Theorem at_signed_origin G X Z P w Q U D V T oh th p q s n t l u a i j M A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:signed_exposure G X Z w D V p s n t l u a M A):derives G A.
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 pose(limits:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(src:bounds G p(s 4)(s 8)(s 9))by(repeat split;first[exact(and_left _ _ _ limits)|exact(and_left _ _ _ (and_right _ _ _ limits))|exact(and_right _ _ _ (and_right _ _ _ limits))]).
 eapply(ArithmeticDevelopedFirstSelectedBeta.ordered_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam).
 intros J f N F L Y B more dst route firing age trail.
 pose proof(more _ loc)as loc1;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc1.
 pose(dep:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc1))).
 pose(order:=and_left _ _ _ (ArithmeticDevelopedUnchangedDepth.along J(rr f p)(rn f(s 4))(rn f(s 8))(rn f(s 9))N F L
 (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src)dst route)).
 assert(bottom:derives J(Le(rn f(w 3))(rn f(s 4))))by(eapply right_equality;[exact(symmetry _ _ _ dep)|apply ArithmeticAdditionCancellation.extend_right]).
 pose(same:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ (transitive _ _ _ _ age(more _ root))(transitive _ _ _ _ bottom order)).
 eapply(ArithmeticDevelopedRootFiring.at_signed_prefix J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f s)(fields(rr f p))N(rename_parameters f M)_);
 [lift more gr ArithmeticDevelopedFiringDecrease.facts_ren|exact loc1|exact same|lift more inside ArithmeticTypedSourceTransfer.includes_rename|
 exact(go J f N F L Y B more same route firing trail)].
Qed.
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j M A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:exposure G X w D V p s n t l u a M A):derives G A.
Proof.
 eapply(at_signed_origin G X Z P w Q U D V T oh th p q s n t l u a i j M A small gr hit machine r last b app0 non lam root inside).
 intros J f N F L Y B more place history step trail K g fn x C o uf ux bl br ext original selected et el price form cut
   H h head arg mark tag y stamp under0 left right dst input W z fields0 next fit fired L1 g1 B0 ca cb end0 prod body child.
 exact(go J f N F L Y B more place history step trail K g fn x C o uf ux bl br ext original selected et el price form cut
   H h head arg mark tag y stamp under0 left right dst input W z fields0 next fit fired L1 g1 B0 ca cb end0 prod body).
Qed.
Definition signed_observed G X Z P w D V p n t l u a i j M A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 signed_exposure J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_parameters f M)(rename_formula f A).
Definition observed_for body G X Z P w D V p n t l u a i j M A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 exposure_for body J(rx f X)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_parameters f M)(rename_formula f A).
Definition observed:=observed_for conditional.
Definition prepared G X Z P w Q U D V T oh th p q n t l u a i j M A(small:bounded A)
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:observed G X Z P w D V p n t l u a i j M A):
 prep G X Z P w Q U D V T oh th p q n t l u a i j A.
Proof.
 intros J f s more _ gr hit mac r _ edge0 b app0 non lam.
 eapply(at_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f q)s
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)(rename_parameters f M)(rename_formula f A));
 [apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact r|exact edge0|exact b|exact app0|exact non|exact lam|
 exact(more _ root)|lift more inside ArithmeticTypedSourceTransfer.includes_rename|exact(go J f s more hit)].
Qed.
Definition prepared_signed G X Z P w Q U D V T oh th p q n t l u a i j M A(small:bounded A)
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:signed_observed G X Z P w D V p n t l u a i j M A):
 prep G X Z P w Q U D V T oh th p q n t l u a i j A.
Proof.
 intros J f s more _ gr hit mac r _ edge0 b app0 non lam.
 eapply(at_signed_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f q)s
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)(rename_parameters f M)(rename_formula f A));
 [apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact r|exact edge0|exact b|exact app0|exact non|exact lam|
 exact(more _ root)|lift more inside ArithmeticTypedSourceTransfer.includes_rename|exact(go J f s more hit)].
Qed.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j M A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))(inside:derives G(inc(obs(sx z X))M))
 (go:observed G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j M A):derives G A.
Proof.
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small allow S E call F cp N lambda ask).
 eapply prepared;[exact small|exact root|exact inside|exact go].
Qed.
Theorem at_signed_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j M A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))(inside:derives G(inc(obs(sx z X))M))
 (go:signed_observed G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j M A):derives G A.
Proof.
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small allow S E call F cp N lambda ask).
 eapply prepared_signed;[exact small|exact root|exact inside|exact go].
Qed.
Definition fund_observed extra G M q n D V F L arg b y a i j w A
 (nw:derives G(Le n w))(fw:derives G(Le F w))(paid:derives G(room M w))
 (go:ArithmeticDevelopedRootFiring.observed_with extra complete G M q n D V F L arg b y a i j A):
 ArithmeticDevelopedRootFiring.observed_with extra conditional G M q n D V F L arg b y a i j A.
Proof.
 intros J f s more fit row K g B ca cb ext et signed.
 pose proof(more _ paid)as p0;rewrite ArithmeticDevelopedComponentChecker.price_ren in p0.
 pose proof(ext _ p0)as p1;rewrite ArithmeticDevelopedComponentChecker.price_ren in p1.
 pose(depth:=ext _ (more _ nw)).
 pose proof(ext _ (and_left _ _ _ row))as actual;cbn[rename_formula]in actual;rewrite ArithmeticBinaryConstructors.binary_rename in actual.
 exact(go J f s more fit row K g B ca cb ext et(imp_elim _ _ _ (and_right _ _ _ signed)
 (ArithmeticDevelopedBodyBudget.at_lambda K(rename_parameters g(rename_parameters f M))(rn g(rn f w))(rn g(rn f n))(rn g(rn f F))(rn g(s 2))(rn g(s 3))depth(ext _ (more _ fw))actual p1))).
Qed.
Definition fund_firing G M q n D V F L arg b y a i j w A
 (nw:derives G(Le n w))(fw:derives G(Le F w))(paid:derives G(room M w))
 (go:ArithmeticDevelopedRootFiring.observed_for complete G M q n D V F L arg b y a i j A):
 ArithmeticDevelopedRootFiring.observed G M q n D V F L arg b y a i j A.
Proof. exact(fund_observed (fun _ _ _ _ _ B=>B) G M q n D V F L arg b y a i j w A nw fw paid go). Qed.
Lemma fund_exposure G X w D V p s n t l u a M A(paid:derives G(room M(rank p)))
 (go:exposure_for complete G X w D V p s n t l u a M A):exposure G X w D V p s n t l u a M A.
Proof.
 intros J f N F L Y B more same path step trail K g fn x C o uf ux bl br ext original selected et el grades form cut H h head arg label0 tag y b mv1 left right dst input.
 pose proof(more _ paid)as p0;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p0.
 pose proof(ext _ p0)as p1;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p1.
 pose proof(mv1 _ p1)as p2;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p2.
 eapply(fund_firing _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rank(rr h(rr g(rr f p))))).
 - exact(fst(fst dst)).
 - exact(snd(fst dst)).
 - exact p2.
 - exact(go J f N F L Y B more same path step trail K g fn x C o uf ux bl br ext original selected et el grades form cut H h head arg label0 tag y b mv1 left right dst input).
Qed.
Definition full_signed:=exposure_using (fun _ _ _ _ _ _ _ A=>A)(fun J Y Z n D=>ArithmeticDevelopedRootFiring.stamped Y Z n D complete J).
Lemma fund_signed G X Z w D V p s n t l u a M A(paid:derives G(room M(rank p)))
 (go:full_signed G X Z w D V p s n t l u a M A):signed_exposure G X Z w D V p s n t l u a M A.
Proof.
 intros J f N F L Y B more same path step trail K g fn x C o uf ux bl br ext original selected et el grades form cut H h head arg label0 tag y b mv1 left right dst input.
 pose proof(more _ paid)as p0;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p0.
 pose proof(ext _ p0)as p1;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p1.
 pose proof(mv1 _ p1)as p2;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in p2.
 eapply(fund_observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rank(rr h(rr g(rr f p))))).
 - exact(fst(fst dst)).
 - exact(snd(fst dst)).
 - exact p2.
 - exact(go J f N F L Y B more same path step trail K g fn x C o uf ux bl br ext original selected et el grades form cut H h head arg label0 tag y b mv1 left right dst input).
Qed.
Theorem funded_at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j M A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))(inside:derives G(inc(obs(sx z X))M))
 (paid:derives G(room M(rank p)))
 (go:observed_for complete G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j M A):derives G A.
Proof.
 eapply(at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j M A small allow S E call F cp N lambda ask root inside).
 intros J f line more hit;pose proof(more _ paid)as funded;rewrite ArithmeticDevelopedComponentChecker.price_ren,ArithmeticUniformStampObservers.rank_ren in funded.
 eapply fund_exposure;[exact funded|exact(go J f line more hit)].
Qed.
End ArithmeticDevelopedRootReturn.
Print Assumptions ArithmeticDevelopedRootReturn.at_site.
Print Assumptions ArithmeticDevelopedRootReturn.funded_at_site.
Print Assumptions ArithmeticDevelopedRootReturn.at_signed_site.
