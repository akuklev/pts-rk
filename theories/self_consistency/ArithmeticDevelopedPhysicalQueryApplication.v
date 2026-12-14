(** Recover the two grade responses from the actual recursive children of a ranked variable firing. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedFrameBetaQueries ArithmeticDevelopedPrefixedSpineFrame ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticDevelopedFiringDecrease ArithmeticCallSyntax ArithmeticFusedSelectedQueryPolicy ArithmeticOffsetSubstitutionSetup.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTreeCodes ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticFusedOperandScene
 ArithmeticFusedOperandStamp ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandBranches ArithmeticTypingRowDescent ArithmeticRankedLookupInterfaces
 ArithmeticDevelopedRetainedQueryFiring ArithmeticDevelopedProductEndpointQuery ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedRetainedCallerProduct
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedCertifiedShift ArithmeticDevelopedCompactPackage ArithmeticDevelopedLowerSortReturn
 ArithmeticDevelopedFrameClassifierReturn ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticOriginalApplicationOccurrences
 ArithmeticUniformSweepSite ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticUniformSweepProvenance ArithmeticUniformRankedNodes
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticLiftedPassBeta ArithmeticLiftedPassProgram ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedSelectedCallerIdentity ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedDeclarationLink ArithmeticSelectedStampLeaves ArithmeticDevelopedSourcePolicy ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandDeclarationMaps ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformLambdaView ArithmeticUniformStampObservers.
Module ArithmeticDevelopedPhysicalQueryApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application. Local Abbreviation cc:=ArithmeticLiftedPassBeta.coordinates.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation label:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both.
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation address:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation entry:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Theorem from_responses G X Z P w K Y addr0 D I U V C oh th F T R budget clock ctrl fn x W
 p q d kind s r F0 Copy mark flag R0 Pol l init il ig ihf
 (n:=s 1)(arg:=w 5)(k:=w 4)(Q:=obs X)(M:=dst F T R)(addr:=address n addr0)(E:=addr 1)(base:=clocked R0 Pol)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (parent:derives G(entry X Z P w addr(binary TApp fn x)l init il W ig ihf))
 (first:bd G p(addr 4)init il)(last:bd G p n(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s))
 (trace:derives G(path p(key(addr 4)init il)(key n(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget clock ctrl)(paid:derives G(stamp Q K M F clock ctrl(ord Q)))
 (place:derives G(scene Q F clock ctrl n k E D arg))(cash:derives G(funded clock K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(w 7))
 (site0:site G base p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(rec:derives G(call base p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (leftq:derives G(ArithmeticDevelopedPhysicalSourceQueries.response X Z P w K Y addr D p n k arg(s 2)(s 4)(lam(r 2)(r 3))(r 4)))
 (rightq:derives G(ArithmeticDevelopedPhysicalSourceQueries.response X Z P w K Y addr D p n k arg(s 3)(s 5)(r 6)(r 7))):
 derives G(both Q K Y(Succ n)E D p n k arg W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof.
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered G X Z P w I U D V C oh th addr fn x W l init il ig ihf p n(s 2)(s 3)(s 10)(s 4)(s 5)_ auth parent bank first last trace).
 intros J f o uf ux mf mx move old lf rt ftrack xtrack;destruct ftrack as [[fs ft]fp],xtrack as [[xs xt]xp].
 unfold both;cbn[rename_formula];rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticDevelopedEndpointPriceQuery.query_ren,
 !ArithmeticCallSyntax.pair_rename,ArithmeticBinaryConstructors.binary_rename.
 unfold ArithmeticUniformSweepBetaSource.label;rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren.
 pose proof(move _ leftq)as left1;pose proof(move _ rightq)as right1.
 rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren,ArithmeticBinaryConstructors.binary_rename in left1.
 rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren in right1.
 pose(left:=ArithmeticDevelopedPhysicalSourceQueries.use J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f Y)(rr f addr)(rn f D)(rr f p)(rn f n)(rn f k)(rn f arg)
 (rn f(s 2))(rn f(s 4))(lam(rn f(r 2))(rn f(r 3)))(rn f(r 4))(rn f fn)(o 10)uf mf(pi(o 0)(o 1))(o 9)(o 11)left1 lf fs ft fp).
 pose(right:=ArithmeticDevelopedPhysicalSourceQueries.use J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f Y)(rr f addr)(rn f D)(rr f p)(rn f n)(rn f k)(rn f arg)
 (rn f(s 3))(rn f(s 5))(rn f(r 6))(rn f(r 7))(rn f x)(o 12)ux mx(o 0)(o 3)(o 13)right1 rt xs xt xp).
 eapply(ArithmeticDevelopedFrameBetaQueries.at_original_grade J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)(rm f K)(rf f F)
 (rn f T)(rn f R)(rn f budget)(rn f clock)(rr f ctrl)(rn f E)(rn f fn)(rn f x)(rn f W)o(rm f Y)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F0)
 (rn f Copy)(rn f mark)(rn f flag)R0 Pol(rn f(addr 2))(rn f(addr 3))(rn f(addr 4))(rn f(addr 5))uf mf).
 all:try solve[exact fs|exact ft|exact fp|exact old|exact lf|exact(and_left _ _ _ left)|exact right].
 - lift move auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(move _ level).
 - lift move ready ArithmeticSelectedStampLeaves.ready_ren.
 - exact(move _ root).
 - lift move decl ArithmeticDevelopedDeclarationLink.declared_ren.
 - pose proof(move _ leaf)as neg;unfold Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg;exact neg.
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res).
 - lift move paid ArithmeticFusedOperandStamp.row_ren.
 - lift move place ArithmeticFusedOperandScene.scene_ren.
 - lift move cash ArithmeticDevelopedCompactPackage.funded_ren.
 - lift move my ArithmeticTypedSourceTransfer.models_rename.
 - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ move ih).
 - exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ move site0).
 - lift move es ArithmeticLiftedPassEdges.call_edges_ren.
 - lift move rec ArithmeticLiftedPassEdges.call_ren.
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ move fr).
 - exact(move _ align).
 - pose proof(move _ cp)as c;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ _))in c;exact c.
 - lift move post ArithmeticUniformSweepBeta.post_ren.
Qed.
Theorem at_registered G X0 Z0 P0 w0 K0 Y0 addr0 D0 I U V C oh th F T R budget clock ctrl fn x W
 p q d kind s r F0 Copy mark flag R0 Pol l init il ig ihf
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)
 (D:=subst_term e D0)(n:=s 1)(arg:=w 5)(k:=w 4)(Q:=obs X)(M:=dst F T R)(addr:=address n(ss e addr0))(E:=addr 1)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (parent:derives G(entry X Z P w addr(binary TApp fn x)l init il W ig ihf))
 (first:bd G p(addr 4)init il)(last:bd G p n(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s))
 (trace:derives G(path p(key(addr 4)init il)(key n(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget clock ctrl)(paid:derives G(stamp Q K M F clock ctrl(ord Q)))
 (place:derives G(scene Q F clock ctrl n k E D arg))(cash:derives G(funded clock K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(w 7))
 (where0:site G A p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(kids:derives G(call A p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag)):
 derives G(both Q K Y(Succ n)E D p n k arg W(binary TApp(s 2)(s 3))(ArithmeticUniformSweepBetaSource.label s)(r 9)mark).
Proof.
 pose(site0:=ArithmeticDevelopedPhysicalQueryMotive.base_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ where0).
 pose(rec:=ArithmeticDevelopedPhysicalQueryMotive.base_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kids).
 pose(lhs:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ kids))).
 pose(rhs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ kids))).
 pose(ask:=ArithmeticDevelopedPhysicalQueryMotive.read_edge G base X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5)).
 pose(leftq:=imp_elim _ _ _ (ask p n(s 2)(s 4)(s 6)_ (lam(r 2)(r 3))(r 4)(r 5)lhs)level).
 pose(rightq:=imp_elim _ _ _ (ask p n(s 3)(s 5)(s 7)_ (r 6)(r 7)(r 8)rhs)level).
 exact(from_responses G X Z P w K Y(ss e addr0)D I U V C oh th F T R budget clock ctrl fn x W p q d kind s r F0 Copy mark flag R0 Pol l init il ig ihf
 auth level ready root decl parent first last trace leaf res paid place cash my ih site0 es rec fr align cp post leftq rightq).
Qed.
End ArithmeticDevelopedPhysicalQueryApplication.
Print Assumptions ArithmeticDevelopedPhysicalQueryApplication.at_registered.
