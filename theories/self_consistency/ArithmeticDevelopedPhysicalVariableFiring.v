(** Recover the two grade responses from the actual recursive children of a ranked variable firing. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedFrameBetaQueries ArithmeticFusedSelectedQueryPolicy ArithmeticOffsetSubstitutionSetup.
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
Module ArithmeticDevelopedPhysicalVariableFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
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
Theorem at_children G X0 Z0 P0 w0 K0 Y0 addr0 D0 I U V C oh th F T R budget clock ctrl fn x W o
 p q d kind s r F0 Copy mark flag R0 Pol uf mf ux mx
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)
 (D:=subst_term e D0)(n:=s 1)(arg:=w 5)(k:=w 4)(Q:=obs X)(M:=dst F T R)(addr:=address n(ss e addr0))(E:=addr 1)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 addr0 D0(w0 3)(w0 4)(w0 5))
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))(level:derives G(Eq n(w 3)))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (decl:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)k(w 1)V))
 (old:derives G(orig X(Succ n)E fn x W o))
 (lf:derives G(entry X Z P w addr fn(o 10)uf mf(pi(o 0)(o 1))(o 9)(o 11)))
 (rt:derives G(entry X Z P w addr x(o 12)ux mx(o 0)(o 3)(o 13)))
 (fs:bd G p(addr 4)uf mf)(ft:bd G p n(s 2)(s 4))(fp:derives G(path p(key(addr 4)uf mf)(key n(s 2)(s 4))))
 (xs:bd G p(addr 4)ux mx)(xt:bd G p n(s 3)(s 5))(xp:derives G(path p(key(addr 4)ux mx)(key n(s 3)(s 5))))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false fn)))
 (res:sup G Q K M F T R budget clock ctrl)(paid:derives G(stamp Q K M F clock ctrl(ord Q)))
 (place:derives G(scene Q F clock ctrl n k E D arg))(cash:derives G(funded clock K))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M(s 6))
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
 pose(left:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ leftq lf fs ft fp).
 pose(right:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rightq rt xs xt xp).
 pose(canonical:=fun i=>nth i[Succ n;E;addr 2;addr 3;addr 4;addr 5]Zero).
 assert(reg:derives G(entry X Z P w canonical fn(o 10)uf mf(pi(o 0)(o 1))(o 9)(o 11)))by exact lf.
 eapply(ArithmeticDevelopedFrameBetaQueries.at_registered G X Z P w I U D V C oh th K F T R budget clock ctrl E fn x W o Y p q d kind s r F0 Copy mark flag R0 Pol
  (addr 2)(addr 3)(addr 4)(addr 5)uf mf auth level ready root decl old reg fs ft fp leaf res paid place cash my ih site0 es rec fr align cp post).
 - exact(and_left _ _ _ left).
 - exact right.
Qed.
End ArithmeticDevelopedPhysicalVariableFiring.
Print Assumptions ArithmeticDevelopedPhysicalVariableFiring.at_children.
