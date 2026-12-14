(** A registered leaf answers the endpoint query at its actual classifier read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedLambdaComparison
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticLiftedPassConstructors ArithmeticOccurrenceCopyDescent ArithmeticDevelopedSourcePolicy
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticLiftedPassFunctionality ArithmeticDevelopedNormalArgument ArithmeticProjectedRawInput ArithmeticHereditaryNormalSyntax ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedStampLeaves ArithmeticDevelopedDeclarationLink ArithmeticDevelopedSelectedLeafClassifier ArithmeticTreeDeductions
 ArithmeticDevelopedRootOperand ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSelectedLeafPrices
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedPathStart.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedCopiedOperandPrices ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot
 ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticDevelopedFiringDecrease ArithmeticDevelopedOffsetContractum
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeafClock ArithmeticDevelopedRegisteredCallerGrades ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticOriginalApplicationOccurrences ArithmeticOrderDeductions ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticRankedRedexProgram ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredBeta ArithmeticUniformContractumSupply
 ArithmeticDevelopedSelectedOperandIdentity ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticLiftedPassStorage ArithmeticFusedSymbolicRecursiveTyping.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredCallerLeaf ArithmeticDevelopedEndpointPriceQuery ArithmeticTreeCodes.
Module ArithmeticDevelopedEndpointLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. 
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. 

Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. 

Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation register:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.

Local Ltac part H := ea_project H.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. 
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort). 
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rm:=ArithmeticHereditaryNormalSetup.rename_parameters.

Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. 
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. 
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Abbreviation endpoint:=ArithmeticDevelopedEndpointPriceQuery.query.
Theorem at_sweep G X Z P w Q U0 D V C oh th (s:fs) p n t U l u m g h raw label q y c
 K F ST SR budget v r k D0 u0 Y (N:=obs X)(M:=dst F ST SR)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(register X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t l u m U g h))
 (first:bd G p(s 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(s 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false t)))(tables:derives G(grid q))(step:derives G(edge q n raw label y c))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))(machine:derives G(ArithmeticUniformStampObservers.models p))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(ArithmeticDevelopedDeclarationLink.declared N(w 3)(w 4)(w 1)V))
 (res:sup G N K M F ST SR budget v r)(paid:derives G(stamp N K M F v r(ord N)))
 (place:derives G(scene N F v r n k(s 1)D0 u0))(my:derives G(ArithmeticTypedSourceTransfer.models Y)):
 derives G(endpoint N K Y(s 1)D0 p n k u0 U raw label(ArithmeticTreeCodes.pair_term y c)).
Proof.
 pose(depth:=ArithmeticDevelopedRegisteredCallerLeaf.source_depth G X Z P w Q U0 D V C oh th s p n t U l u m g h raw label auth level root reg first last past).
 pose(assigned:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ reg))).
 assert(typed:derives G(ty N(Succ n)(s 1)t U))by(eapply ArithmeticFactTransport.transport;[|exact assigned];eqs).
 pose(nf:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 eapply ArithmeticDevelopedEndpointPriceQuery.introduce_at_output.
 intros J f cb z script A B a i b j y0 b0 ann body more src0 actual prices0 ey eb fired keep.
 pose(X1:=rx f X);pose(N1:=obs X1);pose(r1:=rr f r).
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose(ck:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res1)).
 pose(original:=and_intro _ _ _ src0(ArithmeticTypingRowDescent.from_typing J N1(Succ(rn f n))(rn f(s 1))(rn f U)(srt cb)ck src0)).
 eapply(ArithmeticDevelopedRegisteredLeafClock.at_clock J X1(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U0)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
  (rr f s)(rr f p)(rn f n)(rn f t)(rn f U)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f raw)(rn f label)(rr f q)y0 b0 ann body
  (rm f K)(rf f F)(rn f ST)(rn f SR)(rn f budget)(rn f v)r1(rn f(ord N))(rn f k)(rn f D0)(rn f u0)cb z script A B(rm f Y)a i b j).
 - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(more _ level).
 - lift more reg ArithmeticFusedSelectedIndexedQuery.contents_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more first).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more last).
 - pose proof(more _ past)as a0;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in a0;exact a0.
 - pose proof(more _ nonapp)as a0;unfold Not in a0;cbn[rename_formula]in a0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in a0;exact a0.
 - unfold grid in tables;lift more tables ArithmeticLiftedPassProgram.model_ren.
 - pose proof(more _ step)as a0;unfold edge in a0;rewrite ArithmeticLiftedPassProgram.fact_ren in a0.
   eapply ArithmeticFactTransport.transport;[|exact a0];eqs.
 - exact fired.
 - lift more syntax ArithmeticCheckerFacts.model_rename.
 - lift more ready ArithmeticSelectedStampLeaves.ready_ren.
 - exact(more _ root).
 - lift more link ArithmeticDevelopedDeclarationLink.declared_ren.
 - exact res1.
 - lift more paid ArithmeticFusedOperandStamp.row_ren.
 - exact(ArithmeticOrderDeductions.reflexive J _).
 - lift more place ArithmeticFusedOperandScene.scene_ren.
 - exact original.
 - lift more nf ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact actual.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - exact prices0.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
 - exact keep.
Qed.
End ArithmeticDevelopedEndpointLeaf.
Print Assumptions ArithmeticDevelopedEndpointLeaf.at_sweep.
