(** A selected variable may occur in either child of a nested call. The
    original variable declaration prices the replacing lambda, and the
    paid read of the variable's own classifier supplies its two observed
    component grades at the actual cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerProductClock ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticGreedyClassifierGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerComponentGrades ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticDevelopedClassifierNormal ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingNormality ArithmeticTypedSourceProductTyping ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedComponentApplicationClock.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedStampPrefix ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticDevelopedSelectedBody ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison
 ArithmeticUniformRankedNodes ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticDevelopedReturnedBinderGrades.
From PTSrk.SelfConsistency Require Import ArithmeticLambdaClassifierComponents ArithmeticFusedPathDeclarationNestedLambda
 ArithmeticDevelopedReturnedBinderOrigin ArithmeticFusedCompactVariableOrigin ArithmeticFusedOccurrenceCopyInterfaceUse.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredOperandClock ArithmeticFusedZeroHead.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedCopiedOperandPrices ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedPathDeclarationSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticTypedOffsetPrefix ArithmeticFusedOccurrenceCopySweepCode.
Module ArithmeticDevelopedSelectedLeafPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation law:=ArithmeticFusedPathDeclarationVariableLaw.law.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation machine:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma source G X P w N E b c level shifted t L H ca i cb j
 (ck:derives G(conditions(obs X)))(model0:derives G(machine(box w)))(funded:derives G(law X w))
 (loc:derives G(anchor X P w N E b c level shifted))(selected:derives G(pick(box w)c t))(typed:derives G(ty(obs X)N E t(pi L H)))
 (decl:derives G(grades(obs X)N E L H ca i cb j))(lambda:derives G(shape true(w 5))):derives G(rd(src X)(w 3)(w 5)(w 6)i j).
Proof.
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)N E c t(pi L H)_ ck model0 selected typed).
 intros J f name more eq seen;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 pose(Y:=rx f X);pose(v:=rr f w);pose(s:=fun z=>nth z[rn f N;rn f E;rn f b;name;rn f L;rn f H;rn f ca;rn f i;rn f cb;rn f j]Zero).
 pose(st:=and_right _ _ _ loc).
 assert(ty0:derives J(ty(obs Y)(rn f N)(rn f E)(var name)(pi(rn f L)(rn f H)))).
 { pose proof(more _ typed)as z;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in z;eapply ArithmeticFactTransport.transport;[|exact z];eqs. }
 assert(nn:derives J(num(obs Y)name(Add(v 4)(rn f b))))by(eapply ArithmeticFactTransport.transport;[|exact seen];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ (and_left _ _ _ loc))]).
 eapply(ArithmeticFusedPathDeclarationVariableLaw.apply_at J Y v s);[lift more funded ArithmeticFusedPathDeclarationVariableLaw.law_ren| |lift more lambda ArithmeticFusedOccurrenceCopyHead.shape_ren].
 apply and_intro;[exact(more _ (and_left _ _ _ st))|apply and_intro;[|apply and_intro;[exact ty0|apply and_intro;[exact nn|]]]].
 - pose(pre:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)));lift more pre ArithmeticTypedOffsetPrefix.state_rename.
 - lift more decl ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
Theorem at_read G X P w K F ST SR budget v r tick n k E D u t U cb A B raw0 script L H Y ca i db j
 b c level shifted (Q:=obs X)(M:=dst F ST SR)
 (res:sup G Q K M F ST SR budget v r)(paid:derives G(stamp Q K M F v r tick))(fit:derives G(Le tick(ord Q)))
 (place:derives G(scene Q F v r n k E D u))(original:derives G(occ Q tick(Succ n)E U(srt cb)))(normal:derives G(norm M(Succ n)U))
 (product:derives G(Eq U(pi A B)))(actual:derives G(row K n k u U raw0 script(pi L H)))
 (my:derives G(models Y))(prices:derives G(grades Y n D L H ca i db j))
 (mc:derives G(machine(box w)))(permitted:derives G(law X w))(loc:derives G(anchor X P w(Succ n)E b c level shifted))
 (picked:derives G(pick(box w)c t))(typed:derives G(ty Q(Succ n)E t U))(lambda:derives G(shape true(w 5))):
 derives G(rd(src X)(w 3)(w 5)(w 6)i j).
Proof.
 pose(ck:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 assert(ty0:derives G(ty Q(Succ n)E t(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 eapply(ArithmeticDevelopedCopiedOperandPrices.with_prices G X K F ST SR budget v r tick n k E D u U cb A B raw0 script L H Y ca i db j _
  res paid fit place original normal product actual my prices).
 intros J f ca0 cb0 more sorts;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 eapply(source J(rx f X)(rp f P)(rr f w)(Succ(rn f n))(rn f E)(rn f b)(rn f c)(rn f level)(rn f shifted)(rn f t)
   (rn f A)(rn f B)ca0(rn f i)cb0(rn f j)).
 - lift more ck conditions_rename.
 - lift more mc ArithmeticOccurrenceCopyDescent.models_ren.
 - lift more permitted ArithmeticFusedPathDeclarationVariableLaw.law_ren.
 - lift more loc ArithmeticFusedSelectedIndexedPosition.anchor_ren.
 - lift more picked ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - pose proof(more _ ty0)as z;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - exact sorts.
 - lift more lambda ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End ArithmeticDevelopedSelectedLeafPrices.
Print Assumptions ArithmeticDevelopedSelectedLeafPrices.at_read.
