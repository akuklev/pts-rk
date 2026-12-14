(** At a selected beta site with an application-free original domain,
    a result classifier requires a compact read only if its original
    syntax is a product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinderSkeletonCertified
 ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters
 ArithmeticDevelopedClockedWindow ArithmeticDevelopedHistoryClock ArithmeticDevelopedOperandDeadline ArithmeticDevelopedSelectedHistoryReturn
 ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredSweepRead
 ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping ArithmeticFusedPathDeclarationProductRanks ArithmeticRankStampNodes
 ArithmeticFactTransport ArithmeticDevelopedPhysicalStructuralRules ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSelectedQuerySource
 ArithmeticUniformSweepSite ArithmeticProjectedNormalSweeps ArithmeticTermTowerBounds ArithmeticUniformStampObservers ArithmeticParallelPassObservation
 ArithmeticUniformHistoryStamp ArithmeticSourceLocations ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedSelectedInputs ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedSelectedSubjectReads ArithmeticDevelopedSelectedClockReturn
 ArithmeticDevelopedDemandedSourceQuery ArithmeticDevelopedDestinationQueries ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedPhysicalTreeRows
 ArithmeticScopedRenaming ArithmeticDevelopedSelectedClassifierPayment ArithmeticDevelopedRegisteredHistoryRead ArithmeticCapturedBinderRows ArithmeticFusedWindowTypeRead ArithmeticFusedPathDeclarationRecoveredProduct.
Module ArithmeticDevelopedDemandedClassifierCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation end0:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.

Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation original:=ArithmeticDevelopedSelectedInputs.original.
Local Abbreviation bought:=ArithmeticFusedWindowTypeRead.result.
Local Abbreviation demand:=ArithmeticDevelopedDemandedSourceQuery.demand.
Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation prices:=ArithmeticDevelopedSelectedClassifierPayment.prices.
Local Abbreviation srt:=(unary TSort).
Definition when_product Q W:=Imp(product W)(pure(normal_bound Q)W).
Lemma when_product_ren Q W f:rename_formula f(when_product Q W)=when_product(rm f Q)(rn f W).
Proof. unfold when_product;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,ArithmeticBinderSkeletonCertified.pure_rename;reflexivity. Qed.
Lemma nonproduct G Q W (no:derives G(Not(product W))):derives G(when_product Q W).
Proof. apply imp_intro,false_elim;eapply imp_elim;[apply under;exact no|apply here]. Qed.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma classifier t W c (typed:derives G(ty Q(Succ n)(a 1)t W))(sorted:derives G(ty Q(Succ n)(a 1)W(srt c)))(tree:derives G(pure(normal_bound Q)W)):
 derives G(bought K n(w 4)(w 5)W).
Proof.
 eapply(ArithmeticDevelopedPhysicalTreeRows.at_classifier (F:=F)(T:=T)(R:=R)ev t W c _ typed sorted tree).
 intros J f value script more actual. rewrite ArithmeticFusedWindowTypeRead.result_ren.
 eapply ArithmeticFusedWindowTypeRead.pack;exact actual.
Qed.
End Site.
Section Selected.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_clock fn x W o l u m g h ux mx Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (bank:ArithmeticDevelopedPhysicalSourceClock.budget G(clocked R0 Pol)p d v Q)
 (domain:derives G(pure(normal_bound Q)(o 0)))(cod:derives G(when_product Q W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(copy:=data);destruct copy as [caller parent pref child side]. pose(parts:=and_left _ _ _ (and_right _ _ _ caller)).
 eapply(ArithmeticDevelopedSelectedClassifierPayment.at_clock (F:=F)(T:=T)(R:=R)ev fn x W o l u m g h ux mx Y data bank);[|exact my|exact body|exact fired].
 apply and_intro.
 - eapply(classifier (F:=F)(T:=T)(R:=R)ev x(o 0)(o 2));[field(and_left _ _ _ caller)|field parts|exact domain].
 - apply imp_intro.
   pose(move:=fun B(h0:derives G B)=>under G(product W)B h0).
   pose(tree:=imp_elim _ _ _ (move _ cod)(here G(product W))).
   pose(weaken:=fun B(h0:derives G B)=>eq_rect _ (derives (product W::G)) (move B h0) _ (eq_sym(ArithmeticScopedRenaming.identity B))).
   pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev weaken).
   assert(h0:derives (product W::G)(bought(rm (fun i=>i) K)(rn (fun i=>i) n)(rn (fun i=>i)(w 4))(rn (fun i=>i)(w 5))(rn (fun i=>i)W))).
   { eapply(classifier (F:=rf (fun i=>i) F)(T:=rn (fun i=>i) T)(R:=rn (fun i=>i) R)ev1 (rn (fun i=>i)(app fn x))(rn (fun i=>i)W)(rn (fun i=>i)(o 4))).
     - pose proof(weaken _ caller)as orig1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in orig1;rewrite ArithmeticBinaryConstructors.binary_rename;field(and_left _ _ _ orig1).
     - pose proof(weaken _ caller)as orig1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in orig1;field(and_left _ _ _ (and_right _ _ _ orig1)).
     - pose proof tree as tr;rewrite <-(ArithmeticScopedRenaming.identity (pure(normal_bound Q)W)),ArithmeticBinderSkeletonCertified.pure_rename in tr;exact tr. }
   rewrite <-ArithmeticFusedWindowTypeRead.result_ren,ArithmeticScopedRenaming.identity in h0;exact h0.
Qed.
End Selected.
End ArithmeticDevelopedDemandedClassifierCases.
Print Assumptions ArithmeticDevelopedDemandedClassifierCases.at_clock.
