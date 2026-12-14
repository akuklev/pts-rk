(** Use both original clocks at a selected firing. Source typing supplies
    both classifier requests at its strict predecessor. The independent
    remaining-sweep clock supplies the operand and parent subject reads. *)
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
 ArithmeticDevelopedSelectedClassifierPayment ArithmeticDevelopedTypingClockPayment ArithmeticDevelopedTypingReadClock ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticDevelopedDemandedSourceQuery ArithmeticDevelopedDestinationQueries ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedPhysicalTreeRows
 ArithmeticDevelopedRegisteredHistoryRead ArithmeticCapturedBinderRows ArithmeticFusedWindowTypeRead ArithmeticFusedPathDeclarationRecoveredProduct.
Module ArithmeticDevelopedSelectedTypingClock.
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
Local Abbreviation typeline:=ArithmeticDevelopedTypingReadClock.line.
Local Abbreviation typed_at:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation window:=ArithmeticDevelopedPhysicalSourceClock.budget.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_predecessor fn x W o l u m g h ux mx Y cap j
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (sweeps:window G(clocked R0 Pol)p d v Q)(previous:derives G(typeline Q K M F v ctrl cap j))
 (fit:derives G(Le(Succ j)(low Q)))(space:derives G(Le(w 5)cap))(parent:derives G(typed_at Q M(Succ j)(Succ n)(a 1)(app fn x)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(copy:=ev);destruct copy as [[auth ready root decl res paid place my0]level money ih site es kids fr align cp post lhs rhs].
 pose(origin:=data);destruct origin as [caller reg0 pref child side].
 eapply(ArithmeticDevelopedSelectedClassifierPayment.at_clock (F:=F)(T:=T)(R:=R)ev fn x W o l u m g h ux mx Y data sweeps);[|exact my|exact body|exact fired].
 eapply(ArithmeticDevelopedTypingClockPayment.at_application G Q K F T R b v ctrl cap j n(w 4)(a 1)D(w 5)fn x W(o 0)res previous fit space
 (ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place)parent).
 field(and_left _ _ _ caller).
Qed.
Theorem at_source fn x W o l u m g h ux mx Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (sweeps:window G(clocked R0 Pol)p d v Q)(previous:derives G(typeline Q K M F v ctrl(normal_bound Q)(normal_bound Q)))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(copy:=ev);destruct copy as [[auth ready root decl res paid place my0]level money ih site es kids fr align cp post lhs rhs].
 pose(origin:=data);destruct origin as [caller reg0 pref child side].
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 eapply(ArithmeticDevelopedSelectedClassifierPayment.at_clock (F:=F)(T:=T)(R:=R)ev fn x W o l u m g h ux mx Y data sweeps);[|exact my|exact body|exact fired].
 exact(ArithmeticDevelopedTypingClockPayment.from_original G X K F T R b v ctrl(normal_bound Q)n(w 4)(a 1)D(w 5)fn x W o res previous
 (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 rep)(ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place)caller).
Qed.
End Site.
End ArithmeticDevelopedSelectedTypingClock.
Print Assumptions ArithmeticDevelopedSelectedTypingClock.at_predecessor.
Print Assumptions ArithmeticDevelopedSelectedTypingClock.at_source.
