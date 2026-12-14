(** Install a normal endpoint reached in the projected source window
    as a bounded read in the original typing induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder ArithmeticDomainSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticSourceLocations ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedJoinedSweepHistory
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicPlateauSweep ArithmeticConstructedStandardReadbackSyntax ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedReadFieldBounds ArithmeticDevelopedClockedReadFields ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeBudget.
Module ArithmeticDevelopedReadTreeTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rm:=rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation window:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation acted:=ArithmeticParallelPassBounds.acted.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation path p n t z r:=(ArithmeticLambdaWorkerProfile.prefix(p 0)(p 5)n t z r).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation offer:=ArithmeticDevelopedCompactPackage.offer. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma at_fields G K v n k u t raw d z (script:derives G(Le d(it 794 v)))(source:derives G(Le raw(it 48 v)))(value:derives G(Le z(it 48 v)))
 (row:derives G(ArithmeticCapturedBinderRows.row K n k u t raw d z)):derives G(ArithmeticDevelopedReadTreeWitness.result true K v n k u t).
Proof.
 eapply ArithmeticDevelopedReadTreeWitness.pack with(x:=raw)(d:=d)(y:=z).
 apply and_intro;[exact(and_left _ _ _ row)|apply and_intro;[exact(and_right _ _ _ row)|]].
 apply and_intro;[|apply and_intro];apply ArithmeticDevelopedReadTreeBudget.leaf.
 - eapply transitive;[exact source|apply ArithmeticTermTowerBounds.height_monotone;lia].
 - exact script.
 - eapply transitive;[exact value|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Theorem from_trace G e mid len v pass K N n k u t raw z used H
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K)):
 derives G(ArithmeticDevelopedReadTreeWitness.result true K v n k u t).
Proof.
 eapply(ArithmeticDevelopedClockedReadFields.from_trace G e mid len v pass K N n k u t raw z used H _ w tables nn val0 tr mn normal mk cash).
 intros J f d more script source value row;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 eapply at_fields;[exact script|exact source|exact value|exact row].
Qed.
End ArithmeticDevelopedReadTreeTrace.
Print Assumptions ArithmeticDevelopedReadTreeTrace.from_trace.
