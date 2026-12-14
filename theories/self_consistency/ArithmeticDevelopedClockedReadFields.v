(** Expose the actual script and both term bounds after checking a
    normal endpoint of a history in the supplied source window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder ArithmeticDomainSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticSourceLocations ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedJoinedSweepHistory
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicPlateauSweep ArithmeticConstructedStandardReadbackSyntax ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedReadFieldBounds.
Module ArithmeticDevelopedClockedReadFields.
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
Theorem from_trace G e mid len v pass K N n k u t raw z used H goal
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K))
 (go:forall J f d,mv G J f->derives J(Le d(it 794(rn f v)))->derives J(Le(rn f raw)(it 48(rn f v)))->
  derives J(Le(rn f z)(it 48(rn f v)))->derives J(ArithmeticCapturedBinderRows.row(rm f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)d(rn f z))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose(pack:=ArithmeticDevelopedJoinedWindowRead.package G e mid len v pass N n k u t raw z used H w tables nn val0 tr mn normal).
 pose(bill:=ArithmeticDevelopedProjectedPrice.bill_bound _ _ _ _ _ _ _ _ tr).
 pose(limit:=ArithmeticDevelopedReadFieldBounds.read_fields _ _ _ bill).
 pose(visible:=transitive _ _ _ _ (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ nn val0)(ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w)).
 pose(input:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n raw)visible).
 pose(output:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n z)(and_right _ _ _ tr)).
 eapply(ArithmeticDevelopedCompactPackage.from_source_bounded G e mid len v K n k u t raw z _ goal w val0 mk cash pack
  (ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ tr)).
 intros J f d more size obj;apply(go J f d more);[| | |exact obj].
 - eapply transitive;[exact size|]. pose proof(more _ limit)as cap;cbn[rename_formula]in cap.
   rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename,ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
 - pose proof(more _ input)as cap;cbn[rename_formula]in cap;unfold dst in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
 - pose proof(more _ output)as cap;cbn[rename_formula]in cap;unfold dst in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
Qed.
End ArithmeticDevelopedClockedReadFields.
Print Assumptions ArithmeticDevelopedClockedReadFields.from_trace.
