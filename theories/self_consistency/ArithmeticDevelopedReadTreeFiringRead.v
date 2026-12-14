(** Obtain a bounded read for the raw input of an actual physical firing. Use the registered transition at the first step and the preceding clock on the remaining path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder ArithmeticDomainSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticSourceLocations ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedJoinedSweepHistory
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicPlateauSweep ArithmeticConstructedStandardReadbackSyntax ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedReadFieldBounds ArithmeticDevelopedClockedReadFields ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeTrace ArithmeticDevelopedHistoryClock ArithmeticDevelopedDeadline ArithmeticDevelopedReadTreePhysicalFirst ArithmeticUniformHistoryStamp ArithmeticUniformStampObservers.
Module ArithmeticDevelopedReadTreeFiringRead.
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
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Theorem at_history G A p machine e mid len v pass K n k u t raw first d g z H
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t raw)
 (mq:derives G(frame machine))(physical:derives G(edge machine n raw first))(observers:derives G(models p))
 (previous:derives G(line A p(ArithmeticParallelPassBounds.runs(dst v))(pass 4)d))(marked:derives G(live A p d n first g))
 (tr:derives G(trace(dst v)pass n raw(Succ d)z H))(mk:derives G(conditions K))(cash:derives G(funded v K)):
 derives G(result true K v n k u t).
Proof.
 pose(q:=sh(dst v)pass).
 pose(last:=ArithmeticDevelopedReadTreePhysicalFirst.after G A p q machine d n raw first z g H
  (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)mq physical marked previous(and_left _ _ _ tr)).
 eapply(ArithmeticDevelopedDeadline.zero_normal G A p n z g _ observers last).
 intros J f N more mn normal;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose(win1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value);rewrite ArithmeticProjectedNormalSweeps.source_ren in v1.
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(more _ tables)as tab;rewrite ArithmeticParallelPassBounds.ready_rename in tab;unfold dst in tab;rewrite ArithmeticTermTowerBounds.iterate_rename in tab.
 pose proof(more _ tr)as steps;rewrite ArithmeticProjectedSweepTerms.result_ren in steps;unfold dst in steps;rewrite ArithmeticTermTowerBounds.iterate_rename in steps.
 eapply(ArithmeticDevelopedReadTreeTrace.from_trace J _ _ _ _ _ (rm f K)N _ _ _ _ _ _ _ _ win1 tab n1 v1 steps mn normal).
 - lift more mk conditions_rename.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
Qed.
Theorem run G A p machine e mid len v pass K n k u t raw first d g
 (w:window G e mid len v)(time:derives G(Le(Succ d)len))(tables:derives G(ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t raw)
 (mq:derives G(frame machine))(physical:derives G(edge machine n raw first))(observers:derives G(models p))
 (previous:derives G(line A p(ArithmeticParallelPassBounds.runs(dst v))(pass 4)d))(marked:derives G(live A p d n first g))
 (mk:derives G(conditions K))(cash:derives G(funded v K)):derives G(result true K v n k u t).
Proof.
 eapply(ArithmeticDevelopedJoinedWindowRead.walk G e mid len v pass n k u t raw(Succ d)_ w time tables nn value).
 intros J f z H more tr;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value);rewrite ArithmeticProjectedNormalSweeps.source_ren in v1.
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(more _ tables)as tab;rewrite ArithmeticParallelPassBounds.ready_rename in tab;unfold dst in tab;rewrite ArithmeticTermTowerBounds.iterate_rename in tab.
 unfold dst in tr;rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 eapply(at_history J A(rr f p)(rr f machine)_ _ _ _ _ (rm f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)(rn f first)(rn f d)(rn f g)z H w1 tab n1 v1).
 - lift more mq ArithmeticParallelPassObservation.frame_rename.
 - lift more physical ArithmeticParallelPassObservation.obs_rename.
 - lift more observers ArithmeticUniformStampObservers.models_ren.
 - pose proof(more _ previous)as h;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in h;unfold dst in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - lift more marked ArithmeticUniformHistoryStamp.live_ren.
 - exact tr.
 - lift more mk conditions_rename.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
Qed.
End ArithmeticDevelopedReadTreeFiringRead.
Print Assumptions ArithmeticDevelopedReadTreeFiringRead.run.
