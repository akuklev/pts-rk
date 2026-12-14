(** Fund the history of a term below any number of binders. The original
    row 432 pays for the replacement after the uniform 21-row shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder ArithmeticDomainSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticSourceLocations ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedJoinedSweepHistory
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicPlateauSweep ArithmeticConstructedStandardReadbackSyntax ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedReadFieldBounds ArithmeticDevelopedClockedReadFields ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeTrace ArithmeticDevelopedHistoryClock ArithmeticDevelopedDeadline ArithmeticUniformHistoryStamp ArithmeticUniformStampObservers.
Module ArithmeticDevelopedReadTreeOffsetHistory.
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
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation shifted mid:=(it 21(src mid)).
Definition initial G mid n k u t raw (nn:derives G(Le n(src mid)))(val0:val G(shifted mid)n k u t raw):
 derives G(Le(Add n raw)(start mid)).
Proof. apply ArithmeticProjectedSweepWindow.raw_size;[exact nn|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ val0)]. Qed.
Theorem walk G e mid len v p n k u t raw used goal (w:window G e mid len v)(time:derives G(Le used len))
 (tables:derives G(ready(dst v)p))(nn:derives G(Le n(src mid)))(val0:val G(shifted mid)n k u t raw)
 (go:forall J f z H,mv G J f->derives J(trace(rn f(dst v))(acted f p)(rn f n)(rn f raw)(rn f used)z H)->derives J(rename_formula f goal)):derives G goal.
Proof. exact(ArithmeticDevelopedJoinedWindowRead.walk_scoped G e mid len v p n raw used goal w time tables
 (initial _ _ _ _ _ _ _ nn val0)(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ val0)go). Qed.
Theorem fields G e mid len v pass K N B n k u t raw z used H goal
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(begin0:derives G(Le(Add n raw)(start mid)))(val0:val G B n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K))(room:derives G(Le(it 153 B)(syntax_bound K)))
 (go:forall J f d,mv G J f->derives J(Le d(it 794(rn f v)))->derives J(Le(rn f raw)(it 48(rn f v)))->
  derives J(Le(rn f z)(it 48(rn f v)))->derives J(ArithmeticCapturedBinderRows.row(rm f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)d(rn f z))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(over:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w).
 pose(visible:=transitive _ _ _ _ begin0 over).
 pose(input:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n raw)visible).
 pose(output:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n z)(and_right _ _ _ tr)).
 pose(pack:=ArithmeticDevelopedJoinedWindowRead.package_scoped G e mid len v pass N n raw z used H w tables begin0
 (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ val0)tr mn normal).
 pose(limit:=ArithmeticDevelopedReadFieldBounds.read_fields _ _ _ (ArithmeticDevelopedProjectedPrice.bill_bound _ _ _ _ _ _ _ _ tr)).
 eapply(ArithmeticDevelopedCompactPackage.install_bounded G K _ _ (it 850 v)_ n k u t raw z _ mk
 (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ val0)room(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ val0)pack
 (ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ tr)(and_left _ _ _ cash)(and_right _ _ _ cash)).
 intros J f d more size row;apply(go J f d more);[| | |exact row].
 - eapply transitive;[exact size|]. pose proof(more _ limit)as cap;cbn[rename_formula]in cap.
   rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename,ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
 - pose proof(more _ input)as cap;cbn[rename_formula]in cap;unfold dst in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
 - pose proof(more _ output)as cap;cbn[rename_formula]in cap;unfold dst in cap;rewrite ArithmeticTermTowerBounds.iterate_rename in cap;exact cap.
Qed.
Theorem terminal G e mid len v pass K N n k u t raw z used H
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(shifted mid)n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K)):
 derives G(ArithmeticDevelopedReadTreeWitness.result true K v n k u t).
Proof.
 pose(room:=ArithmeticDevelopedCompactPackage.syntax_capacity 430 ltac:(lia) w cash).
 eapply(fields G e mid len v pass K N _ n k u t raw z used H _ w tables(initial _ _ _ _ _ _ _ nn val0)val0 tr mn normal mk cash room).
 intros J f d more cert input out obj;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 exact(ArithmeticDevelopedReadTreeTrace.at_fields _ _ _ _ _ _ _ _ _ _ cert input out obj).
Qed.
Theorem from_stamp G A p e mid len v pass K n k u t raw d g
 (w:window G e mid len v)(time:derives G(Le d len))(tables:derives G(ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(val0:val G(shifted mid)n k u t raw)
 (observers:derives G(ArithmeticUniformStampObservers.models p))
 (previous:derives G(ArithmeticDevelopedHistoryClock.line A p(ArithmeticParallelPassBounds.runs(dst v))(pass 4)d))
 (mark:derives G(ArithmeticUniformHistoryStamp.live A p d n raw g))(mk:derives G(conditions K))(cash:derives G(funded v K)):
 derives G(ArithmeticDevelopedReadTreeWitness.result true K v n k u t).
Proof.
 eapply(walk G e mid len v pass n k u t raw d _ w time tables nn val0).
 intros J f z H more tr;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose proof(more _ previous)as prev;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in prev.
 pose proof(more _ mark)as m;rewrite ArithmeticUniformHistoryStamp.live_ren in m.
 pose(last:=ArithmeticDevelopedHistoryClock.use _ A _ _ _ _ _ _ _ _ _ prev(and_left _ _ _ tr)m).
 eapply(ArithmeticDevelopedDeadline.zero_normal J A(rr f p)(rn f n)z(rn f g)_ ltac:(lift more observers ArithmeticUniformStampObservers.models_ren)last).
 intros L h N later mn normal;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose(win1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(win2:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ later win1).
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more val0).
 rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in v1.
 pose(v2:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ L h later v1).
 rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in v2.
 pose proof(later _ tr)as steps;rewrite ArithmeticProjectedSweepTerms.result_ren in steps.
 unfold dst in steps;rewrite !ArithmeticTermTowerBounds.iterate_rename in steps.
 pose proof(more _ tables)as tab1;rewrite ArithmeticParallelPassBounds.ready_rename in tab1;unfold dst in tab1;rewrite ArithmeticTermTowerBounds.iterate_rename in tab1.
 pose proof(later _ tab1)as tab2;rewrite ArithmeticParallelPassBounds.ready_rename in tab2;rewrite ArithmeticTermTowerBounds.iterate_rename in tab2.
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(later _ n1)as n2;cbn[rename_formula]in n2;rewrite ArithmeticProjectedNormalSweeps.source_ren in n2.
 pose proof(more _ mk)as mk1;rewrite conditions_rename in mk1.
 pose proof(more _ cash)as money;rewrite ArithmeticDevelopedCompactPackage.funded_ren in money.
 eapply terminal;[exact win2|exact tab2|exact n2|exact v2|exact steps|exact mn|exact normal|lift later mk1 conditions_rename|lift later money ArithmeticDevelopedCompactPackage.funded_ren].
Qed.
End ArithmeticDevelopedReadTreeOffsetHistory.
Print Assumptions ArithmeticDevelopedReadTreeOffsetHistory.terminal.
Print Assumptions ArithmeticDevelopedReadTreeOffsetHistory.from_stamp.
