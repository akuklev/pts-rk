(** Pay for a registered application from the selected argument's own
    positive history. Run the original parent for as many rounds as that
    history needs inside the original tower window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder ArithmeticDomainSyntax
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticProjectedNormalSweeps
 ArithmeticSourceLocations ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedJoinedSweepHistory
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds
 ArithmeticFusedSymbolicPlateauSweep ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticDevelopedJoinedWindowRead.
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
Lemma walk_scoped G e mid len v p n raw used goal (w:window G e mid len v)(time:derives G(Le used len))
 (tables:derives G(ready(dst v)p))(initial:derives G(Le(Add n raw)(ArithmeticProjectedSweepWindow.start_value mid)))(scoped:ArithmeticProjectedRawInput.scoped G n raw)
 (go:forall J f z H,mv G J f->derives J(trace(rn f(dst v))(acted f p)(rn f n)(rn f raw)(rn f used)z H)->derives J(rename_formula f goal)):derives G goal.
Proof.
 destruct w as [tower upper first final rounds small].
 eapply(ArithmeticProjectedSweepTerms.within G(e 4)(e 3)(e 5)(e 6)p(ArithmeticProjectedSweepWindow.start_at mid)(ArithmeticProjectedSweepWindow.start_value mid)
  n raw used(ArithmeticProjectedSweepWindow.end_at mid len)(dst v)goal tables tower first final _ upper
  initial scoped go).
 Unshelve. eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact time|exact rounds].
Qed.
Lemma walk G e mid len v p n k u t raw used goal (w:window G e mid len v)(time:derives G(Le used len))
 (tables:derives G(ready(dst v)p))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (go:forall J f z H,mv G J f->derives J(trace(rn f(dst v))(acted f p)(rn f n)(rn f raw)(rn f used)z H)->derives J(rename_formula f goal)):derives G goal.
Proof. exact(walk_scoped G e mid len v p n raw used goal w time tables
 (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ nn val0)(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ val0)go). Qed.
Lemma package_scoped G e mid len v pass N n raw z used H
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(initial:derives G(Le(Add n raw)(ArithmeticProjectedSweepWindow.start_value mid)))(scoped:ArithmeticProjectedRawInput.scoped G n raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z)):
 derives G(ArithmeticConstructedStandardReadbackSyntax.package(ArithmeticNeutralTraceReadback.budget(sh(dst v)pass)n z used v)n raw z).
Proof.
 pose(q:=sh(dst v)pass).
 pose(visible:=transitive _ _ _ _ initial(ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w)).
 pose(nt:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n raw)visible).
 pose(yt:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n raw)visible).
 pose(pack:=ArithmeticNeutralTraceReadback.read G q v n raw z used N
  (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tables)mn normal scoped
  ltac:(eapply transitive;[exact nt|apply(ArithmeticTermTowerBounds.height_monotone 48 256);lia])
  ltac:(eapply transitive;[exact yt|apply(ArithmeticTermTowerBounds.height_monotone 48 256);lia])
  (transitive _ _ _ _ yt(ArithmeticParallelRoundResources.global_bound _ _))
  (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _(and_left _ _ _ tr))).
 exact pack.
Qed.
Lemma package G e mid len v pass N n k u t raw z used H
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z)):
 derives G(ArithmeticConstructedStandardReadbackSyntax.package(ArithmeticNeutralTraceReadback.budget(sh(dst v)pass)n z used v)n raw z).
Proof. exact(package_scoped G e mid len v pass N n raw z used H w tables
 (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ nn val0)(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ val0)tr mn normal). Qed.
Lemma from_trace G e mid len v pass K N n k u t raw z used H goal
 (w:window G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (tr:derives G(trace(dst v)pass n raw used z H))(mn:derives G(conditions N))(normal:derives G(nf N n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K))(go:offer G K n k u t raw z goal):derives G goal.
Proof.
 pose(pack:=package G e mid len v pass N n k u t raw z used H w tables nn val0 tr mn normal).
 exact(ArithmeticDevelopedCompactPackage.from_source G e mid len v K n k u t raw z _ goal w val0 mk cash pack
  (ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ tr)go).
Qed.
Theorem from_operand G e mid len v pass K N q c n k u t raw operand left right result used prior goal
 (w:window G e mid len v)(time:derives G(Le used len))(positive:derives G(Eq used(Succ prior)))
 (tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(val0:val G(src mid)n k u t raw)
 (mq:derives G(frame q))(mc:derives G(frame c))(parent:derives G(edge c n raw left))(child:derives G(edge c n operand right))
 (meet:derives G(Eq left right))(hist:derives G(path q n operand result used))
 (mn:derives G(conditions N))(normal:derives G(nf N n result))(mk:derives G(conditions K))(cash:derives G(funded v K))
 (go:offer G K n k u t raw result goal):derives G goal.
Proof.
 eapply(walk G e mid len v pass n k u t raw used goal w time tables nn val0).
 intros J f z H more tr;unfold dst in tr;rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 pose(B:=dst(rn f v));pose(p:=acted f pass);pose(q1:=sh B p).
 pose proof(more _ tables)as tab;rewrite ArithmeticParallelPassBounds.ready_rename in tab;unfold dst in tab;rewrite ArithmeticTermTowerBounds.iterate_rename in tab.
 pose(id0:=ArithmeticDevelopedJoinedSweepHistory.endpoints J q1(rr f q)(rr f c)(rr f c)(rn f n)(rn f raw)(rn f operand)z(rn f result)(rn f left)(rn f right)(rn f used)(rn f prior)H
  (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tab)ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more parent ArithmeticParallelPassObservation.obs_rename)ltac:(lift more child ArithmeticParallelPassObservation.obs_rename)
  (more _ meet)(more _ positive)(and_left _ _ _ tr)ltac:(lift more hist ArithmeticLambdaWorkerProfile.prefix_rename)).
 assert(paid:derives J(trace B p(rn f n)(rn f raw)(rn f used)(rn f result)H)).
 { apply and_intro;[apply(ArithmeticFusedSymbolicPlateauSweep.rename_history J q1(rn f n)(rn f raw)(rn f raw)z(rn f result)(rn f used)H(eq_reflexivity _ _)id0(and_left _ _ _ tr))|].
   eapply left_equality;[exact(addition_right _ _ _ (rn f n)id0)|exact(and_right _ _ _ tr)]. }
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(raw1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more val0);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw1.
 eapply(from_trace J _ (ArithmeticSourceLocations.moved f mid)(rn f len)(rn f v)p(rm f K)(rm f N)(rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)(rn f result)(rn f used)H _
   win tab ltac:(pose proof(more _ nn)as bound;cbn[rename_formula]in bound;rewrite ArithmeticProjectedNormalSweeps.source_ren in bound;exact bound)raw1 paid
   ltac:(lift more mn conditions_rename)ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift more mk conditions_rename)ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L j d next read;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in read.
 exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)read).
Qed.
End ArithmeticDevelopedJoinedWindowRead.
Print Assumptions ArithmeticDevelopedJoinedWindowRead.from_operand.
