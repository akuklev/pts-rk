(** Construct the selected operand's own positive history from the original
    tower. At the first edge its completed child stamp has one fewer sweep;
    the simultaneous induction hypothesis pays the rest of this history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticProjectedRawInput ArithmeticProjectedSweepTerms
 ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedRegisteredHistoryRead
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedOperandDeadline ArithmeticDevelopedDeadline ArithmeticUniformHistoryStamp ArithmeticUniformStampObservers
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax
 ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedClockedWindow.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rm:=rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation record:=ArithmeticDevelopedRegisteredHistoryRead.history. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Definition offer G Q v n x goal:=forall J f z,mv G J f->record J(rm f Q)(rn f v)(rn f n)(rn f x)z->derives J(rename_formula f goal).
Lemma finish G A p Q e mid len v d pass q n operand right grade z H goal
 (w:win G e mid len v)(bound:derives G(Le(normal_bound Q)(src mid)))(time:derives G(Le(Succ d)len))(tab:derives G(ready(dst v)pass))
 (mp:derives G(models p))(mq:derives G(frame q))(first:derives G(edge q n operand right))(stamp:derives G(live A p d n right grade))
 (smaller:derives G(line A p(runs(dst v))(pass 4)d))(rows:derives G(hist(runs(dst v))(pass 4)n operand z(Succ d)H))
 (go:offer G Q v n operand goal):derives G goal.
Proof.
 pose(c:=sh(dst v)pass). pose(mc:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tab).
 pose(done0:=ArithmeticDevelopedOperandDeadline.endpoint G A p c q d n operand right z grade H mc mq first rows smaller stamp).
 eapply(ArithmeticDevelopedDeadline.zero_normal G A p n z grade goal mp done0).
 intros J f N more mn norm;apply(go J f(rn f z)more).
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 refine(ArithmeticDevelopedRegisteredHistoryRead.History _ _ _ (Succ(rn f d))(rn f d)(act f pass)(rr f c)N w1 _ (more _ time)(eq_reflexivity _ _) _ _ _ mn norm).
 - pose proof(more _ bound)as b;cbn[rename_formula]in b;rewrite ArithmeticProjectedNormalSweeps.source_ren in b;exact b.
 - pose proof(more _ tab)as b;rewrite ArithmeticParallelPassBounds.ready_rename in b;unfold dst in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - lift more mc ArithmeticParallelPassObservation.frame_rename.
 - pose(path:=ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ rows).
   lift more path ArithmeticLambdaWorkerProfile.prefix_rename.
Qed.
Theorem walk G A p Q e mid len v d pass q n k u t operand right grade goal
 (w:win G e mid len v)(bound:derives G(Le(normal_bound Q)(src mid)))(time:derives G(Le(Succ d)len))(tab:derives G(ready(dst v)pass))
 (nn:derives G(Le n(src mid)))(raw:val G(src mid)n k u t operand)
 (mp:derives G(models p))(mq:derives G(frame q))(first:derives G(edge q n operand right))(stamp:derives G(live A p d n right grade))
 (smaller:derives G(line A p(runs(dst v))(pass 4)d))(go:offer G Q v n operand goal):derives G goal.
Proof.
 eapply(ArithmeticDevelopedJoinedWindowRead.walk G e mid len v pass n k u t operand(Succ d)goal w time tab nn raw).
 intros J f z H more tr;unfold dst in tr;rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 refine(finish J A(rr f p)(rm f Q)_ (ArithmeticSourceLocations.moved f mid)(rn f len)(rn f v)(rn f d)(act f pass)(rr f q)
  (rn f n)(rn f operand)(rn f right)(rn f grade)z H _ w1 _ (more _ time)_
  ltac:(lift more mp ArithmeticUniformStampObservers.models_ren)ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more first ArithmeticParallelPassObservation.obs_rename)ltac:(lift more stamp ArithmeticUniformHistoryStamp.live_ren)_ (and_left _ _ _ tr) _).
 - pose proof(more _ bound)as b;cbn[rename_formula]in b;rewrite ArithmeticProjectedNormalSweeps.source_ren in b;exact b.
 - pose proof(more _ tab)as b;rewrite ArithmeticParallelPassBounds.ready_rename in b;unfold dst in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - pose proof(more _ smaller)as h;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in h;unfold dst in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - intros L j answer next paid;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in paid.
   exact(go L _ answer(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)paid).
Qed.
End ArithmeticDevelopedClockedWindow.
Print Assumptions ArithmeticDevelopedClockedWindow.walk.
