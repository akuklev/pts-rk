(** Spend the actual first contraction and only then invoke the strict
    physical predecessor. The copied output takes its origin from the
    transition already supplied by the underlying sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticUniformSweepWitness ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource
 ArithmeticRankedRedexProgram ArithmeticRankStampShiftFrame ArithmeticParallelPassObservation ArithmeticDevelopedOperandDeadline
 ArithmeticDevelopedHistoryClock ArithmeticNormalHistorySyntax ArithmeticUniformSweepStep ArithmeticUniformStampObservers.
Module ArithmeticDevelopedReadTreePhysicalFirst.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation tick:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation emit:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Lemma copy G base A p q d kind s r mark flag
 (where0:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (done:derives G(emit base p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag)):
 derives G(live base p d(s 1)(r 9)(s 10)).
Proof.
 eapply(ArithmeticUniformHistoryStamp.pack G base p d(s 1)(r 9)mark(s 10)flag).
 - exact(ArithmeticUniformSweepSite.destination G p q d(s 1)(phys s)(r 9)(ArithmeticUniformSweepSite.supplied0 where0)
    (ArithmeticUniformSweepSite.source_scoped where0)(ArithmeticUniformSweepSite.real where0)).
 - exact(and_intro _ _ _ (and_left _ _ _ post)(and_left _ _ _ done)).
Qed.
Theorem after G A p q machine d n raw first z grade H
 (mq:derives G(frame q))(mm:derives G(frame machine))(physical:derives G(edge machine n raw first))
 (mark:derives G(live A p d n first grade))(previous:derives G(tick A p(q 0)(q 5)d))
 (history:derives G(hist(q 0)(q 5)n raw z(Succ d)H)):derives G(live A p Zero n z grade).
Proof.
 exact(ArithmeticDevelopedOperandDeadline.endpoint G A p q machine d n raw first z grade H
   mq mm physical history previous mark).
Qed.
Theorem at_copy G base A p q sweep d kind s r mark flag z H
 (where0:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))(done:derives G(emit base p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (paid:derives G(frame sweep))(previous:derives G(tick base p(sweep 0)(sweep 5)d))(history:derives G(hist(sweep 0)(sweep 5)(s 1)(phys s)z(Succ d)H)):
 derives G(live base p Zero(s 1)z(s 10)).
Proof.
 eapply(after G base p sweep q d(s 1)(phys s)(r 9)z(s 10)H paid
   (and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 where0)))(ArithmeticUniformSweepSite.real where0)
   (copy G base A p q d kind s r mark flag where0 post done)previous history).
Qed.
End ArithmeticDevelopedReadTreePhysicalFirst.
Print Assumptions ArithmeticDevelopedReadTreePhysicalFirst.at_copy.
