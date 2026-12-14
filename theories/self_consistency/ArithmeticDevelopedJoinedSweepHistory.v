(** Two distinct inputs can share a reduct in their first physical sweep.
    Their equal-length positive histories then end at the same term, even
    when the shared reduct has further beta steps. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticGuardedSweepRemainder ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation
 ArithmeticParallelPassFunctionality ArithmeticLambdaWorkerProfile ArithmeticCapturedArgumentEndpoint.
Module ArithmeticDevelopedJoinedSweepHistory.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation path p n t z r:=(ArithmeticLambdaWorkerProfile.prefix(p 0)(p 5)n t z r).
Local Abbreviation history p n t z r H:=(ArithmeticNormalHistorySyntax.history(p 0)(p 5)n t z r H).
Lemma from_tail G p q c n x z y first last r k H
 (mp:derives G(frame p))(mq:derives G(frame q))(mc:derives G(frame c))
 (step:derives G(edge c n x y))(meet:derives G(Eq y first))(length:derives G(Eq r(Succ k)))
 (hist:derives G(history p n x z r H))(tail:derives G(path q n first last k)):derives G(Eq z last).
Proof.
 eapply(ArithmeticGuardedSweepRemainder.first G p n x z r k H _ length hist).
 intros J f more v first_edge remaining.
 pose(id0:=ArithmeticParallelPassFunctionality.observed J(rr f p)(rr f c)(rn f n)(rn f x)v(rn f y)
  ltac:(lift more mp ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)
  (or_right _ _ _ first_edge)ltac:(lift more step ArithmeticParallelPassObservation.obs_rename)).
 eapply(ArithmeticCapturedArgumentEndpoint.paired J(rr f p)(rr f q)(rn f n)v(rn f first)(rn f z)(rn f last)(rn f k)
  ltac:(lift more mp ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)
  (transitivity _ _ _ _ id0(more _ meet))remaining ltac:(lift more tail ArithmeticLambdaWorkerProfile.prefix_rename)).
Qed.
Theorem endpoints G p q c s n x t z last y w r k H
 (mp:derives G(frame p))(mq:derives G(frame q))(mc:derives G(frame c))(ms:derives G(frame s))
 (left:derives G(edge c n x y))(right:derives G(edge s n t w))(meet:derives G(Eq y w))(length:derives G(Eq r(Succ k)))
 (hist:derives G(history p n x z r H))(other:derives G(path q n t last r)):derives G(Eq z last).
Proof.
 eapply(ArithmeticGuardedSweepRemainder.from_prefix G q n t last r k _ length other).
 intros J f more v first_edge remaining.
 pose(id0:=ArithmeticParallelPassFunctionality.observed J(rr f s)(rr f q)(rn f n)(rn f t)(rn f w)v
  ltac:(lift more ms ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more right ArithmeticParallelPassObservation.obs_rename)(or_right _ _ _ first_edge)).
 exact(from_tail J(rr f p)(rr f q)(rr f c)(rn f n)(rn f x)(rn f z)(rn f y)v(rn f last)(rn f r)(rn f k)(rn f H)
  ltac:(lift more mp ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)ltac:(lift more left ArithmeticParallelPassObservation.obs_rename)
  (transitivity _ _ _ _ (more _ meet)id0)(more _ length)ltac:(lift more hist ArithmeticNormalHistorySyntax.history_rename)remaining).
Qed.
End ArithmeticDevelopedJoinedSweepHistory.
Print Assumptions ArithmeticDevelopedJoinedSweepHistory.endpoints.
