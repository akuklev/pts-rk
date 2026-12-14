(** The completed right child of a decorated beta supplies a live stamp at
    the preceding clock. Follow its later ordinary sweeps with the smaller
    induction hypothesis, then read normality from the resulting zero row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance
 ArithmeticUniformHistoryStamp ArithmeticUniformSweepWitness ArithmeticUniformStampObservers ArithmeticParallelPassObservation
 ArithmeticParallelPassFunctionality ArithmeticDevelopedHistoryClock ArithmeticNormalHistorySyntax ArithmeticGuardedSweepRemainder
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticDevelopedDeadline.
Module ArithmeticDevelopedOperandDeadline.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation watch:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Definition child G A p d kind s r P (fr:ArithmeticUniformSweepBetaSource.frame G p kind s d r P)
 (kids:derives G(ArithmeticUniformSweepProvenance.call A p d kind s r)):derives G(live A p d(s 1)(r 6)(s 7)).
Proof.
 pose(right:=and_right _ _ _ kids).
 apply(ArithmeticUniformHistoryStamp.pack G A p d(s 1)(r 6)(r 7)(s 7)(r 8)).
 - exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr).
 - exact(and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ right))(and_left _ _ _ (and_right _ _ _ right))).
Defined.
Definition endpoint G A p c q d n operand right z grade H
 (mc:derives G(watch c))(mq:derives G(watch q))(first:derives G(edge q n operand right))
 (history:derives G(hist(c 0)(c 5)n operand z(Succ d)H))
 (smaller:derives G(line A p(c 0)(c 5)d))(stamped:derives G(live A p d n right grade)):
 derives G(live A p Zero n z grade).
Proof.
 eapply(ArithmeticGuardedSweepRemainder.first G c n operand z(Succ d)d H);[apply eq_reflexivity|exact history|].
 intros J f more y swept tail;rewrite ArithmeticUniformHistoryStamp.live_ren.
 pose(equal:=ArithmeticParallelPassFunctionality.observed J(ren f q)(ren f c)(rn f n)(rn f operand)(rn f right)y
  ltac:(lift more mq ArithmeticParallelPassObservation.frame_rename)ltac:(lift more mc ArithmeticParallelPassObservation.frame_rename)
  ltac:(lift more first ArithmeticParallelPassObservation.obs_rename)(or_right _ _ _ swept)).
 eapply(ArithmeticDevelopedHistoryClock.prefix_use J A(ren f p)(ren f c)(rn f d)(rn f n)y(rn f z)(rn f grade));
 [lift more smaller ArithmeticDevelopedHistoryClock.line_ren|exact tail|eapply ArithmeticDevelopedHistoryClock.live_term;[exact equal|lift more stamped ArithmeticUniformHistoryStamp.live_ren]].
Defined.
Theorem normal G A p c q d kind s r P z H goal
 (fr:ArithmeticUniformSweepBetaSource.frame G p kind s d r P)(kids:derives G(ArithmeticUniformSweepProvenance.call A p d kind s r))
 (mc:derives G(watch c))(mq:derives G(watch q))(first:derives G(edge q(s 1)(s 3)(r 6)))
 (history:derives G(hist(c 0)(c 5)(s 1)(s 3)z(Succ d)H))(smaller:derives G(line A p(c 0)(c 5)d))
 (go:forall J f N,mv G J f->derives J(conditions N)->derives J(nf N(rn f(s 1))(rn f z))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 exact(ArithmeticDevelopedDeadline.zero_normal G A p(s 1)z(s 7)goal(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)
  (endpoint G A p c q d(s 1)(s 3)(r 6)z(s 7)H mc mq first history smaller (child G A p d kind s r P fr kids))go).
Qed.
End ArithmeticDevelopedOperandDeadline.
Print Assumptions ArithmeticDevelopedOperandDeadline.normal.
