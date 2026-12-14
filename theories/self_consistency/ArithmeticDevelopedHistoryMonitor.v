(** Queries are attached to physical edges. Unary origins can be entered
    and projected, so the same smaller-clock result pays the underlying
    stamped operand even inside the monitored occurrence induction. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedPhysicalQueryMotive ArithmeticUniformHistoryStamp ArithmeticUniformSweepWitness
 ArithmeticUniformSweepInduction ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedHistoryMonitor.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Section Observers.
Context {A X Z P w K Y addr D n k arg} (M:=ArithmeticDevelopedPhysicalQueryMotive.monitor A X Z P w K Y addr D n k arg).
Lemma enter G p d m t g (src:derives G(live A p d m t g)):derives G(live M p d m t g).
Proof.
 eapply(ArithmeticUniformHistoryStamp.open_live _ _ _ _ _ _ _ _ src);intros J f l h more pt.
 rewrite ArithmeticUniformHistoryStamp.live_ren;eapply ArithmeticUniformHistoryStamp.pack.
 - pose proof(more _ (and_left _ _ _ src))as sc;unfold ArithmeticUniformSweepInduction.scope in sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
 - apply and_intro;[exact(and_left _ _ _ pt)|apply ArithmeticDevelopedPhysicalQueryMotive.enter;exact(and_right _ _ _ pt)].
Qed.
Lemma leave G p d m t g (src:derives G(live M p d m t g)):derives G(live A p d m t g).
Proof.
 eapply(ArithmeticUniformHistoryStamp.open_live _ _ _ _ _ _ _ _ src);intros J f l h more pt.
 rewrite ArithmeticUniformHistoryStamp.live_ren;eapply ArithmeticUniformHistoryStamp.pack.
 - pose proof(more _ (and_left _ _ _ src))as sc;unfold ArithmeticUniformSweepInduction.scope in sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc.
 - exact(and_intro _ _ _ (and_left _ _ _ pt)(and_left _ _ _ (and_right _ _ _ pt))).
Qed.
Theorem preceding G p V Q d (smaller:derives G(line M p V Q d)):derives G(line A p V Q d).
Proof.
 apply ArithmeticDevelopedHistoryClock.introduce;intros J f m x z g H more hist start.
 pose proof(more _ smaller)as law;rewrite ArithmeticDevelopedHistoryClock.line_ren in law.
 exact(leave _ _ _ _ _ _ (ArithmeticDevelopedHistoryClock.use _ _ _ _ _ _ _ _ _ _ _ law hist(enter _ _ _ _ _ _ start))).
Qed.
End Observers.
End ArithmeticDevelopedHistoryMonitor.
Print Assumptions ArithmeticDevelopedHistoryMonitor.preceding.
