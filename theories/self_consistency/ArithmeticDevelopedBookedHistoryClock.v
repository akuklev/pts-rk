(** Extract a terminal history at the actual booked deadline. The induction
    clock is local to this chart and this one deadline. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedDeadline ArithmeticDevelopedHistoryClock ArithmeticDevelopedBookedChart ArithmeticTermTowerBounds
 ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedLive ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticLiftedPassInvariant.
Module ArithmeticDevelopedBookedHistoryClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value. Local Abbreviation tables:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation book:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.

Lemma marked G R P p q d n raw l g h (at0:derives G(book p q d n raw l g h))(tree:derives G(good R p n raw l)):
 derives G(live(base R P)p d n raw g).
Proof.
 pose(literal:=and_right _ _ _ (and_right _ _ _ at0));pose(node:=and_right _ _ _ literal).
 eapply(ArithmeticUniformHistoryStamp.pack _ _ _ _ _ _ l _ h);[exact(and_left _ _ _ literal)|apply and_intro;[exact(and_left _ _ _ node)|]].
 apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyDeep.install;
 [apply ArithmeticFusedOccurrenceCopyPolicy.origin_in;exact(and_right _ _ _ node)|exact tree].
Qed.

Theorem at_deadline G R P p q e mid len v pass n raw d l g h goal
 (w:paid G e mid len v)(tab:derives G(tables(dst v)pass))(time:derives G(Le d len))
 (scope0:sc G n raw)(fits:derives G(Le(Add n raw)(start mid)))
 (at0:derives G(book p q d n raw l g h))(tree:derives G(good R p n raw l))
 (previous:derives G(line(base R P)p(runs(dst v))(pass 4)d))
 (go:forall J f N z H,mv G J f->derives J(conditions N)->derives J(nf N(rn f n)z)->
   derives J(trace(dst(rn f v))(act f pass)(rn f n)(rn f raw)(rn f d)z H)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose(seed:=marked G R P p q d n raw l g h at0 tree).
 pose(models:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ at0)))).
 eapply(ArithmeticDevelopedJoinedWindowRead.walk_scoped G e mid len v pass n raw d goal w time tab fits scope0).
 intros J f z H more tr.
 pose proof(more _ previous)as prev;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in prev.
 pose proof(more _ seed)as initial;rewrite ArithmeticUniformHistoryStamp.live_ren in initial.
 pose(last:=ArithmeticDevelopedHistoryClock.use J(base R P)(rr f p)_ _ (rn f d)(rn f n)(rn f raw)z(rn f g)H prev(and_left _ _ _ tr)initial).
 pose proof(more _ models)as m;rewrite ArithmeticUniformStampObservers.models_ren in m.
 eapply(ArithmeticDevelopedDeadline.zero_normal J(base R P)(rr f p)(rn f n)z(rn f g)(rename_formula f goal)m last).
 intros L a N next mn norm;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fa:=fun i=>a(f i));rewrite rename_term_comp in norm.
 eapply(go L fa N(rn a z)(rn a H)(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)mn norm).
 pose proof(next _ tr)as actual;rewrite ArithmeticProjectedSweepTerms.result_ren in actual.
 unfold dst in actual;rewrite !ArithmeticTermTowerBounds.iterate_rename in actual;repeat rewrite rename_term_comp in actual.
 unfold trace,act,ArithmeticParallelPassBounds.acted in actual|-*;rewrite rename_term_comp in actual;exact actual.
Qed.
End ArithmeticDevelopedBookedHistoryClock.
Print Assumptions ArithmeticDevelopedBookedHistoryClock.at_deadline.
