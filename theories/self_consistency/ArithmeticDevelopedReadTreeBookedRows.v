(** A real booking at the smaller grade pays for the actual raw substitution
    in the compact checker, including its read script and endpoint bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourceLocations
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories
 ArithmeticParallelPassBounds ArithmeticDevelopedBookedChart ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedBookedHistoryClock ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedCompactPackage
 ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticTermTowerBounds ArithmeticDevelopedProjectedHistory ArithmeticOrderDeductions.
Module ArithmeticDevelopedReadTreeBookedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation tables:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation book:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation loc:=ArithmeticSourceLocations.moved.
Local Opaque ArithmeticTermTowerBounds.iterate.

Theorem at_value G R P p q e mid len v pass K B n k u t raw d l g h goal
 (w:win G e mid len v)(tab:derives G(tables(dst v)pass))(time:derives G(Le d len))
 (value:val G B n k u t raw)(initial:derives G(Le(Add n raw)(start mid)))
 (at0:derives G(book p q d n raw l g h))(tree:derives G(good R p n raw l))
 (previous:derives G(line(base R P)p(runs(dst v))(pass 4)d))
 (mk:derives G(conditions K))(cash:derives G(funded v K))(room:derives G(Le(it 153 B)(syntax_bound K)))
 (go:forall J f script y,mv G J f->derives J(Le script(it 794(rn f v)))->derives J(Le y(dst(rn f v)))->
   derives J(row(rm f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)script y)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedBookedHistoryClock.at_deadline G R P p q e mid len v pass n raw d l g h goal w tab time
    (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ value)initial at0 tree previous).
 intros J f N z H more mn norm tr.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(val1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value).
 pose proof(more _ tab)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
 pose proof(more _ initial)as begin0;cbn[rename_formula rename_term]in begin0;unfold start in begin0;rewrite ArithmeticTermTowerBounds.iterate_rename in begin0.
 pose proof(more _ room)as size;cbn[rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 eapply(ArithmeticDevelopedReadTreeOffsetHistory.fields J _ (loc f mid)(rn f len)(rn f v)(act f pass)(rm f K)N(rn f B)
   (rn f n)(rn f k)(rn f u)(rn f t)(rn f raw)z(rn f d)H(rename_formula f goal)w1 tb begin0 val1 tr mn norm
   ltac:(lift more mk conditions_rename)ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)size).
 intros L a script next price _ out actual;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in actual.
 rewrite rename_term_comp in price,out.
 exact(go L(fun i=>a(f i))script(rn a z)(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)price out actual).
Qed.
End ArithmeticDevelopedReadTreeBookedRows.
Print Assumptions ArithmeticDevelopedReadTreeBookedRows.at_value.
