(** Both recursive reads consume the original bounded replay at their own
    index. The destination checker and pass table belong to the paid window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow
 ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticParallelPassBounds
 ArithmeticProjectedSweepTerms ArithmeticTermTowerBounds ArithmeticDevelopedCompactPackage ArithmeticDevelopedProjectedHistory
 ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedTerminalRow
 ArithmeticDevelopedBookedHistoryClock ArithmeticDevelopedHistoryClock ArithmeticDevelopedBookedChart
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPolicy.
Module ArithmeticDevelopedTerminalRead.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedTerminalRow.ArithmeticDevelopedTerminalRow.
Local Abbreviation rn := rename_term.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation start := ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation paid := ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready.
Local Abbreviation value := ArithmeticProjectedRawInput.value.
Local Abbreviation seen := ArithmeticDevelopedPhysicalOperandPredecessor.observed.
Local Opaque ArithmeticTermTowerBounds.iterate.

Theorem from_chart G K R P p q e mid len v pass n raw d l g h
 (window : paid G e mid len v) (tables : derives G (ready (dst v) pass))
 (time : derives G (Le d len)) (scope : ArithmeticProjectedRawInput.scoped G n raw)
 (fits : derives G (Le (Add n raw) (start mid)))
 (book : derives G (ArithmeticDevelopedBookedChart.booked p q d n raw l g h))
 (tree : derives G (ArithmeticFusedOccurrenceCopyTreeLive.good R p n raw l))
 (line : derives G (ArithmeticDevelopedHistoryClock.line (ArithmeticFusedOccurrenceCopyPolicy.observed R P)
                 p (ArithmeticParallelPassBounds.runs (dst v)) (pass 4) d))
 (mk : derives G (conditions K)) (cash : derives G (funded v K)) :
 derives G (terminal K (dst v) (pass 4) n raw d).
Proof.
 eapply (ArithmeticDevelopedBookedHistoryClock.at_deadline G R P p q e mid len v pass n raw d l g h _
   window tables time scope fits book tree line).
 intros J f N z H more mn nf tr.
 rewrite terminal_ren; unfold dst; rewrite ArithmeticTermTowerBounds.iterate_rename.
 apply (pack J (rename_parameters f K) (dst (rn f v)) (ArithmeticParallelPassBounds.acted f pass)
          (rn f n) (rn f raw) (rn f d) z H tr).
 apply (in_window _ _ N (rn f v)); [|exact mn| |exact (and_right _ _ _ tr)|exact nf].
 - pose proof (more _ mk) as h0; rewrite conditions_rename in h0; exact h0.
 - pose proof (more _ cash) as h0; rewrite ArithmeticDevelopedCompactPackage.funded_ren in h0; exact h0.
Qed.

Theorem read G K e mid len v pass n u t raw d (window : paid G e mid len v)
 (tables : derives G (ready (dst v) pass)) (depth : derives G (Le n (src mid)))
 (original : value G (src mid) n Zero u t raw)
 (mk : derives G (conditions K)) (cash : derives G (funded v K))
 (row : derives G (terminal K (dst v) (pass 4) n raw d)) :
 derives G (seen K n u t raw).
Proof.
 pose (fits := ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ depth original).
 eapply (open_terminal G K (dst v) pass n raw d _ row).
 intros J f z H more tr nf.
 rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 unfold dst in tr; rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 pose (w := ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 pose (original' := ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more original).
 rewrite ArithmeticProjectedNormalSweeps.source_ren in original'.
 pose proof (more _ tables) as tb; rewrite ArithmeticParallelPassBounds.ready_rename in tb.
 unfold dst in tb; rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
 pose proof (more _ fits) as bound; cbn [rename_formula rename_term] in bound.
 unfold start in bound; rewrite ArithmeticTermTowerBounds.iterate_rename in bound.
 pose proof (more _ mk) as model; rewrite conditions_rename in model.
 pose proof (more _ cash) as fund; rewrite ArithmeticDevelopedCompactPackage.funded_ren in fund.
 eapply (ArithmeticDevelopedReadTreeOffsetHistory.fields J _ (ArithmeticSourceLocations.moved f mid)
   (rn f len) (rn f v) (ArithmeticParallelPassBounds.acted f pass) (rename_parameters f K)
   (rename_parameters f K) _ (rn f n) Zero (rn f u) (rn f t) (rn f raw) z (rn f d) H _
   w tb bound original' tr model nf model fund (ArithmeticDevelopedCompactPackage.raw_syntax_capacity w fund)).
 intros L a script next _ _ _ work; rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 exact (ArithmeticDevelopedPhysicalOperandPredecessor.pack _ _ _ _ _ _ _ _ work).
Qed.
End ArithmeticDevelopedTerminalRead.
Print Assumptions ArithmeticDevelopedTerminalRead.from_chart.
Print Assumptions ArithmeticDevelopedTerminalRead.read.
