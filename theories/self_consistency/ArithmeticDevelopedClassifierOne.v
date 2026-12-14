(** At grade one the original rank-one worker identifies its sorted output
    with the single physical pass in the window. Its auxiliary checker can
    be chosen after the trace; only the final normality returns to K. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead
 ArithmeticBinaryConstructors ArithmeticSourceBinderOffsets ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticTypedModelSyntax ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticFusedOuterSourceTrace
 ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterSourceCases ArithmeticFusedOuterSourcePass ArithmeticFusedOuterApplication
 ArithmeticFusedOuterSourceSimulation ArithmeticFusedOuterPassSingle ArithmeticFusedContractedPriceOrigins ArithmeticFusedContractedPriceCoordinates ArithmeticFusedContractedPriceDestination
 ArithmeticDevelopedClassifierRow ArithmeticDevelopedTerminalRow ArithmeticDevelopedCompactPackage ArithmeticProjectedSweepTerms
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticDevelopedJoinedWindowRead ArithmeticDevelopedProjectedHistory
 ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticSourceLocations ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticModelCarrier
 ArithmeticFusedHigherSweepFresh ArithmeticWorkerBodyParallelProgram ArithmeticInductionSyntax ArithmeticDiscreteOrder.
Module ArithmeticDevelopedClassifierOne.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation one := (Succ Zero).
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation sh := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject.
Local Abbreviation sorted := ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation certificate := ArithmeticFusedOuterSourceTrace.certificate.
Local Abbreviation terminal := ArithmeticDevelopedTerminalRow.terminal.
Local Opaque iterate.

Lemma sorted_pass G M q n D z A C ca i cb y goal
 (mm : derives G (conditions M)) (arg : derives G (subject M n D z A C ca i cb))
 (low : derives G (Le i one)) (frame : derives G (ArithmeticParallelPassObservation.frame q))
 (cert : derives G (certificate q n C z y))
 (use : forall J f N, mv G J f -> derives J (conditions N) -> derives J (sorted N (rn f n) (rn f D) (rn f y) (rn f cb)) ->
                      derives J (rename_formula f goal)) : derives G goal.
Proof.
 pose (input := and_left _ _ _ arg).
 pose (work := and_intro _ _ _ (and_right _ _ _ arg) (eq_reflexivity G Zero)
      : derives G (ArithmeticFusedOuterSourceSelect.work false M n D A C C cb)).
 pose (bill := Add (syntax_bound M) (normal_bound M)).
 pose (fields := ArithmeticFusedContractedPriceOrigins.fields G M n D A z ca i bill input
           (ArithmeticAdditionCancellation.extend_right _ _ _) (ArithmeticDigitBounds.extend_left _ _ _)).
 eapply (ArithmeticSourceModelWitnesses.with_model G (iterate 10000 bill)).
 intros J f R N T H more _ _ _ _ model;rewrite iterate_rename in model.
 pose (P := rm f M). pose (Q := ArithmeticTypedModelSyntax.instance (iterate 10000 (rn f bill)) R N T H).
 pose proof (more _ fields) as inputs;rewrite ArithmeticFusedContractedPriceCoordinates.source_ren in inputs.
 pose (fuel := and_intro _ _ _ inputs (and_intro _ _ _ (ArithmeticTypedModelSyntax.syntax_cover J (iterate 10000 (rn f bill)))
                                             (ArithmeticTypedModelSyntax.normal_cover J (iterate 10000 (rn f bill))))
      : derives J (ArithmeticFusedContractedPriceOrigins.result 10000 P Q (rn f n) (rn f D) (rn f A) (rn f z) (rn f bill))).
 pose proof (more _ frame) as machine;rewrite ArithmeticParallelPassObservation.frame_rename in machine.
 pose proof (more _ cert) as path;rewrite ArithmeticFusedOuterSourceTrace.certificate_ren in path.
 pose proof (more _ input) as source;rewrite ArithmeticSourceBinderOffsets.input_ren in source.
 pose proof (more _ work) as rows;rewrite ArithmeticFusedOuterSourceSelect.work_ren in rows.
 pose (n1 := rn f n). pose (D1 := rn f D). pose (A1 := rn f A). pose (z1 := rn f z). pose (C1 := rn f C).
 pose (cb1 := rn f cb). pose (y1 := rn f y).
 apply (use J f Q more model).
 apply (ArithmeticFusedOuterSourceSelect.run ArithmeticFusedOuterApplication.physical false J P n1 D1 A1 z1
   (rn f ca) (rn f i) Zero C1 C1 cb1 _ ltac:(lift more mm conditions_rename) source (more _ low) rows).
 apply (ArithmeticFusedOuterSourceCases.integrate false J P Q (rr f q) n1 D1 A1 z1 Zero C1 C1 y1 y1 cb1);
 [exact (and_intro _ _ _ machine (and_intro _ _ _ path path))|].
 eapply (ArithmeticFusedOuterSourceSimulation.ready ArithmeticFusedOuterPassSingle.simulation false);
 [exact source|exact (more _ low)|exact rows|exact machine|
  exact (ArithmeticFusedContractedPriceDestination.covered _ _ _ _ _ _ _ _ _ _ _ model fuel)].
Qed.

Lemma certify G q n z C raw y (original : derives G (ArithmeticParallelPassViewSyntax.contracted q C z raw))
 (step : derives G (ArithmeticParallelPassObservation.actual q n raw y)) (fits : derives G (Le raw (q 0))) :
 derives G (certificate q n C z y).
Proof.
 unfold certificate,BEx;eapply ex_intro with (t:=raw).
 unfold inst,ArithmeticFusedOuterSourceTrace.at_raw,ArithmeticParallelPassViewSyntax.contracted,
 ArithmeticParallelPassObservation.actual,ArithmeticWorkerBodyParallelProgram.pass.
 cbn [subst_formula subst_term replace_zero];rewrite !fact_subst;unfold rr;
 cbn [map subst_term replace_zero];fold shift_term;rewrite !instantiate_shift_term.
 exact (and_intro _ _ _ fits (and_intro _ _ _ original step)).
Qed.
Lemma at_trace G M K B v pass n D z A C ca cb raw y H
 (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tb : derives G (ArithmeticParallelPassBounds.ready (dst v) pass))
 (room : derives G (Le (iterate 153 B) (dst v)))
 (arg : derives G (subject M n D z A C ca one cb))
 (value : ArithmeticProjectedRawInput.value G B n Zero z C raw)
 (trace : derives G (ArithmeticProjectedSweepTerms.result (dst v) pass n raw one y H)) :
 derives G (terminal K (dst v) (pass 4) n raw one).
Proof.
 pose (q := sh (dst v) pass).
 pose (fr := ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tb).
 pose (edge := ArithmeticFusedOuterSourcePass.history G q n raw y one H (eq_reflexivity _ _) (and_left _ _ _ trace)).
 assert (original : derives G (ArithmeticParallelPassViewSyntax.contracted q C z raw)).
 { apply (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _
          (transitive _ _ _ _ room (ArithmeticFusedHigherSweepFresh.raw_cover _ _))
          (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value) (and_left _ _ _ fr)
          (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)). }
 pose (fits := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Context [n;raw;y] 1 edge)).
 pose (cert := certify G q n z C raw y original edge fits).
 apply (ArithmeticDevelopedTerminalRow.pack G K (dst v) pass n raw one y H trace).
 eapply (sorted_pass G M q n D z A C ca one cb y _ mm arg (reflexive _ _) fr cert).
 intros J f N more mn sort;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 eapply (ArithmeticDevelopedTerminalRow.in_window J (rm f K) N (rn f v));
 [lift more mk conditions_rename|exact mn|lift more cash ArithmeticDevelopedCompactPackage.funded_ren| |exact (and_right _ _ _ sort)].
 pose proof (more _ (and_right _ _ _ trace)) as size;cbn [rename_formula rename_term] in size.
 unfold dst in size;rewrite iterate_rename in size;exact size.
Qed.

Lemma at_value G M K e mid len v pass n D z A C ca cb raw
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (time : derives G (Le one len))
 (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tb : derives G (ArithmeticParallelPassBounds.ready (dst v) pass))
 (depth : derives G (Le n (src mid))) (arg : derives G (subject M n D z A C ca one cb))
 (value : ArithmeticProjectedRawInput.value G (src mid) n Zero z C raw) :
 derives G (terminal K (dst v) (pass 4) n raw one).
Proof.
 assert (room : derives G (Le (iterate 153 (src mid)) (dst v))).
 { eapply transitive;[|exact (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window)].
   unfold src,ArithmeticProjectedSweepWindow.start_value;rewrite <-iterate_add;apply height_monotone;lia. }
 eapply (ArithmeticDevelopedJoinedWindowRead.walk G e mid len v pass n Zero z C raw one _ window time tb depth value).
 intros J f y H more tr;rewrite ArithmeticDevelopedTerminalRow.terminal_ren.
 pose proof (more _ tb) as tables;rewrite ArithmeticParallelPassBounds.ready_rename in tables.
 pose proof (more _ room) as bound;cbn [rename_formula] in bound;rewrite iterate_rename in bound.
 unfold dst in tables,bound,tr|-*;rewrite !iterate_rename in tables,bound,tr|-*.
 eapply (at_trace J (rm f M) (rm f K) (rn f (src mid)) (rn f v) (ArithmeticParallelPassBounds.acted f pass)
              (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f ca) (rn f cb) (rn f raw) y H);
 [lift more mm conditions_rename|lift more mk conditions_rename|lift more cash ArithmeticDevelopedCompactPackage.funded_ren|
 exact tables|exact bound|lift more arg ArithmeticDevelopedClassifierRow.subject_ren|exact (ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more value)|exact tr].
Qed.

Theorem line G M K e mid len v R pass (window : ArithmeticProjectedSweepWindow.paid G e mid len v)
 (time : derives G (Le one len)) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (passes : derives G (ArithmeticParallelPassBounds.ready (dst v) pass)) :
 derives G (ArithmeticDevelopedClassifierRow.line M K (src mid) R (dst v) (pass 4) one).
Proof.
 apply ArithmeticDevelopedClassifierRow.introduce;intros J f n D z A C ca cb raw more arg orig.
 pose proof (more _ table) as modelR;rewrite model_rename,iterate_rename in modelR.
 pose proof (more _ mk) as k1;rewrite conditions_rename in k1.
 pose (value := ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ k1 modelR orig).
 pose (depth := and_left _ _ _ orig);rewrite ArithmeticProjectedNormalSweeps.source_ren in depth,value.
 pose proof (more _ passes) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb.
 unfold dst in tb|-*;rewrite iterate_rename in tb|-*.
 eapply (at_value J (rm f M) (rm f K) _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v)
         (ArithmeticParallelPassBounds.acted f pass) n D z A C ca cb raw);
 [exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window)|exact (more _ time)|
 lift more mm conditions_rename|exact k1|lift more cash ArithmeticDevelopedCompactPackage.funded_ren|exact tb|exact depth|exact arg|exact value].
Qed.
Theorem low G M K e mid len v R pass i (window : ArithmeticProjectedSweepWindow.paid G e mid len v)
 (time : derives G (Le i len)) (small : derives G (Le i one))
 (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (passes : derives G (ArithmeticParallelPassBounds.ready (dst v) pass)) :
 derives G (ArithmeticDevelopedClassifierRow.line M K (src mid) R (dst v) (pass 4) i).
Proof.
 pose (row := ArithmeticDevelopedClassifierRow.property M K (src mid) R (dst v) (pass 4)).
 assert (cast : forall J b, derives J (Eq i b) ->
   derives J (ArithmeticDevelopedClassifierRow.line M K (src mid) R (dst v) (pass 4) b) ->
   derives J (ArithmeticDevelopedClassifierRow.line M K (src mid) R (dst v) (pass 4) i)).
 { intros J b eq;pose proof (eq_subst J b i row) as move;unfold row in move;
   rewrite !ArithmeticDevelopedClassifierRow.prop_inst in move;apply move,symmetry,eq. }
 eapply or_elim; [exact (forward _ _ _ (arithmetic G _ (order_successor i Zero)) small)| |].
 - eapply (cast _ Zero);[eapply forward;[apply arithmetic,order_zero|apply here]|].
   apply under;exact (ArithmeticDevelopedClassifierRow.base G M K e mid len v R pass window mm mk cash table passes).
 - apply (cast _ one (here G (Eq i one))).
   eapply (line (Eq i one::G) M K e mid len v R pass);
   [|eapply left_equality;[apply here|apply under;exact time]|apply under;exact mm|apply under;exact mk|
    apply under;exact cash|apply under;exact table|apply under;exact passes].
   destruct window as [sg upper first last rounds bound];constructor;apply under;assumption.
Qed.
End ArithmeticDevelopedClassifierOne.
Print Assumptions ArithmeticDevelopedClassifierOne.sorted_pass.
Print Assumptions ArithmeticDevelopedClassifierOne.line.
Print Assumptions ArithmeticDevelopedClassifierOne.low.
