(** Choose the row at the actual source location. Its raw-table witness
    comes from bounded least-model existence. A single width suffices for
    all later observers and can include the table codes of the first site. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws
 ArithmeticProductComparison ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticParallelRoundResources
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticProjectedSweepWindow ArithmeticTypedSourceLocalSweeps ArithmeticDevelopedProjectedHistory
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedZeroSelection ArithmeticDevelopedClassifierStages ArithmeticDevelopedClassifierTables
 ArithmeticDevelopedClassifierWindow ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierSource ArithmeticDevelopedTerminalRead
 ArithmeticDevelopedTerminalRow ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedCompactPackage ArithmeticParallelPassBounds
 ArithmeticDevelopedClassifierCost ArithmeticSubstitutionComposition ArithmeticDomainSyntax ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticSourcePremiseInduction.
Module ArithmeticDevelopedClassifierDescent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticProjectedSweepWindow.ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation adv := ArithmeticTowerFixedIteration.advance. Local Abbreviation cap := ArithmeticFiniteSetActions.capacity.
Local Abbreviation stages := ArithmeticDevelopedClassifierStages.stages. Local Abbreviation stored := ArithmeticDevelopedClassifierTables.stored.
Local Abbreviation covers := ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation line := ArithmeticDevelopedClassifierRow.line.
Local Abbreviation raw_model := ArithmeticCheckerFacts.model. Local Opaque iterate.

Definition width height v extra := ArithmeticFusedZeroSelection.sum [height;end_value v;cap (Succ (iterate 153 (end_value v)));extra].
Lemma width_ren height v extra f : rn f (width height v extra) = width (rn f height) (rn f v) (rn f extra).
Proof. unfold width,ArithmeticFusedZeroSelection.sum,cap,end_value;cbn [fold_right rename_term];rewrite !iterate_rename;reflexivity. Qed.
Lemma stages_ren W h b t K v Q d f : rename_formula f (stages W h b t K v Q d) =
 stages (rn f W) (rn f h) (rn f b) (rn f t) (rm f K) (rn f v) (rn f Q) (rn f d).
Proof.
 rewrite <- ArithmeticDomainSyntax.variables_substitution,ArithmeticDevelopedClassifierStages.stages_sub,!ArithmeticSubstitutionComposition.term_variables.
 f_equal;apply map_parameters_ext;intro x;apply ArithmeticSubstitutionComposition.term_variables.
Qed.
Local Lemma advance_bound k G t : derives G (Le t (adv k t)).
Proof. induction k;[apply reflexive|apply successor_right,IHk]. Qed.
Local Lemma cap_mono G a b (p : derives G (Le a b)) : derives G (Le (cap a) (cap b)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;[apply reflexive|exact p]. Qed.

Definition coordinates mid R i (j:nat) := match j with
 |0=>index mid |1=>digit mid |2=>seed mid |3=>raw mid |4=>normal mid |5=>worker mid |6=>entry mid |7=>R |_=>i end.
Theorem at_location G e mid d v extra K Q R i (M := at_model mid) (B := source mid) (W := width (e 3) v extra)
 (w : paid G e mid d v) (m : derives G (conditions M)) (fits : derives G (covers M B))
 (codes : derives G (stored W (raw mid) (normal mid) (worker mid) (entry mid)))
 (mr : derives G (raw_model (iterate 153 B) R (Succ (iterate 153 B))))
 (br : derives G (Le R (cap (Succ (iterate 153 B))))) (time : derives G (Le i d))
 (rows : derives G (stages W (e 3) (e 5) (e 6) K v Q d)) : derives G (line M K B R (end_value v) Q i).
Proof.
 pose (a := coordinates mid R i).
 assert (lim : derives G (Le B (end_value v))).
 { eapply transitive;[unfold B,source;exact (height_monotone 256 432 ltac:(lia) G (digit mid))|
   exact (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w)]. }
 pose (index0 := transitive _ _ _ _ (advance_bound 432 G (index mid))
       (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (start_at mid) _)
       (transitive _ _ _ _ (rounds _ _ _ _ _ w) (end_room _ _ _ _ _ w)))).
 pose (time0 := transitive _ _ _ _ time (transitive _ _ _ _ (ArithmeticParallelRoundResources.rows G d (start_at mid))
            (transitive _ _ _ _ (rounds _ _ _ _ _ w) (end_room _ _ _ _ _ w)))).
 pose (seed0 := transitive _ _ _ _ (ArithmeticTypedModelSyntax.normal_cover G (seed mid)) (transitive _ _ _ _ (and_right _ _ _ fits) lim)).
 pose (digit0 := transitive _ _ _ _ (increasing 256 G (digit mid)) lim).
 pose (raw0 := transitive _ _ _ _ br (cap_mono _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (monotone 153 _ _ _ lim)))).
 assert (all_fit : forall j, j<9 -> derives G (Le (a j) W)).
 { intros j hj;unfold a,coordinates;do 9 (destruct j as [|j];[first [
    exact (and_left _ _ _ codes)|exact (and_left _ _ _ (and_right _ _ _ codes))|
    exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ codes)))|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ codes)))|
    solve [eapply transitive;[first [exact index0|exact time0|exact seed0|exact digit0|exact raw0]|unfold W,width;ArithmeticFusedZeroSelection.pick]]]|]);lia. }
 apply (ArithmeticDevelopedClassifierStages.use_stage G W (e 3) (e 5) (e 6) K v Q d a all_fit);[|exact rows].
 apply and_intro;[|apply and_intro;[exact mr|apply and_intro;[exact fits|apply and_intro;[exact (end_room _ _ _ _ _ w)|
   apply and_intro;[exact (start_digit _ _ _ _ _ w)|apply and_intro;[exact (end_digit _ _ _ _ _ w)|exact time]]]]]].
 apply and_intro;[exact (original_model _ _ m)|apply and_intro;[exact (normal_model _ _ m)|
   apply and_intro;[exact (worker_model _ _ m)|exact (entry_model _ _ m)]]].
Qed.
Local Lemma raw_table G B goal
 (use : forall J f R, ArithmeticSourceModelWitnesses.extends G J f ->
  derives J (Le R (cap (Succ (rn f B)))) -> derives J (raw_model (rn f B) R (Succ (rn f B))) ->
  derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|].
 eapply (use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Theorem evaluate G e mid len v extra K pass n D z A C ca i cb rawValue U T (M := at_model mid) (W := width (e 3) v extra)
 (w : paid G e mid len v) (m : derives G (conditions M)) (fits : derives G (covers M (source mid)))
 (codes : derives G (stored W (raw mid) (normal mid) (worker mid) (entry mid))) (time : derives G (Le i len))
 (mk : derives G (conditions K)) (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tables : derives G (ArithmeticParallelPassBounds.ready (end_value v) pass))
 (input : derives G (ArithmeticDevelopedClassifierRow.subject M n D z A C ca i cb))
 (checker : derives G (raw_model U T (Succ U)))
 (operation : derives G (ArithmeticCheckerFacts.fact T (Succ U) ArithmeticCheckerProgram.Substitute [Zero;z;C;rawValue]))
 (rows : derives G (stages W (e 3) (e 5) (e 6) K v (pass 4) len)) :
 derives G (And (ArithmeticDevelopedTerminalRow.terminal K (end_value v) (pass 4) n rawValue i)
                (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z C rawValue)).
Proof.
 apply (raw_table G (iterate 153 (source mid)));intros J f R more small table.
 cbn [rename_formula];rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren,ArithmeticDevelopedTerminalRow.terminal_ren.
 unfold end_value at 1;rewrite iterate_rename.
 pose (w1 := ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose proof (more _ m) as m1;unfold M in m1;rewrite conditions_rename,at_model_rename in m1.
 pose proof (more _ fits) as cover1;unfold M in cover1;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,at_model_rename,
   ArithmeticProjectedNormalSweeps.source_ren in cover1.
 pose proof (more _ codes) as codes1;unfold stored,W in codes1;cbn [rename_formula] in codes1;rewrite width_ren in codes1.
 pose proof (more _ rows) as rows1;unfold W in rows1;rewrite stages_ren,width_ren in rows1.
 rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in small,table.
 pose (line1 := at_location J (ArithmeticSourcePremiseInduction.acted f e) (moved f mid) (rn f len) (rn f v) (rn f extra)
      (rm f K) (rn f (pass 4)) R (rn f i) w1 m1 cover1 codes1 table small (more _ time) rows1).
 pose proof (more _ input) as arg;unfold M in arg;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in arg.
 pose (k1 := ltac:(lift more mk conditions_rename) : derives J (conditions (rm f K))).
 pose (paid1 := ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren) : derives J (ArithmeticDevelopedCompactPackage.funded (rn f v) (rm f K))).
 pose proof (more _ checker) as check1;rewrite ArithmeticCheckerFacts.model_rename in check1.
 pose proof (more _ operation) as op;rewrite ArithmeticCheckerFacts.fact_rename in op.
 pose (src1 := ArithmeticDevelopedClassifierSource.original J (rm f K) _ (moved f mid) (rn f len) (rn f v) R
    (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f ca) (rn f i) (rn f cb) (rn f rawValue) (rn f U) (rn f T)
    w1 m1 k1 paid1 table arg check1 op).
 pose (terminal := ArithmeticDevelopedClassifierRow.at_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ line1 arg src1).
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold end_value in tb;rewrite iterate_rename in tb.
 apply and_intro;[exact terminal|].
 exact (ArithmeticDevelopedTerminalRead.read J (rm f K) _ (moved f mid) (rn f len) (rn f v) (ArithmeticParallelPassBounds.acted f pass)
     (rn f n) (rn f z) (rn f C) (rn f rawValue) (rn f i) w1 tb (and_left _ _ _ src1)
     (ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ k1 table src1) k1 paid1 terminal).
Qed.
Theorem read G e mid len v extra K pass n D z A C ca i cb rawValue U T (M := at_model mid) (W := width (e 3) v extra)
 (w : paid G e mid len v) (m : derives G (conditions M)) (fits : derives G (covers M (source mid)))
 (codes : derives G (stored W (raw mid) (normal mid) (worker mid) (entry mid))) (time : derives G (Le i len))
 (mk : derives G (conditions K)) (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tables : derives G (ArithmeticParallelPassBounds.ready (end_value v) pass))
 (input : derives G (ArithmeticDevelopedClassifierRow.subject M n D z A C ca i cb))
 (checker : derives G (raw_model U T (Succ U)))
 (operation : derives G (ArithmeticCheckerFacts.fact T (Succ U) ArithmeticCheckerProgram.Substitute [Zero;z;C;rawValue]))
 (rows : derives G (stages W (e 3) (e 5) (e 6) K v (pass 4) len)) :
 derives G (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z C rawValue).
Proof.
 exact (and_right _ _ _ (evaluate G e mid len v extra K pass n D z A C ca i cb rawValue U T w m fits codes time mk cash tables input checker operation rows)).
Qed.
(** The model and its four codes are the witnesses returned by the head
    purchase. Both its carriers and its stored codes fit before the next
    sweep begins. *)
Theorem purchase G e mid d v extra O N H E (P := at_model mid)
 (bill := ArithmeticDevelopedClassifierTables.bill P) (next := ArithmeticDevelopedClassifierWindow.child mid bill O N H E)
 (Z := at_model next) (W := width (e 3) v extra)
 (parent : paid G e mid (Succ d) v) (bounds : derives G (covers P (source mid)))
 (codes : derives G (stored (ArithmeticTypedModelSyntax.storage bill) O N H E)) :
 (paid G e next d v * (derives G (covers Z (source next)) * derives G (stored W O N H E)))%type.
Proof.
 pose (sb := and_left _ _ _ bounds). pose (nb := and_right _ _ _ bounds).
 pose (syn := ArithmeticDevelopedClassifierCost.syntax_bound G P (source mid) sb nb).
 pose (nrm := ArithmeticDevelopedClassifierCost.normal_bound G P (source mid) sb nb).
 pose (st0 := ArithmeticDevelopedClassifierCost.storage_bound G P (source mid) sb nb).
 pose (room := height_monotone 11 26 ltac:(lia) G (source mid)).
 pose (child0 := ArithmeticDevelopedClassifierWindow.predecessor G e mid d v bill O N H E parent (transitive _ _ _ _ nrm room)).
 pose (visible := transitive _ _ _ _ (height_monotone 256 432 ltac:(lia) G (digit next))
                       (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ child0)).
 assert (storage : derives G (Le (ArithmeticTypedModelSyntax.storage bill) W)).
 { eapply transitive;[exact st0|eapply transitive;[exact (height_monotone 12 26 ltac:(lia) G (source mid))|
   eapply transitive;[exact visible|unfold W,width;ArithmeticFusedZeroSelection.pick]]]. }
 split;[exact child0|split;[apply and_intro;[exact (transitive _ _ _ _ syn room)|exact (transitive _ _ _ _ nrm room)]|]].
 unfold stored;apply and_intro;[|apply and_intro;[|apply and_intro]].
 all: eapply transitive;[EAProofTactics.ProjectField.field codes|exact storage].
Qed.
Theorem changed G e mid d v extra K pass O N H E n D z A C ca i cb rawValue U T
 (P := at_model mid) (bill := ArithmeticDevelopedClassifierTables.bill P)
 (Z := ArithmeticTypedModelSyntax.instance bill O N H E) (W := width (e 3) v extra)
 (parent : paid G e mid (Succ d) v) (bounds : derives G (covers P (source mid)))
 (codes : derives G (stored (ArithmeticTypedModelSyntax.storage bill) O N H E))
 (time : derives G (Le i d)) (mz : derives G (conditions Z)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tables : derives G (ArithmeticParallelPassBounds.ready (end_value v) pass))
 (input : derives G (ArithmeticDevelopedClassifierRow.subject Z n D z A C ca i cb))
 (checker : derives G (raw_model U T (Succ U)))
 (operation : derives G (ArithmeticCheckerFacts.fact T (Succ U) ArithmeticCheckerProgram.Substitute [Zero;z;C;rawValue]))
 (rows : derives G (stages W (e 3) (e 5) (e 6) K v (pass 4) d)) :
 derives G (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z C rawValue).
Proof.
 destruct (purchase G e mid d v extra O N H E parent bounds codes) as [child0 [fits storage]].
 exact (read G e (ArithmeticDevelopedClassifierWindow.child mid bill O N H E) d v extra K pass n D z A C ca i cb rawValue U T
            child0 mz fits storage time mk cash tables input checker operation rows).
Qed.
End ArithmeticDevelopedClassifierDescent.
Print Assumptions ArithmeticDevelopedClassifierDescent.at_location.
Print Assumptions ArithmeticDevelopedClassifierDescent.read.
Print Assumptions ArithmeticDevelopedClassifierDescent.changed.
Print Assumptions ArithmeticDevelopedClassifierDescent.evaluate.
