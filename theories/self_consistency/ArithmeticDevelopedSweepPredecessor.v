(** In a copied application the earlier operand can be a grandchild of
    the sweep site. Keep the strict structural prefix of the original
    ranked-occurrence induction available while checking each constructor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
 ArithmeticUniformSweepSite ArithmeticUniformSweep ArithmeticRankStampShiftFrame ArithmeticRankedRedexProgram ArithmeticParallelPassObservation
 ArithmeticUniformRankedNodes ArithmeticUniformHistoryStamp ArithmeticDevelopedClockedSweep ArithmeticDevelopedHistoryClock ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticBoundedQuantifierBlocks
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction
 ArithmeticUniformSweepWitness ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSweepPredecessor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation motive := ArithmeticUniformSweepInduction.motive.
Local Abbreviation test := ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation act := ArithmeticUniformSweepInduction.action.
Definition prefix A e t := before (ArithmeticRankedOccurrenceInduction.property (motive A) e) t.
Definition literal G A e := forall k s, derives G (prefix A e (source k s)) ->
 derives G (constraints k s) -> data G k e s -> ArithmeticRankedOccurrenceInduction.mapped G (motive A) k e s ->
 derives G (act A e (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Definition rules G A e := forall J f u, ext G J f -> (forall i, u i = rename_term f (e i)) -> literal J A u.

Lemma later G A e J f (more : ext G J f) (law : rules G A e) : rules J A (ren f e).
Proof.
 intros K g u next same. apply (law K (fun i => g (f i)) u (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more next)).
 intro i;rewrite same;apply rename_term_comp.
Qed.

Lemma at_entry G A e d n t l g h (model : derives G (model_at e)) (law : rules G A e)
 (prior : derives G (prefix A e t)) (ranked : derives G (entry e d n t l g h)) :
 derives G (test (motive A) e d n t l g h).
Proof.
 eapply (invert G e d n t l g h);[exact model|exact ranked|].
 intros J f more k s fits ed en et el eg eh bounds inputs;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose proof (more _ prior) as ih;unfold prefix in ih;rewrite before_rename,ArithmeticRankedOccurrenceInduction.property_rename in ih.
 pose (here0 := ArithmeticPrefixRules.restrict J _ (source k s) _ ih (right_equality _ _ _ _ et (reflexive _ _))).
 eapply (ArithmeticUniformSweepInduction.move J (motive A) (ren f e) _ _ _ _ _ _ _ _ _ _ _ _ ed en et el eg eh).
 exact (law J f (ren f e) more ltac:(reflexivity) k s here0 bounds inputs
   (ArithmeticRankedOccurrenceInduction.children J (motive A) k (ren f e) s _ ih et inputs)).
Qed.

Theorem run G A e d n t l g h u (model : derives G (model_at e)) (law : rules G A e)
 (ranked : derives G (entry e d n t l g h)) (input : derives G (ArithmeticUniformSweepInduction.request A e d n t l g h u)) :
 derives G (ArithmeticUniformSweepWitness.output A (ArithmeticUniformSweepInduction.fixed e) (e 4) n t l g h u).
Proof.
 assert (all : derives G (All (ArithmeticRankedOccurrenceInduction.property (motive A) e))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold ArithmeticRankedOccurrenceInduction.point;apply bounded_imp;
       [apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded].
   - apply all_intro,imp_intro;match goal with |- derives (?F :: _) _ => pose (m := ArithmeticSourceModelWitnesses.under_binder G F) end.
     pose (shifted := ArithmeticRankedOccurrenceInduction.lift_model G e _ S m model).
     eapply ArithmeticRankedOccurrenceInduction.at_step;[exact shifted| |].
     + unfold past,ArithmeticInductionSyntax.insert;rewrite ArithmeticRankedOccurrenceInduction.property_rename;apply here.
     + intros J f more dd nn tt ll gg hh ih row.
       exact (at_entry J A _ dd nn tt ll gg hh (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more shifted)
         (later _ _ _ _ _ more (later _ _ _ _ _ m law)) ih row). }
 pose proof (all_elim G _ t all) as row;rewrite ArithmeticRankedOccurrenceInduction.property_inst in row.
 exact (ArithmeticUniformSweepInduction.use G A e d n t l g h u
   (ArithmeticRankedOccurrenceInduction.use G (motive A) e d n t l g h row ranked) input).
Qed.
Local Abbreviation fixp := ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass := ArithmeticUniformSweepInduction.pass.
Local Abbreviation conf := ArithmeticUniformSweepInduction.config.
Local Abbreviation site := ArithmeticUniformSweepSite.site.
Local Abbreviation supplied := ArithmeticUniformSweepSite.supplied.
Local Abbreviation allowed := ArithmeticUniformSweepSite.allowed.
Local Abbreviation mapped := ArithmeticRankedOccurrenceInduction.mapped.

Lemma literal_same G A e u (same : forall j, e j = u j) (case0 : literal G A e) : literal G A u.
Proof.
 intros k s prior bounds fields kids.
 assert (prop : ArithmeticRankedOccurrenceInduction.property (motive A) e = ArithmeticRankedOccurrenceInduction.property (motive A) u).
 { apply ArithmeticRankedOccurrenceInduction.row_ext;intro j;unfold ren;rewrite same;reflexivity. }
 assert (inputs : data G k e s).
 { destruct k as [[]|[]|[]];cbn [data] in fields|-*.
   1-2:rewrite (same 2),(same 3);exact fields.
   all:unfold left,right,entry;rewrite (same 0),(same 1);exact fields. }
 assert (children : mapped G (motive A) k e s).
 { destruct k as [v|v|v];[exact tt| |];destruct kids as [a b];split;
     rewrite (ArithmeticRankedOccurrenceInduction.test_ext (motive A) e u _ _ _ _ _ _ same);assumption. }
 change (derives G (test (motive A) u (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k))).
 rewrite <-(ArithmeticRankedOccurrenceInduction.test_ext (motive A) e u _ _ _ _ _ _ same).
 apply (case0 k s);[unfold prefix;rewrite prop;exact prior|exact bounds|exact inputs|exact children].
Qed.

Definition sites G A root := forall J f e k s u, ext G J f -> (forall j, e j = rename_term f (root j)) ->
 derives J (prefix A e (source k s)) -> site J A (fixp e) (pass e) (e 4) k s u -> mapped J (motive A) k e s ->
 derives J (ArithmeticUniformSweepSite.answer A (fixp e) (e 4) k s u).

Lemma at_site G A e (aligned : ArithmeticUniformSweep.aligned e) (fund : derives G (supplied (fixp e) (pass e) (e 4)))
 (access : derives G (allowed A (fixp e) (pass e))) (handle : sites G A e) : literal G A e.
Proof.
 intros k s prior bounds children kids;apply ArithmeticUniformSweepInduction.build;intros J f more u req.
 rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,
   ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in req|-*.
 pose proof (more _ prior) as ih;unfold prefix in ih;rewrite before_rename,ArithmeticRankedOccurrenceInduction.property_rename,ArithmeticRankStampShiftFrame.source_rename in ih.
 eapply (handle J f (ren f e) k (ren f s) u more ltac:(reflexivity) ih);[constructor|exact (ArithmeticUniformSweep.mapped_up _ _ _ _ _ _ _ more kids)].
 - pose proof (more _ fund) as h;rewrite ArithmeticUniformSweepSite.supplied_ren in h;exact h.
 - pose proof (more _ access) as h;rewrite ArithmeticUniformSweepSite.allowed_ren in h;exact h.
 - exact (ArithmeticUniformSweep.data_up _ _ _ _ _ _ more (ArithmeticUniformSweep.data_in G e k s aligned children)).
 - destruct k as [[]|[]|[]];exact (more _ bounds).
 - exact (and_left _ _ _ req).
 - exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ req))).
 - exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ req))).
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ req))).
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ req))).
Qed.

Theorem tracked_step G A p q d n t l g h u (handle : sites G A (conf p q d))
 (fund : derives G (supplied p q d)) (access : derives G (allowed A p q))
 (tracked : derives G (ArithmeticUniformSweepWitness.tracked A p (Succ d) n t l g h))
 (scope : derives G (ArithmeticUniformSweepInduction.scope p n t)) (actual : derives G (ArithmeticParallelPassObservation.obs q n t u)) :
 derives G (ArithmeticUniformSweepWitness.output A p d n t l g h u).
Proof.
 pose (e := conf p q d);rewrite <-(ArithmeticUniformSweepWitness.output_ext A (fixp e) p d n t l g h u (ArithmeticUniformSweep.fixed_slot p q d)).
 eapply (run G A e (Succ d) n t l g h u).
 - exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ fund))).
 - intros J f chart more same;eapply (literal_same J A (ren f e) chart);[intro j;symmetry;apply same|].
   apply at_site.
   + apply ArithmeticUniformSweep.align_ren,ArithmeticUniformSweep.configured.
   + pose proof (more _ fund) as money;rewrite ArithmeticUniformSweepSite.supplied_ren in money;exact money.
   + pose proof (more _ access) as ok;rewrite ArithmeticUniformSweepSite.allowed_ren in ok;unfold allowed in ok|-*.
     eapply eq_rect;[exact ok|];apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|j]]]]]]]];try reflexivity.
     unfold ArithmeticUniformSweepSite.settings,ren,fixp,e,conf;cbn;rewrite Nat.sub_0_r;reflexivity.
   + intros K a config k s y next coords ih view kids.
     apply (handle K (fun j=>a(f j)) config k s y (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more next));[|exact ih|exact view|exact kids].
     intro j;rewrite coords;apply rename_term_comp.
 - exact (and_left _ _ _ (and_left _ _ _ tracked)).
 - apply and_intro;[apply eq_reflexivity|apply and_intro;[rewrite (ArithmeticUniformSweepWitness.tracked_ext A (fixp e) p _ _ _ _ _ _
     (ArithmeticUniformSweep.fixed_slot p q d));exact tracked|exact (and_intro _ _ _ scope actual)]].
Qed.
Lemma sites_later G A e J f u (more : ext G J f) (eq0 : forall j, u j = rename_term f (e j)) (handle : sites G A e) : sites J A u.
Proof.
 intros K a config k s y next coords ih view kids.
 apply (handle K (fun j=>a(f j)) config k s y (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more next));[|exact ih|exact view|exact kids].
 intro j;rewrite coords,eq0;apply rename_term_comp.
Qed.

Local Abbreviation line := ArithmeticDevelopedHistoryClock.line.
Local Abbreviation live := ArithmeticUniformHistoryStamp.live.
Local Abbreviation rn := rename_term.
Definition constructors G A p q limit := forall J f d,ext G J f -> derives J (Le (Succ d) (rn f limit)) ->
 derives J (line A (ren f p) (rn f (q 0)) (rn f (q 5)) d) -> sites J A (conf (ren f p) (ren f q) d).

Theorem histories G A p q limit d (fund : derives G (supplied p q limit)) (permit : derives G (allowed A p q))
 (handle : constructors G A p q limit) (within : derives G (Le d limit)) : derives G (line A p (q 0) (q 5) d).
Proof.
 eapply (ArithmeticDevelopedHistoryClock.run G A p q limit d);[|exact within].
 intros J f age n x y g more time previous marked edge.
 pose proof (more _ fund) as money;rewrite ArithmeticUniformSweepSite.supplied_ren in money.
 assert (cash : derives J (supplied (ren f p) (ren f q) age)).
 { apply and_intro;[exact (and_left _ _ _ money)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ money))|apply and_intro]].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact time|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ money)))].
   - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ money))). }
 pose proof (more _ permit) as ok;rewrite ArithmeticUniformSweepSite.allowed_ren in ok.
 eapply (ArithmeticUniformHistoryStamp.open_live _ _ _ _ _ _ _ _ marked);intros K a l h next input.
 rewrite ArithmeticUniformHistoryStamp.live_ren.
 pose proof (next _ cash) as money2;rewrite ArithmeticUniformSweepSite.supplied_ren in money2.
 pose proof (next _ ok) as ok2;rewrite ArithmeticUniformSweepSite.allowed_ren in ok2.
 pose proof (next _ edge) as step;rewrite ArithmeticParallelPassObservation.actual_rename in step.
 pose proof (next _ (and_left _ _ _ marked)) as scope;unfold ArithmeticUniformSweepInduction.scope in scope;rewrite ArithmeticCheckerFacts.fact_rename in scope.
 pose (ob := or_right _ _ _ step : derives K (ArithmeticParallelPassObservation.obs (ren a (ren f q)) (rn a n) (rn a x) (rn a y))).
 eapply ArithmeticUniformHistoryStamp.from_output;[exact (ArithmeticUniformSweepSite.destination _ _ _ _ _ _ _ money2 scope ob)|].
 eapply tracked_step;[|exact money2|exact ok2|exact input|exact scope|exact ob].
 eapply sites_later;[exact next|apply ArithmeticDevelopedClockedSweep.config_ren|exact (handle J f age more time previous)].
Qed.
End ArithmeticDevelopedSweepPredecessor.
Print Assumptions ArithmeticDevelopedSweepPredecessor.at_entry.
Print Assumptions ArithmeticDevelopedSweepPredecessor.run.
Print Assumptions ArithmeticDevelopedSweepPredecessor.tracked_step.
Print Assumptions ArithmeticDevelopedSweepPredecessor.histories.
