(** A classifier at a smaller sweep length may have new typing and raw
    tables. Quantify their actual codes along with the source digit and
    the requested grade. The tower and the destination checker are fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticClauseFormula ArithmeticGroundHornSyntax
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticParallelRoundResources
 ArithmeticProjectedSweepWindow ArithmeticTypedSourceLocalSweeps ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedClassifierRow
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticParallelPassObservation ArithmeticWorkerConstructionModelActions ArithmeticDevelopedClassifierOne ArithmeticDevelopedCompactPackage ArithmeticParallelPassBounds
 ArithmeticSourcePremiseInduction.
Module ArithmeticDevelopedClassifierStages.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticProjectedSweepWindow.ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn := rename_term. Local Abbreviation st := subst_term. Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren. Local Abbreviation ss := ArithmeticParallelPassObservation.sub.
Local Abbreviation adv := ArithmeticTowerFixedIteration.advance. Local Abbreviation digitF := ArithmeticBoundedDigits.digitF.
Local Abbreviation raw_model := ArithmeticCheckerFacts.model. Local Abbreviation line := ArithmeticDevelopedClassifierRow.line.
Local Abbreviation covers := ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation point := ArithmeticTypedModelSyntax.point.
Local Opaque iterate.

Definition location_of (a : nat -> term) := Location (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6).
Definition allowed h b tape v len (a : nat -> term) :=
 let mid := location_of a in let B := source mid in let U := iterate 153 B in
 And (point (a 2) (a 3) (a 4) (a 5) (a 6))
 (And (raw_model U (a 7) (Succ U))
 (And (covers (at_model mid) B)
 (And (Le (end_at mid len) h)
 (And (digitF tape b (start_at mid) (start_value mid))
 (And (digitF tape b (end_at mid len) (end_value v)) (Le (a 8) len)))))).
Definition entry h b tape K v Q len a :=
 Imp (allowed h b tape v len a)
     (line (at_model (location_of a)) K (source (location_of a)) (a 7) (end_value v) Q (a 8)).
Definition stages width h b tape K v Q len := ArithmeticBoundedQuantifierBlocks.alls 9 width
 (entry (up 9 h) (up 9 b) (up 9 tape) (up_parameters 9 K) (up 9 v) (up 9 Q) (up 9 len) Var).
Definition property width h b tape K v Q := stages (shift_term width) (shift_term h) (shift_term b) (shift_term tape)
 (rename_parameters S K) (shift_term v) (shift_term Q) (Var 0).
Lemma stages_bounded width h b tape K v Q len : bounded (stages width h b tape K v Q len).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[|apply ArithmeticDevelopedClassifierRow.line_bounded].
 unfold allowed,covers;repeat first [apply ArithmeticTypedModelSyntax.point_bounded|apply ArithmeticHornModelSubstitution.original_model_bounded|
 apply ArithmeticBoundedDigits.digit_bounded|apply bounded_le|apply bounded_and].
Qed.

Lemma entry_sub h b tape K v Q len a f : subst_formula f (entry h b tape K v Q len a) =
 entry (st f h) (st f b) (st f tape) (subst_parameters f K) (st f v) (st f Q) (st f len) (ss f a).
Proof.
 unfold entry,allowed,covers;cbn [subst_formula].
 rewrite ArithmeticDevelopedClassifierRow.line_sub,ArithmeticTypedModelSyntax.point_subst,ArithmeticHornModelSubstitution.original_model_subst,
 !ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold at_model,source,end_at,start_at,start_value,end_value,ArithmeticTypedSourceLocalSweeps.final,ArithmeticParallelRoundResources.last.
 cbn [location_of index digit seed raw normal worker entry_bound syntax_bound normal_bound ArithmeticSourceLocations.entry ArithmeticTypedModelSyntax.instance].
 rewrite ArithmeticTypedModelSyntax.instance_subst,!ArithmeticTowerFixedIteration.advance_subst,!iterate_subst.
 cbn [subst_term];rewrite !ArithmeticTowerFixedIteration.advance_subst,!ArithmeticTypedModelSyntax.normal_limit_subst,
 !ArithmeticTypedModelSyntax.syntax_limit_subst,!iterate_subst;reflexivity.
Qed.
Lemma entry_ext h b tape K v Q len a c (same : forall j, j<9 -> a j=c j) :
 entry h b tape K v Q len a = entry h b tape K v Q len c.
Proof. unfold entry,allowed,location_of;repeat rewrite same by lia;reflexivity. Qed.
Lemma stages_sub width h b tape K v Q len f : subst_formula f (stages width h b tape K v Q len) =
 stages (st f width) (st f h) (st f b) (st f tape) (subst_parameters f K) (st f v) (st f Q) (st f len).
Proof.
 unfold stages;rewrite ArithmeticUniversalBlocks.block_subst,entry_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply entry_ext;intros j hj;apply ArithmeticGroundHornSyntax.lifts_before;exact hj.
Qed.
Lemma inst_stages width h b tape K v Q len : inst len (property width h b tape K v Q) = stages width h b tape K v Q len.
Proof. unfold inst,property;rewrite stages_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.

Lemma use_stage G width h b tape K v Q len a
 (fits : forall j, j<9 -> derives G (Le (a j) width))
 (ready : derives G (allowed h b tape v len a)) (rows : derives G (stages width h b tape K v Q len)) :
 derives G (line (at_model (location_of a)) K (source (location_of a)) (a 7) (end_value v) Q (a 8)).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 9 G _ _ a fits rows) as one.
 rewrite entry_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in one.
 rewrite (entry_ext _ _ _ _ _ _ _ _ a ltac:(intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj)) in one.
 exact (imp_elim _ _ _ one ready).
Qed.
Lemma introduce G width h b tape K v Q len
 (use : forall J f a, ArithmeticSourceModelWitnesses.extends G J f ->
  derives J (allowed (rn f h) (rn f b) (rn f tape) (rn f v) (rn f len) a) ->
  derives J (line (at_model (location_of a)) (rename_parameters f K) (source (location_of a)) (a 7) (end_value (rn f v)) (rn f Q) (a 8))) :
 derives G (stages width h b tape K v Q len).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (use _ (fun j=>9+j) Var);[intros F pf;apply under,ArithmeticBoundedQuantifierBlocks.push;exact pf|apply here].
Qed.

Definition window G e v len a (tower : derives G (supplied e))
 (active : derives G (allowed (e 3) (e 5) (e 6) v len a)) : paid G e (location_of a) len v.
Proof.
 pose (sizes := and_right _ _ _ (and_right _ _ _ active)).
 pose (room := and_right _ _ _ sizes). pose (ends := and_right _ _ _ room).
 constructor;[exact tower|exact (and_left _ _ _ room)|exact (and_left _ _ _ ends)|
  exact (and_left _ _ _ (and_right _ _ _ ends))|apply charge|exact (and_right _ _ _ (and_left _ _ _ sizes))].
Qed.

Theorem low G width e K v pass len (tower : derives G (supplied e))
 (mk : derives G (conditions K)) (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (tb : derives G (ArithmeticParallelPassBounds.ready (end_value v) pass)) (short : derives G (Le len (Succ Zero))) :
 derives G (stages width (e 3) (e 5) (e 6) K v (pass 4) len).
Proof.
 apply introduce;intros J f a more active.
 pose (m := ArithmeticTypedModelSyntax.ready J _ _ _ _ _ (and_left _ _ _ active)).
 pose (raws := and_left _ _ _ (and_right _ _ _ active)).
 pose (time := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ active)))))).
 pose proof (more _ tower) as supplied1;rewrite supplied_rename in supplied1.
 pose proof (more _ mk) as k1;rewrite conditions_rename in k1.
 pose proof (more _ cash) as cash1;rewrite ArithmeticDevelopedCompactPackage.funded_ren in cash1.
 pose proof (more _ tb) as tables;rewrite ArithmeticParallelPassBounds.ready_rename in tables.
 unfold end_value in tables;rewrite iterate_rename in tables.
 exact (ArithmeticDevelopedClassifierOne.low J (at_model (location_of a)) (rename_parameters f K) _ (location_of a)
   (rn f len) (rn f v) (a 7) (ArithmeticParallelPassBounds.acted f pass) (a 8) (window J _ _ _ a supplied1 active)
   time (transitive _ _ _ _ time (more _ short)) m k1 cash1 raws tables).
Qed.
End ArithmeticDevelopedClassifierStages.
Print Assumptions ArithmeticDevelopedClassifierStages.stages_bounded.
Print Assumptions ArithmeticDevelopedClassifierStages.use_stage.
Print Assumptions ArithmeticDevelopedClassifierStages.low.
