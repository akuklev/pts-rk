(** The classifier requested at a copied beta ranges over eight visible fields.
    M records its original typing. R checks substitutions at the fixed raw
    bound, and K checks scope and the normal endpoint in the paid window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticContextInsertionSyntax ArithmeticSubstitutionModelRecovery ArithmeticSourceModelWitnesses
 ArithmeticSourceLocations ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticDevelopedTerminalBase
 ArithmeticRankStampNodes ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroSelection ArithmeticFusedRetainedCalleeFormation
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticDevelopedSweepPriceQuery ArithmeticFusedZeroHead
 ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticTypedVariable ArithmeticPairDeductions ArithmeticCallBounds ArithmeticProjectedBinderWeakening
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticTermTowerBounds
 ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticDevelopedCompactPackage ArithmeticDevelopedProjectedHistory
 ArithmeticProjectedSweepWindow ArithmeticParallelPassObservation ArithmeticDevelopedTerminalRow ArithmeticSourceBinderOffsets.
Module ArithmeticDevelopedClassifierRow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation rn := rename_term. Local Abbreviation st := subst_term.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren. Local Abbreviation ss := ArithmeticParallelPassObservation.sub.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation scoped K n t := (fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;t]).
Local Abbreviation sub_at R B z C raw := (fact R (Succ (iterate 153 B)) Substitute [Zero;z;C;raw]).
Local Abbreviation terminal := ArithmeticDevelopedTerminalRow.terminal.
Local Abbreviation before := ArithmeticInductionSyntax.before.
Local Opaque iterate.

Definition subject M n D z A C ca i cb :=
 And (ArithmeticSourceBinderOffsets.input M n D z A ca i)
     (ArithmeticSelectedCodomainLeaves.sorted M (Succ n) (binary GExtend D A) C cb).
Lemma subject_ren M n D z A C ca i cb f : rename_formula f (subject M n D z A C ca i cb) =
 subject (rename_parameters f M) (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f ca) (rn f i) (rn f cb).
Proof. unfold subject;cbn [rename_formula];rewrite ArithmeticSourceBinderOffsets.input_ren,ArithmeticOuterCodomainVariable.sorted_ren,
 ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition source K B R n z C raw :=
 And (Le n B) (And (scoped K n z) (And (scoped K n raw) (sub_at R B z C raw))).
Definition point M K B R V Q i (s : nat -> term) :=
 Imp (subject M (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) i (s 6))
 (Imp (source K B R (s 0) (s 2) (s 4) (s 7))
      (terminal K V Q (s 0) (s 7) i)).
Definition width M B := ArithmeticFusedZeroSelection.sum [normal_bound M; syntax_bound M; iterate 153 B].
Definition line M K B R V Q i := ArithmeticBoundedQuantifierBlocks.alls 8 (width M B)
 (point (up_parameters 8 M) (up_parameters 8 K) (up 8 B) (up 8 R) (up 8 V) (up 8 Q) (up 8 i) Var).
Definition property M K B R V Q := line (rename_parameters S M) (rename_parameters S K)
 (shift_term B) (shift_term R) (shift_term V) (shift_term Q) (Var 0).

Lemma point_bounded M K B R V Q i s : bounded (point M K B R V Q i s).
Proof.
 unfold point,source,subject,ArithmeticSourceBinderOffsets.input,ArithmeticSelectedCodomainLeaves.sorted,ArithmeticProjectedBinderWeakening.typed.
 repeat first [apply ArithmeticDevelopedTerminalRow.terminal_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_le|apply bounded_imp|apply bounded_and].
Qed.
Lemma line_bounded M K B R V Q i : bounded (line M K B R V Q i).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,point_bounded. Qed.
Lemma point_ren M K B R V Q i s f : rename_formula f (point M K B R V Q i s) =
 point (rename_parameters f M) (rename_parameters f K) (rn f B) (rn f R) (rn f V) (rn f Q) (rn f i) (rr f s).
Proof.
 unfold point,source; cbn [rename_formula].
 rewrite subject_ren,!fact_rename,ArithmeticDevelopedTerminalRow.terminal_ren.
 cbn [rename_term]; rewrite iterate_rename; reflexivity.
Qed.
Lemma point_sub M K B R V Q i s f : subst_formula f (point M K B R V Q i s) =
 point (subst_parameters f M) (subst_parameters f K) (st f B) (st f R) (st f V) (st f Q) (st f i) (ss f s).
Proof.
 unfold point,subject,source,ArithmeticSourceBinderOffsets.input,ArithmeticProjectedBinderWeakening.typed,ArithmeticSelectedCodomainLeaves.sorted.
 cbn [subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticHereditaryNormalSyntax.normal_subst,
 !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst,!fact_subst,ArithmeticDevelopedTerminalRow.terminal_sub.
 cbn [subst_term]; rewrite iterate_subst; reflexivity.
Qed.
Lemma point_ext M K B R V Q i s t (same : forall j, j<8 -> s j=t j) :
 point M K B R V Q i s = point M K B R V Q i t.
Proof. unfold point; repeat rewrite same by lia; reflexivity. Qed.
Lemma line_sub M K B R V Q i f : subst_formula f (line M K B R V Q i) =
 line (subst_parameters f M) (subst_parameters f K) (st f B) (st f R) (st f V) (st f Q) (st f i).
Proof.
 unfold line,width,ArithmeticFusedZeroSelection.sum; rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up; cbn [fold_right subst_term]; rewrite iterate_subst.
 f_equal;apply point_ext;intros j hj;apply ArithmeticGroundHornSyntax.lifts_before;exact hj.
Qed.
Lemma line_ren M K B R V Q i f : rename_formula f (line M K B R V Q i) =
 line (rename_parameters f M) (rename_parameters f K) (rn f B) (rn f R) (rn f V) (rn f Q) (rn f i).
Proof.
 unfold line,width,ArithmeticFusedZeroSelection.sum; rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename; cbn [fold_right rename_term]; rewrite iterate_rename.
 f_equal;apply point_ext;intros j hj;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hj.
Qed.
Lemma prop_inst M K B R V Q i : inst i (property M K B R V Q) = line M K B R V Q i.
Proof. unfold inst,property; rewrite line_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.

Definition coordinates (n D z A C ca cb raw : term) (k : nat) :=
 match k with 0=>n | 1=>D | 2=>z | 3=>A | 4=>C | 5=>ca | 6=>cb | _=>raw end.

Lemma introduce G M K B R V Q i
 (rows : forall J f n D z A C ca cb raw, ArithmeticSourceModelWitnesses.extends G J f ->
   derives J (subject (rename_parameters f M) n D z A C ca (rn f i) cb) ->
   derives J (source (rename_parameters f K) (rn f B) (rn f R) n z C raw) ->
   derives J (terminal (rename_parameters f K) (rn f V) (rn f Q) n raw (rn f i))) :
 derives G (line M K B R V Q i).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (rows _ (fun j => 8+j) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7));
 [intros F pf;apply under,under,ArithmeticBoundedQuantifierBlocks.push;exact pf|apply under,here|apply here].
Qed.

Lemma at_grade G M K B R V Q n D z A C ca i cb raw
 (row : derives G (line M K B R V Q i)) (arg : derives G (subject M n D z A C ca i cb))
 (original : derives G (source K B R n z C raw)) : derives G (terminal K V Q n raw i).
Proof.
 pose (s := coordinates n D z A C ca cb raw).
 pose (arg0 := and_left _ _ _ arg). pose (sorted := and_right _ _ _ arg).
 pose (vis := fun k => ArithmeticRankStampNodes.visible G M n D z A k (and_left _ _ _ (and_left _ _ _ arg0))).
 pose (domain := and_right _ _ _ (and_right _ _ _ arg0)).
 pose (ca_fit := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [ca;i] 0 domain)).
 assert (cb_fit : derives G (Le cb (normal_bound M))).
 { eapply transitive;[|exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 (and_left _ _ _ sorted))].
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 pose (raw_value := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ original))).
 pose (sub := fun k => ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [Zero;z;C;raw] k raw_value)).
 assert (fits : forall k, k<8 -> derives G (Le (s k) (width M B))).
 { intros k hk;unfold s,coordinates,width;do 8 (destruct k as [|k]; [first [
    solve [eapply transitive; [first [exact (vis 0)|exact (vis 1)|exact (vis 2)|exact (vis 3)|
          exact (sub 2)|exact (sub 3)|exact ca_fit|exact cb_fit]|
          ArithmeticFusedZeroSelection.pick]]]|]);lia. }
 pose proof (ArithmeticUniversalBlocks.assigned 8 G _ _ s fits row) as at0.
 rewrite point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in at0.
 rewrite (point_ext _ _ _ _ _ _ _ _ s ltac:(intros k hk;apply ArithmeticLocalAssignments.assign_before;exact hk)) in at0.
 exact (imp_elim _ _ _ (imp_elim _ _ _ at0 arg) original).
Qed.

Lemma source_at G K e mid len v R n z C raw (B := src mid)
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v)
 (mk : derives G (conditions K)) (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (table : derives G (model (iterate 153 B) R (Succ (iterate 153 B))))
 (depth : derives G (Le n B)) (sz : ArithmeticProjectedRawInput.scoped G n z)
 (orig : ArithmeticProjectedRawInput.value G B n Zero z C raw) : derives G (source K B R n z C raw).
Proof.
 pose (op := ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ orig).
 pose (end_bound := ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window).
 assert (small : derives G (Le (iterate 153 B) (dst v))).
 { eapply transitive; [|exact end_bound]. unfold B,src,ArithmeticProjectedSweepWindow.start_value.
   rewrite <-iterate_add;apply height_monotone;lia. }
 assert (room : derives G (Le (ArithmeticSubstitutionModelRecovery.syntax_limit (dst v)) (syntax_bound K))).
 { eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|].
   unfold dst;rewrite <-iterate_add;eapply transitive;[apply (height_monotone _ 850);lia|exact (and_left _ _ _ cash)]. }
 pose (scope_at := ArithmeticProjectedRawInput.small G (syntax_bound K) (syntax_table K) n).
 assert (nb : derives G (Le n (Succ (dst v)))).
 { apply successor_right;eapply transitive;[exact depth|eapply transitive;[apply increasing|exact small]]. }
 apply and_intro; [exact depth|apply and_intro; [|apply and_intro]].
 - apply (scope_at z (dst v) (original_model _ _ mk) sz nb); [|exact room].
   apply successor_right;eapply transitive;[exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [Zero;z;C;raw] 1 op))|exact small].
 - apply (scope_at raw (dst v) (original_model _ _ mk) (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ orig) nb); [|exact room].
   apply successor_right;eapply transitive;[exact (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ orig)|exact small].
 - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (reflexive _ _) (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ orig) table op).
Qed.

Lemma value_at G K B R n z C raw (mk : derives G (conditions K))
 (table : derives G (model (iterate 153 B) R (Succ (iterate 153 B))))
 (origin : derives G (source K B R n z C raw)) : ArithmeticProjectedRawInput.value G B n Zero z C raw.
Proof.
 pose (op := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ origin))).
 apply (ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R table op).
 - exists (syntax_bound K),(syntax_table K);split;[exact (original_model _ _ mk)|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin)))].
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [Zero;z;C;raw] 3 op)).
Qed.

Theorem base G M K e mid len v R pass (window : ArithmeticProjectedSweepWindow.paid G e mid len v)
 (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (passes : derives G (ArithmeticParallelPassBounds.ready (dst v) pass)) :
 derives G (line M K (src mid) R (dst v) (pass 4) Zero).
Proof.
 apply introduce;intros J f n D z A C ca cb raw more arg orig.
 pose proof (more _ mm) as m1;rewrite conditions_rename in m1.
 pose proof (more _ mk) as k1;rewrite conditions_rename in k1.
 pose proof (more _ cash) as fund;rewrite ArithmeticDevelopedCompactPackage.funded_ren in fund.
 pose proof (more _ table) as modelR;rewrite model_rename,iterate_rename in modelR.
 pose proof (more _ passes) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb.
 pose (value := value_at _ _ _ _ _ _ _ _ k1 modelR orig).
 pose (input := and_left _ _ _ arg). pose (cod := and_right _ _ _ (and_right _ _ _ arg)).
 pose (depth := and_left _ _ _ orig).
 rewrite ArithmeticProjectedNormalSweeps.source_ren in depth,value.
 unfold dst in tb|-*;rewrite iterate_rename in tb|-*.
 exact (ArithmeticDevelopedTerminalBase.base J (rename_parameters f K) (rename_parameters f M) _
   (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v) (ArithmeticParallelPassBounds.acted f pass)
   n z C raw Zero (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window) (zero _ _)
   tb depth value k1 fund m1 D A ca input cod (eq_reflexivity _ _)).
Qed.

Theorem classifier G M K e mid len v R Q n D z A t C ca i cb j raw
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (depth : derives G (Le n (src mid))) (scope : ArithmeticProjectedRawInput.scoped G n z)
 (value : ArithmeticProjectedRawInput.value G (src mid) n Zero z C raw)
 (form : derives G (ArithmeticFusedRetainedCalleeFormation.certified M n D A t C ca i cb j))
 (operand : derives G (typed M n D z A))
 (row : derives G (line M K (src mid) R (dst v) Q i)) :
 derives G (terminal K (dst v) Q n raw i).
Proof.
 eapply (at_grade G M K (src mid) R (dst v) Q n D z A C ca i cb raw row).
 - pose (norms := ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ mm (and_left _ _ _ form)).
   pose (ranks := and_left _ _ _ (and_right _ _ _ form)).
   pose (dom := and_left _ _ _ ranks). pose (cod := and_right _ _ _ ranks).
   apply and_intro;[exact (and_intro _ _ _ operand (and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ dom) (and_left _ _ _ norms)) (and_right _ _ _ dom)))|
     exact (and_intro _ _ _ (and_left _ _ _ cod) (and_right _ _ _ norms))].
 - exact (source_at G K e mid len v R n z C raw window mk cash table depth scope value).
Qed.
End ArithmeticDevelopedClassifierRow.
Print Assumptions ArithmeticDevelopedClassifierRow.line_bounded.
Print Assumptions ArithmeticDevelopedClassifierRow.base.
Print Assumptions ArithmeticDevelopedClassifierRow.classifier.
