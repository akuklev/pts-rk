(** Bounded induction on the remaining sweeps of the original tape. At
    a literal lambda, the constructor proof receives the predecessor
    statement for every source location and the actual head purchase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourcePremiseInduction ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps
 ArithmeticTypedModelSyntax ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierStages ArithmeticDevelopedClassifierDescent ArithmeticDevelopedClassifierLaunch
 ArithmeticDevelopedClassifierSource ArithmeticDevelopedCompactPackage ArithmeticDevelopedTerminalRow ArithmeticDevelopedQueryInclusion
 ArithmeticRankedOccurrenceInduction ArithmeticFusedSelectedOperandLookup ArithmeticBinaryConstructors.
Module ArithmeticDevelopedClassifierStageInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticProjectedSweepWindow.ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ea := ArithmeticSourcePremiseInduction.acted. Local Abbreviation act := ArithmeticParallelPassBounds.acted.
Local Abbreviation width := ArithmeticDevelopedClassifierDescent.width. Local Abbreviation stages := ArithmeticDevelopedClassifierStages.stages.
Local Abbreviation covers := ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready. Local Abbreviation model := ArithmeticCheckerFacts.model.
Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject. Local Abbreviation original := ArithmeticDevelopedClassifierRow.source.
Local Abbreviation line := ArithmeticDevelopedClassifierRow.line. Local Abbreviation terminal := ArithmeticDevelopedTerminalRow.terminal.
Local Abbreviation seed_queries := ArithmeticFusedSelectedOperandLookup.motive.
Local Opaque iterate.

Definition previous e extra K v pass rem := stages (width (e 3) v extra) (e 3) (e 5) (e 6) K v (pass 4) rem.
Lemma previous_ren e extra K v pass rem f : rename_formula f (previous e extra K v pass rem) =
 previous (ea f e) (rn f extra) (rm f K) (rn f v) (act f pass) (rn f rem).
Proof. unfold previous;rewrite ArithmeticDevelopedClassifierDescent.stages_ren,ArithmeticDevelopedClassifierDescent.width_ren;reflexivity. Qed.
Lemma funded G v K (room : derives G (radius v K)) : derives G (ArithmeticDevelopedCompactPackage.funded v K).
Proof.
 pose (within := height_monotone 850 3413 ltac:(apply Nat.leb_le;vm_compute;reflexivity) G v).
 apply and_intro;[eapply transitive;[exact within|exact (and_left _ _ _ room)]|eapply transitive;[exact within|exact (and_right _ _ _ room)]].
Qed.

Record account G e mid rem v extra K pass rawTable := Account {
 window : paid G e mid (Succ rem) v;
 source_model : derives G (conditions (at_model mid));
 source_fits : derives G (covers (at_model mid) (source mid));
 raw_model : derives G (model (iterate 153 (source mid)) rawTable (Succ (iterate 153 (source mid))));
 dest_model : derives G (conditions K);
 reserve : derives G (radius v K);
 passes : derives G (ready (end_value v) pass);
 earlier : derives G (previous e extra K v pass rem)
}.
Arguments window {_ _ _ _ _ _ _ _ _} _. Arguments source_model {_ _ _ _ _ _ _ _ _} _.
Arguments source_fits {_ _ _ _ _ _ _ _ _} _. Arguments raw_model {_ _ _ _ _ _ _ _ _} _.
Arguments dest_model {_ _ _ _ _ _ _ _ _} _. Arguments reserve {_ _ _ _ _ _ _ _ _} _.
Arguments passes {_ _ _ _ _ _ _ _ _} _. Arguments earlier {_ _ _ _ _ _ _ _ _} _.
Lemma later G e mid rem v extra K pass rawTable J f (more : mv G J f) (a : account G e mid rem v extra K pass rawTable) :
 account J (ea f e) (moved f mid) (rn f rem) (rn f v) (rn f extra) (rm f K) (act f pass) (rn f rawTable).
Proof.
 destruct a as [w m size raws k money tb prior];constructor.
 - exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 - pose proof (more _ m) as h;rewrite conditions_rename,at_model_rename in h;exact h.
 - pose proof (more _ size) as h;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,at_model_rename,ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
 - pose proof (more _ raws) as h;rewrite ArithmeticCheckerFacts.model_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
 - lift more k conditions_rename.
 - lift more money ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - pose proof (more _ tb) as h;rewrite ArithmeticParallelPassBounds.ready_rename in h;unfold end_value in h;rewrite iterate_rename in h;exact h.
 - lift more prior previous_ren.
Qed.

Definition heads_for keep_source R := forall G e mid rem v extra K pass rawTable n D z A C ca i cb raw L body,
 account G e mid rem v extra K pass rawTable -> derives G (Le i (Succ rem)) ->
 derives G (subject (at_model mid) n D z A C ca i cb) -> derives G (original K (source mid) rawTable n z C raw) ->
 derives G (Eq z (binary TLam L body)) ->
 ArithmeticDevelopedClassifierLaunch.head_clock keep_source G (at_model mid) R v pass n D z A C cb raw i.
Definition heads := heads_for false.

Section Positive.
Context (keep_source:bool) (R : ArithmeticRankedOccurrenceInduction.motive) (included : ArithmeticDevelopedQueryInclusion.included seed_queries R)
 (at_lambda : heads_for keep_source R).
Local Lemma at_input G e mid rem v extra K pass rawTable n D z A C ca i cb raw
 (env : account G e mid rem v extra K pass rawTable) (time : derives G (Le i (Succ rem)))
 (input : derives G (subject (at_model mid) n D z A C ca i cb)) (src : derives G (original K (source mid) rawTable n z C raw)) :
 derives G (terminal K (end_value v) (pass 4) n raw i).
Proof.
 eapply (ArithmeticDevelopedClassifierLaunch.at_model_input_with keep_source R included G (at_model mid) K e mid (Succ rem) v rawTable pass n D z A C ca i cb raw
     (source_model env) (dest_model env) (funded _ _ _ (reserve env)) (window env) time (passes env) (raw_model env) input src).
 intros J f L body more lit;rewrite at_model_rename.
 eapply (at_lambda J (ea f e) (moved f mid) (rn f rem) (rn f v) (rn f extra) (rm f K) (act f pass) (rn f rawTable)
    (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f ca) (rn f i) (rn f cb) (rn f raw) L body
    (later _ _ _ _ _ _ _ _ _ _ _ more env) (more _ time));[| |exact lit].
 - pose proof (more _ input) as h;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in h;exact h.
 - pose proof (more _ src) as h;rewrite ArithmeticDevelopedClassifierSource.source_ren,ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
Qed.
Local Lemma at_grade G e mid rem v extra K pass rawTable i (env : account G e mid rem v extra K pass rawTable)
 (time : derives G (Le i (Succ rem))) : derives G (line (at_model mid) K (source mid) rawTable (end_value v) (pass 4) i).
Proof.
 apply ArithmeticDevelopedClassifierRow.introduce;intros J f n D z A C ca cb raw more input src.
 rewrite at_model_rename in input;rewrite ArithmeticProjectedNormalSweeps.source_ren in src.
 unfold end_value;rewrite iterate_rename.
 exact (at_input J _ (moved f mid) (rn f rem) (rn f v) (rn f extra) (rm f K) (act f pass) (rn f rawTable)
   n D z A C ca (rn f i) cb raw (later _ _ _ _ _ _ _ _ _ _ _ more env) (more _ time) input src).
Qed.
Theorem successor_with G e rem v extra K pass (tower : derives G (supplied e)) (mk : derives G (conditions K))
 (money : derives G (radius v K)) (tables : derives G (ready (end_value v) pass))
 (prior : derives G (previous e extra K v pass rem)) : derives G (previous e extra K v pass (Succ rem)).
Proof.
 apply ArithmeticDevelopedClassifierStages.introduce;intros J f a more active.
 pose (sz := and_right _ _ _ (and_right _ _ _ active)).
 pose proof (more _ tower) as tape;rewrite supplied_rename in tape.
 pose (win0 := ArithmeticDevelopedClassifierStages.window J (ea f e) (rn f v) (Succ (rn f rem)) a tape active).
 eapply (at_grade J (ea f e) (ArithmeticDevelopedClassifierStages.location_of a) (rn f rem) (rn f v)
   (rn f extra) (rm f K) (act f pass) (a 7) (a 8));[constructor|].
 - exact win0.
 - apply ArithmeticTypedModelSyntax.ready;exact (and_left _ _ _ active).
 - exact (and_left _ _ _ sz).
 - exact (and_left _ _ _ (and_right _ _ _ active)).
 - lift more mk conditions_rename.
 - lift more money ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold end_value in tb;rewrite iterate_rename in tb;exact tb.
 - lift more prior previous_ren.
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sz)))).
Qed.
Theorem run_with G e len v extra K pass (tower : derives G (supplied e)) (mk : derives G (conditions K))
 (money : derives G (radius v K)) (tables : derives G (ready (end_value v) pass)) :
 derives G (previous e extra K v pass len).
Proof.
 pose (W := width (e 3) v extra).
 pose (prop := ArithmeticDevelopedClassifierStages.property W (e 3) (e 5) (e 6) K v (pass 4)).
 assert (all_rows : derives G (All prop)).
 { apply induct.
   - apply ArithmeticDevelopedClassifierStages.stages_bounded.
   - unfold prop;rewrite ArithmeticDevelopedClassifierStages.inst_stages.
     exact (ArithmeticDevelopedClassifierStages.low G W e K v pass Zero tower mk (funded _ _ _ money) tables (zero _ _)).
   - apply all_intro,imp_intro.
     pose (J := prop :: map shift_formula G). pose (more := ArithmeticSourceModelWitnesses.under_binder G prop).
     pose proof (more _ tower) as tape;rewrite supplied_rename in tape.
     pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold end_value in tb;rewrite iterate_rename in tb.
     assert (old : derives J (previous (ea S e) (rn S extra) (rm S K) (rn S v) (act S pass) (Var 0))).
     { unfold previous;change (ea S e 3) with (rn S (e 3));rewrite <-ArithmeticDevelopedClassifierDescent.width_ren.
       exact (here (map shift_formula G) prop). }
     pose (step := successor_with J (ea S e) (Var 0) (rn S v) (rn S extra) (rm S K) (act S pass) tape
        ltac:(lift more mk conditions_rename) ltac:(lift more money ArithmeticFusedPathDeclarationSquarePrice.radius_ren) tb old).
     unfold prop,ArithmeticDevelopedClassifierStages.property;rewrite ArithmeticDevelopedClassifierStages.stages_sub,!next_shift.
     assert (models : subst_parameters next_subst (rm S K) = rm S K).
     { unfold subst_parameters,rm;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. }
     rewrite models;unfold W,shift_term at 1;rewrite ArithmeticDevelopedClassifierDescent.width_ren;exact step. }
 pose proof (all_elim G prop len all_rows) as one;unfold prop in one;rewrite ArithmeticDevelopedClassifierStages.inst_stages in one;exact one.
Qed.
End Positive.
Definition successor := successor_with false.
Definition run := run_with false.
End ArithmeticDevelopedClassifierStageInduction.
Print Assumptions ArithmeticDevelopedClassifierStageInduction.successor.
Print Assumptions ArithmeticDevelopedClassifierStageInduction.run.
