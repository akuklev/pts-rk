(** A raw classifier already observed at a firing may live in another
    substitution table. The original typing bounds all three inputs.
    Recompute in the paid table and identify the two outputs in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticLiftedPassAgreementEffects ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticRankStampNodes
 ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNormalSweeps ArithmeticSourceLocations
 ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds ArithmeticDevelopedCompactPackage ArithmeticDevelopedClassifierRow
 ArithmeticDevelopedTerminalRow ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation
 ArithmeticNormalizedProgram ArithmeticDevelopedPhysicalOperandJoint ArithmeticCapturedArgumentEndpoint ArithmeticLambdaWorkerProfile ArithmeticGuardedArgumentEndpoint.
Module ArithmeticDevelopedClassifierSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation moved := ArithmeticSourceLocations.moved.
Local Abbreviation source := ArithmeticDevelopedClassifierRow.source. Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation scoped := ArithmeticProjectedRawInput.scoped.
Local Opaque iterate.

Lemma copy_subject G M K n D z A C ca i cb (inc : derives G (ArithmeticTypedSourceTransfer.includes M K))
 (arg : derives G (subject M n D z A C ca i cb)) : derives G (subject K n D z A C ca i cb).
Proof.
 pose (input := and_left _ _ _ arg). pose (dom := and_right _ _ _ input).
 apply and_intro;[apply and_intro;[exact (ArithmeticDevelopedPhysicalOperandJoint.copy_typed _ _ _ _ _ _ _ inc (and_left _ _ _ input))|]|].
 - apply and_intro;[exact (ArithmeticDevelopedPhysicalOperandJoint.copy_typed _ _ _ _ _ _ _ inc (and_left _ _ _ dom))|
     exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc (and_right _ _ _ dom))].
 - exact (ArithmeticDevelopedPhysicalOperandJoint.copy_typed _ _ _ _ _ _ _ inc (and_right _ _ _ arg)).
Qed.

Lemma source_ren K B R n z C raw f : rename_formula f (source K B R n z C raw) =
 source (rm f K) (rn f B) (rn f R) (rn f n) (rn f z) (rn f C) (rn f raw).
Proof. unfold source;cbn [rename_formula];rewrite !fact_rename;cbn [rename_term];rewrite iterate_rename;reflexivity. Qed.

Lemma same_raw G K B R n z C y raw (eq : derives G (Eq y raw)) (entry : derives G (source K B R n z C y)) :
 derives G (source K B R n z C raw).
Proof.
 apply and_intro;[exact (and_left _ _ _ entry)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ entry))|]].
 pose (last := and_right _ _ _ (and_right _ _ _ entry)).
 apply and_intro; eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ last)| |exact (and_right _ _ _ last)];
 repeat first [split|exact eq|apply eq_reflexivity|exact tt].
Qed.

Lemma at_inputs G K e mid len v R n z C raw W T
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (mk : derives G (conditions K))
 (cash : derives G (funded v K)) (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (nn : derives G (Le n (src mid))) (zz : derives G (Le z (src mid))) (cc : derives G (Le C (src mid)))
 (sz : scoped G n z) (sc : scoped G (Succ n) C)
 (mw : derives G (model W T (Succ W))) (original : derives G (fact T (Succ W) Substitute [Zero;z;C;raw])) :
 derives G (source K (src mid) R n z C raw).
Proof.
 eapply (ArithmeticProjectedRawInput.at_raw G (src mid) R n Zero z C _ table sz sc (zero _ _) nn zz cc).
 intros J f y more val;rewrite source_ren,ArithmeticProjectedNormalSweeps.source_ren.
 pose proof (more _ nn) as depth;cbn [rename_formula] in depth;rewrite ArithmeticProjectedNormalSweeps.source_ren in depth.
 pose proof (more _ table) as r;rewrite model_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in r.
 pose proof (more _ original) as op;rewrite fact_rename in op.
 pose proof (ArithmeticLiftedPassAgreementEffects.raw J _ _ _ _ (rn f z) (rn f C) y (rn f raw)
       (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ val) ltac:(lift more mw model_rename)
       (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ val) op) as eq.
 rewrite ArithmeticProjectedNormalSweeps.source_ren in val.
 eapply same_raw;[exact eq|].
 exact (ArithmeticDevelopedClassifierRow.source_at J (rm f K) _ (moved f mid) (rn f len) (rn f v) (rn f R) (rn f n) (rn f z) (rn f C) y
         (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window) ltac:(lift more mk conditions_rename)
         ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren) r depth
         (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sz) val).
Qed.

Theorem from_typing G M K e mid len v R n D z A C ca i cb raw W T
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (funded v K)) (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (bound : derives G (Le (normal_bound M) (src mid))) (arg : derives G (subject M n D z A C ca i cb))
 (mw : derives G (model W T (Succ W))) (original : derives G (fact T (Succ W) Substitute [Zero;z;C;raw])) :
 derives G (source K (src mid) R n z C raw).
Proof.
 pose (endpoint := and_left _ _ _ (and_left _ _ _ arg)). pose (cod := and_right _ _ _ arg).
 pose (nz := and_right _ _ _ endpoint). pose (nc := and_right _ _ _ cod).
 pose (args := fun k => ArithmeticRankStampNodes.visible _ _ _ _ _ _ k (and_left _ _ _ endpoint)).
 pose (cc := ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 (and_left _ _ _ cod)).
 pose (model := ArithmeticTypedSourceTransfer.joint _ _ mm).
 eapply (ArithmeticProjectedNormalInputs.with_inputs G M M n z C _ model model nc nz).
 intros J f more sz sc;rewrite source_ren,ArithmeticProjectedNormalSweeps.source_ren.
 pose proof (more _ table) as selected;rewrite model_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in selected.
 pose proof (more _ bound) as price;cbn [rename_formula] in price;rewrite ArithmeticProjectedNormalSweeps.source_ren in price.
 eapply (at_inputs J (rm f K) _ (moved f mid) (rn f len) (rn f v) (rn f R) (rn f n) (rn f z) (rn f C) (rn f raw) (rn f W) (rn f T)).
 - exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 - lift more mk conditions_rename.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
 - exact selected.
 - exact (transitive _ _ _ _ (more _ (args 0)) price).
 - exact (transitive _ _ _ _ (more _ (args 2)) price).
 - exact (transitive _ _ _ _ (more _ cc) price).
 - exact sz.
 - exact sc.
 - lift more mw model_rename.
 - lift more original fact_rename.
Qed.

Theorem original G K e mid len v R n D z A C ca i cb raw W T
 (M := ArithmeticSourceLocations.at_model mid)
 (window : ArithmeticProjectedSweepWindow.paid G e mid len v) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (funded v K)) (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (arg : derives G (subject M n D z A C ca i cb))
 (mw : derives G (model W T (Succ W))) (op : derives G (fact T (Succ W) Substitute [Zero;z;C;raw])) :
 derives G (source K (src mid) R n z C raw).
Proof. exact (from_typing G M K e mid len v R n D z A C ca i cb raw W T window mm mk cash table
              (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ window) arg mw op). Qed.

Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready.
Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren.

Lemma agree G K V pass q n raw i out (tb : derives G (ready V pass)) (fr : derives G (frame q))
 (path : derives G (ArithmeticLambdaWorkerProfile.prefix (q 0) (q 5) n raw out i))
 (row : derives G (ArithmeticDevelopedTerminalRow.terminal K V (pass 4) n raw i)) : derives G (nf K n out).
Proof.
 eapply (ArithmeticDevelopedTerminalRow.open_terminal G K V pass n raw i _ row).
 intros J f y H more trace normal;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose (p := share (rn f V) (ArithmeticParallelPassBounds.acted f pass)).
 pose (eq := ArithmeticCapturedArgumentEndpoint.paired J p (rr f q) (rn f n) (rn f raw) (rn f raw) y (rn f out) (rn f i)
    (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ ltac:(lift more tb ArithmeticParallelPassBounds.ready_rename))
    ltac:(lift more fr ArithmeticParallelPassObservation.frame_rename) (eq_reflexivity _ _)
    (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ (and_left _ _ _ trace))
    ltac:(lift more path ArithmeticLambdaWorkerProfile.prefix_rename)).
 eapply ArithmeticFactTransport.transport;[|exact normal];repeat first [split|apply eq_reflexivity|exact eq|exact tt].
Qed.

(** The selected endpoint is the one already named by the source rule.
    Its own pass frame supplies the original raw substitution. *)
Theorem at_endpoint G K e mid i v R pass q n D z A C ca cb H out (M := ArithmeticSourceLocations.at_model mid)
 (window : ArithmeticProjectedSweepWindow.paid G e mid i v) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (cash : derives G (funded v K)) (table : derives G (model (iterate 153 (src mid)) R (Succ (iterate 153 (src mid)))))
 (tb : derives G (ready (dst v) pass)) (fr : derives G (frame q)) (arg : derives G (subject M n D z A C ca i cb))
 (selected : derives G (ArithmeticTypedSourceParallelContractum.next q n C z H i out))
 (inside : derives G (ArithmeticTypedSourceTransfer.includes M K))
 (row : derives G (ArithmeticDevelopedClassifierRow.line K K (src mid) R (dst v) (pass 4) i)) : derives G (nf K n out).
Proof.
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q n C z H i out _ selected).
 intros J f raw more val;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (more _ row) as line;rewrite ArithmeticDevelopedClassifierRow.line_ren,ArithmeticProjectedNormalSweeps.source_ren in line.
 pose proof (more _ table) as storage;rewrite model_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in storage.
 pose proof (more _ tb) as tables;rewrite ArithmeticParallelPassBounds.ready_rename in tables.
 unfold dst in line,tables;rewrite iterate_rename in line,tables.
 pose proof (more _ arg) as input;rewrite ArithmeticDevelopedClassifierRow.subject_ren in input.
 pose (machine := ltac:(lift more fr ArithmeticParallelPassObservation.frame_rename) : derives J (frame (rr f q))).
 apply (agree J (rm f K) (dst (rn f v)) (ArithmeticParallelPassBounds.acted f pass) (rr f q) (rn f n) raw (rn f i) (rn f out)
              tables machine (and_right _ _ _ (and_right _ _ _ val))).
 eapply ArithmeticDevelopedClassifierRow.at_grade;[exact line|exact (copy_subject _ _ _ _ _ _ _ _ _ _ _ ltac:(lift more inside ArithmeticTypedSourceTransfer.includes_rename) input)|].
 eapply (original J (rm f K) _ (moved f mid) (rn f i) (rn f v) (rn f R) (rn f n) (rn f D) (rn f z) (rn f A)
   (rn f C) (rn f ca) (rn f i) (rn f cb) raw (rn f (q 2)) (rn f (q 1))).
 - exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 - pose proof (more _ mm) as m;unfold M in m;rewrite conditions_rename,ArithmeticSourceLocations.at_model_rename in m;exact m.
 - lift more mk conditions_rename.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
 - exact storage.
 - unfold M in input;rewrite ArithmeticSourceLocations.at_model_rename in input;exact input.
 - exact (and_left _ _ _ machine).
 - exact (and_left _ _ _ (and_right _ _ _ val)).
Qed.
End ArithmeticDevelopedClassifierSource.
Print Assumptions ArithmeticDevelopedClassifierSource.from_typing.
Print Assumptions ArithmeticDevelopedClassifierSource.original.
Print Assumptions ArithmeticDevelopedClassifierSource.at_endpoint.
