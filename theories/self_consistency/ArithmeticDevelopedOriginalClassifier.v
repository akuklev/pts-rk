(** The original beta and both application modes supply the classifier
    inputs and pay for the destination checker. A row at the operand
    grade certifies the very endpoint in their existing selected history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceLocations ArithmeticTermTowerBounds ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds ArithmeticDevelopedSourceWindow
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceApplicationObservations ArithmeticSourceBinderOffsets
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImages ArithmeticTypedSourceParallelContractum ArithmeticFusedOuterSourceRules
 ArithmeticFusedContractedPriceOrigins ArithmeticDevelopedClassifierStageInduction ArithmeticDevelopedClassifierDescent ArithmeticDevelopedClassifierTables ArithmeticDevelopedProjectedHistory
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticProjectedNormalSweeps ArithmeticRankedOccurrenceInduction ArithmeticDevelopedQueryInclusion ArithmeticFusedSelectedOperandLookup
 ArithmeticGuardedArgumentEndpoint ArithmeticParallelPassObservation ArithmeticFusedZeroSelection ArithmeticOrderDeductions ArithmeticSourcePremiseInduction
 EAProofTactics ArithmeticDevelopedClassifierSource ArithmeticDevelopedClassifierRow.
Module ArithmeticDevelopedOriginalClassifier.
Import ListNotations EAProofTactics.TransportLift StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready. Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation line := ArithmeticDevelopedClassifierRow.line. Local Abbreviation model := ArithmeticCheckerFacts.model.
Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject.
Local Opaque it.
Local Lemma budget : 384 + 850 <= 16384.
Proof. apply Nat.leb_le;vm_compute;reflexivity. Qed.

Lemma beta_subject G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs : ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z) :
 derives G (subject (at_model w) (p 2) (p 3) (wx 7) (wa 7) (wc 7) (p 11) (p 12) (p 13)).
Proof.
 pose (input := ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs) as room.
 apply and_intro;[exact input|]. destruct obs as [[tr base bg rule da dc dt dx] guard digit pass before after].
 pose (cod := ArithmeticTypedSourceBetaFrame.at_sort G (at_model w) (Succ (p 2)) (binary GExtend (p 3) (wa 7)) (p 7) (p 13) wc
              (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ room) dc).
 apply and_intro;[eapply ArithmeticTypedSourceImages.typed|eapply ArithmeticTypedSourceImages.normal_value];exact cod.
Qed.

Lemma application_subject G b e mid stop r d h C p w s mode v q j k u z
 (obs : ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z) :
 derives G (subject (at_model mid) (p 0) (p 1) (w 2) (w 10) (w 11) (w 14) (w 15) (w 16)).
Proof.
 apply and_intro;[exact (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)|].
 exact (and_left _ _ _ (ArithmeticFusedOuterSourceRules.application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs)).
Qed.

Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z R pass
 (obs : ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (raws : derives G (model (it 153 (src w)) R (Succ (it 153 (src w)))))
 (tb : derives G (ready (dst v) pass))
 (row : derives G (line (at_model b) (at_model b) (src w) R (dst v) (pass 4) (p 12))) :
 derives G (nf (at_model b) (p 2) z).
Proof.
 pose (room := ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (bill := ArithmeticFusedContractedPriceOrigins.beta 850 budget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (input := beta_subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (window := ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [basis guard digit machine body classifier].
 eapply ArithmeticDevelopedClassifierSource.at_endpoint;[exact window|exact (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ room)|
   exact (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ room)|exact (and_right _ _ _ bill)|exact raws|exact tb|
   exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ machine)|exact input|exact (and_right _ _ _ classifier)|exact (ArithmeticSourceBetaCommonRoom.inclusion _ _ _ _ _ _ room)|exact row].
Qed.

Theorem application G b e mid stop r d h C p w s mode v q j k u z R pass
 (obs : ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (raws : derives G (model (it 153 (src mid)) R (Succ (it 153 (src mid)))))
 (tb : derives G (ready (dst v) pass))
 (row : derives G (line (at_model stop) (at_model stop) (src mid) R (dst v) (pass 4) (w 15))) :
 derives G (nf (at_model stop) (p 0) z).
Proof.
 pose (room := ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (bill := ArithmeticFusedContractedPriceOrigins.application 850 budget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (input := application_subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (src0 := ArithmeticDevelopedSourceWindow.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (window := ArithmeticDevelopedSourceWindow.window _ _ _ _ _ src0).
 destruct obs as [basis children digit machine body classifier].
 eapply ArithmeticDevelopedClassifierSource.at_endpoint;[exact window|exact (and_left _ _ _ room)|exact (and_left _ _ _ (and_right _ _ _ room))|
   exact (and_right _ _ _ bill)|exact raws|exact tb|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ machine)|
   exact input|exact (and_right _ _ _ classifier)|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ room)))|exact row].
Qed.
Section FromConstructors.
Context (keep_source:bool) (R : ArithmeticRankedOccurrenceInduction.motive)
 (included : ArithmeticDevelopedQueryInclusion.included ArithmeticFusedSelectedOperandLookup.motive R)
 (heads : ArithmeticDevelopedClassifierStageInduction.heads_for keep_source R).
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation frame := ArithmeticParallelPassObservation.frame. Local Abbreviation rr := ArithmeticParallelPassObservation.ren.
Local Abbreviation ea := ArithmeticSourcePremiseInduction.acted. Local Abbreviation act := ArithmeticParallelPassBounds.acted.
Local Abbreviation rad := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Lemma room_for_reads : 384 + 3413 <= 16384.
Proof. apply Nat.leb_le;vm_compute;reflexivity. Qed.

Local Lemma selected G K e mid i v pass q n D z A C ca cb H out
 (w : ArithmeticProjectedSweepWindow.paid G e mid i v) (m : derives G (conditions (at_model mid)))
 (fit : derives G (ArithmeticFusedPathDeclarationSquarePrice.bounds (at_model mid) (src mid)))
 (mk : derives G (conditions K)) (cash : derives G (rad v K)) (tables : derives G (ready (dst v) pass))
 (machine : derives G (frame q)) (arg : derives G (subject (at_model mid) n D z A C ca i cb))
 (receipt : derives G (ArithmeticTypedSourceParallelContractum.next q n C z H i out)) : derives G (nf K n out).
Proof.
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q n C z H i out _ receipt).
 intros J f x more seen;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 pose (at0 := moved f mid). pose (v1 := rn f v). pose (e1 := ea f e). pose (K1 := rm f K). pose (pass1 := act f pass).
 pose (extra := ArithmeticFusedZeroSelection.sum [raw at0;normal at0;worker at0;entry at0]).
 pose (w1 := ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
 pose (cash1 := ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren) : derives J (rad v1 K1)).
 pose (mk1 := ltac:(lift more mk conditions_rename) : derives J (conditions K1)).
 pose (rows := ArithmeticDevelopedClassifierStageInduction.run_with keep_source R included heads J e1 (rn f i) v1 extra K1 pass1
          (ArithmeticProjectedSweepWindow.supplied_tower _ _ _ _ _ w1) mk1 cash1 tb).
 pose proof (more _ m) as m1;rewrite conditions_rename,at_model_rename in m1.
 pose proof (more _ fit) as fit1;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,at_model_rename,ArithmeticProjectedNormalSweeps.source_ren in fit1.
 pose proof (more _ arg) as arg1;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in arg1.
 pose (machine1 := ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename) : derives J (frame (rr f q))).
 assert (store : derives J (ArithmeticDevelopedClassifierTables.stored (ArithmeticDevelopedClassifierDescent.width (e1 3) v1 extra)
                                  (raw at0) (normal at0) (worker at0) (entry at0))).
 { apply and_intro;[|apply and_intro;[|apply and_intro]].
   all: eapply ArithmeticOrderDeductions.transitive with (t:=extra);[unfold extra;ArithmeticFusedZeroSelection.pick|
            unfold ArithmeticDevelopedClassifierDescent.width;ArithmeticFusedZeroSelection.pick]. }
 pose (both := ArithmeticDevelopedClassifierDescent.evaluate J e1 at0 (rn f i) v1 extra K1 pass1 (rn f n) (rn f D) (rn f z)
      (rn f A) (rn f C) (rn f ca) (rn f i) (rn f cb) x (rn f (q 2)) (rn f (q 1)) w1 m1 fit1 store
      (ArithmeticOrderDeductions.reflexive _ _) mk1 (ArithmeticDevelopedClassifierStageInduction.funded _ _ _ cash1)
      tb arg1 (and_left _ _ _ machine1) (and_left _ _ _ (and_right _ _ _ seen)) rows).
 exact (ArithmeticDevelopedClassifierSource.agree J K1 (dst v1) pass1 (rr f q) (rn f n) x (rn f i) (rn f out)
        tb machine1 (and_right _ _ _ (and_right _ _ _ seen)) (and_left _ _ _ both)).
Qed.

Local Lemma endpoint G K e mid i v q n D z A C ca cb H out
 (src0 : ArithmeticDevelopedSourceWindow.source G e mid i v) (m : derives G (conditions (at_model mid)))
 (mk : derives G (conditions K)) (cash : derives G (rad v K))
 (machine : derives G (frame q)) (arg : derives G (subject (at_model mid) n D z A C ca i cb))
 (receipt : derives G (ArithmeticTypedSourceParallelContractum.next q n C z H i out)) : derives G (nf K n out).
Proof.
 eapply (ArithmeticDevelopedSourceWindow.tables G e mid i v _ src0);intros J f pass more w paid tb.
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 eapply (selected J (rm f K) (ea f e) (moved f mid) (rn f i) (rn f v) pass (rr f q) (rn f n) (rn f D) (rn f z)
   (rn f A) (rn f C) (rn f ca) (rn f cb) (rn f H) (rn f out) w);[|exact (ArithmeticDevelopedProjectedHistory.source_size _ _ _ paid)| | |exact tb| | |].
 - pose proof (more _ m) as h;rewrite conditions_rename,at_model_rename in h;exact h.
 - lift more mk conditions_rename.
 - lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - lift more machine ArithmeticParallelPassObservation.frame_rename.
 - pose proof (more _ arg) as h;rewrite ArithmeticDevelopedClassifierRow.subject_ren,at_model_rename in h;exact h.
 - lift more receipt ArithmeticTypedSourceParallelContractum.next_rename.
Qed.

Theorem beta_with_clock G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs : ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z) :
 derives G (nf (at_model b) (p 2) z).
Proof.
 pose (room := ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (bill := ArithmeticFusedContractedPriceOrigins.beta 3413 room_for_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (input := beta_subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (src0 := ArithmeticDevelopedSourceWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [basis guard digit machine body classifier].
 eapply endpoint;[exact src0|exact (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ room)|
    exact (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ room)|exact (and_right _ _ _ bill)|
    exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ machine)|exact input|exact (and_right _ _ _ classifier)].
Qed.
Theorem application_with_clock G b e mid stop r d h C p w s mode v q j k u z
 (obs : ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z) :
 derives G (nf (at_model stop) (p 0) z).
Proof.
 pose (room := ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (bill := ArithmeticFusedContractedPriceOrigins.application 3413 room_for_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (input := application_subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (src0 := ArithmeticDevelopedSourceWindow.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [basis children digit machine body classifier].
 eapply endpoint;[exact src0|exact (and_left _ _ _ room)|exact (and_left _ _ _ (and_right _ _ _ room))|exact (and_right _ _ _ bill)|
   exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ machine)|exact input|exact (and_right _ _ _ classifier)].
Qed.
End FromConstructors.
Definition beta_at_source := beta_with_clock false.
Definition application_at_source := application_with_clock false.
End ArithmeticDevelopedOriginalClassifier.
Print Assumptions ArithmeticDevelopedOriginalClassifier.beta.
Print Assumptions ArithmeticDevelopedOriginalClassifier.application.
Print Assumptions ArithmeticDevelopedOriginalClassifier.beta_at_source.
Print Assumptions ArithmeticDevelopedOriginalClassifier.application_at_source.
