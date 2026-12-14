(** Spending one sweep on the original digit tape frees exactly 26 tower
    rows for the next classifier's source. Its history has the same final
    digit and destination checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticHereditaryNormalSetup
 ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticParallelRoundResources
 ArithmeticTypedSourceLocalSweeps ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticTypedModelSyntax
 ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierSource ArithmeticParallelPassBounds ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedTerminalRead ArithmeticDevelopedPhysicalOperandPredecessor.
Module ArithmeticDevelopedClassifierWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticProjectedSweepWindow.ArithmeticProjectedSweepWindow.
Local Abbreviation adv := ArithmeticTowerFixedIteration.advance.
Local Abbreviation row := ArithmeticTowerRowSyntax.digit_index.

Definition child mid seed0 R N H E := Location (adv 26 (index mid)) (iterate 26 (digit mid)) seed0 R N H E.
Lemma source_at_child mid seed0 R N H E : source (child mid seed0 R N H E) = iterate 26 (source mid).
Proof. reflexivity. Qed.

Theorem predecessor G e mid d v seed0 R N H E
 (w : paid G e mid (Succ d) v)
 (fit : derives G (Le (normal_bound (ArithmeticTypedModelSyntax.instance seed0 R N H E)) (iterate 26 (source mid)))) :
 paid G e (child mid seed0 R N H E) d v.
Proof.
 pose (next := child mid seed0 R N H E).
 destruct w as [tape limit start0 last0 _ _].
 assert (same : derives G (Eq (end_at mid (Succ d)) (end_at next d))).
 { unfold end_at,ArithmeticTypedSourceLocalSweeps.final;do 48 apply successor.
   exact (ArithmeticParallelRoundResources.split_room G (adv 384 (index mid)) (Succ d)). }
 pose (end_room0 := left_equality _ _ _ _ same limit).
 pose (cost := charge G next d).
 assert (inside : derives G (Le (start_at next) (e 3))).
 { eapply transitive;[eapply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact cost|exact end_room0]]. }
 constructor;[exact tape|exact end_room0| |exact (row _ _ _ _ _ _ same last0)|exact cost|exact fit].
 exact (ArithmeticParallelRoundResources.jump 26 G (e 3) (e 4) (e 5) (e 6) (start_at mid) (start_value mid) tape inside start0).
Qed.

(** Retain a previously checked physical substitution at the new raw-source
    bound. Its output and scope stay available to the smaller clock. *)
Theorem raw_at_child G mid n k u t x table
 (source0 : ArithmeticProjectedRawInput.value G (source mid) n k u t x)
 (new : derives G (ArithmeticCheckerFacts.model (iterate 153 (iterate 26 (source mid))) table (Succ (iterate 153 (iterate 26 (source mid)))))) :
 ArithmeticProjectedRawInput.value G (iterate 26 (source mid)) n k u t x.
Proof.
 destruct source0 as [old checked op scope size].
 pose (increase := monotone 153 G (source mid) (iterate 26 (source mid)) (increasing 26 G (source mid))).
 refine (ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ table new _ scope (transitive _ _ _ _ size increase)).
 exact (ArithmeticModelCarrier.original_fact G _ _ old table ArithmeticCheckerProgram.Substitute _ increase checked new op).
Qed.
(** Instantiate the smaller classifier in its actual observer. Reconstruct
    the selected raw substitution from the new source budget, even if the
    original operation was recorded by a different checker. *)
Theorem read G e mid d v seed0 R N H E K raws pass n D z A C ca i cb raw W T
 (next := child mid seed0 R N H E) (M := at_model next)
 (w : paid G e mid (Succ d) v)
 (fit : derives G (Le (normal_bound M) (iterate 26 (source mid))))
 (mm : derives G (conditions M)) (mk : derives G (conditions K)) (cash : derives G (ArithmeticDevelopedCompactPackage.funded v K))
 (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (source next)) raws (Succ (iterate 153 (source next)))))
 (tables : derives G (ArithmeticParallelPassBounds.ready (end_value v) pass))
 (input : derives G (ArithmeticDevelopedClassifierRow.subject M n D z A C ca i cb))
 (checker : derives G (ArithmeticCheckerFacts.model W T (Succ W)))
 (operation : derives G (ArithmeticCheckerFacts.fact T (Succ W) ArithmeticCheckerProgram.Substitute [Zero;z;C;raw]))
 (row0 : derives G (ArithmeticDevelopedClassifierRow.line M K (source next) raws (end_value v) (pass 4) i)) :
 derives G (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z C raw).
Proof.
 pose (w1 := predecessor G e mid d v seed0 R N H E w fit).
 pose (src0 := ArithmeticDevelopedClassifierSource.original G K e next d v raws n D z A C ca i cb raw W T w1 mm mk cash storage input checker operation).
 pose (value := ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ mk storage src0).
 pose (terminal := ArithmeticDevelopedClassifierRow.at_grade G M K (source next) raws (end_value v) (pass 4) n D z A C ca i cb raw row0 input src0).
 exact (ArithmeticDevelopedTerminalRead.read G K e next d v pass n z C raw i w1 tables (and_left _ _ _ src0) value mk cash terminal).
Qed.
End ArithmeticDevelopedClassifierWindow.
Print Assumptions ArithmeticDevelopedClassifierWindow.predecessor.
Print Assumptions ArithmeticDevelopedClassifierWindow.raw_at_child.
Print Assumptions ArithmeticDevelopedClassifierWindow.read.
