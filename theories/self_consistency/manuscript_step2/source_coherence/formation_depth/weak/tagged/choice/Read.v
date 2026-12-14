(** Compare the chosen destination grade after opening the two tables and the
    measured witness allocated by the lookup extension. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticModelCarrier.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationHeight Require Depth.
From ManuscriptLookupFull Require Port Invariant Extension Rows.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation U := (unary TSort).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Ltac carry_fact m p x := pose proof (m _ p) as x; rewrite fact_rename in x; cbn [map] in x.

Lemma in_tables G e tags W R V H d C s a g cap y j n
 (world : Agreement.trace G e tags) (src : derives G (model W R (Succ W)))
 (dim : derives G (Depth.model V H)) (raw_room : le G W (e 0)) (height_room : le G V (e 18))
 (paid : le G cap (e 8)) (numeric : derives G (row (e 0) (e 1) Natural [a;g]))
 (depth : derives G (row (e 0) (e 1) Natural [d;n]))
 (known : derives G (Rows.packet W R V H (tj d C s (U a)) cap))
 (independent : FormationChoice.selected G e tags d C s y j) : derives G (Eq g j).
Proof.
 eapply (Rows.read _ _ _ _ _ _ _ _ known). intros J f m v fits data.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename, ArithmeticArgumentPruning.unary_rename in data.
 pose proof (m _ src) as raw. rewrite model_rename in raw.
 pose proof (m _ dim) as ht. rewrite Depth.model_ren in ht.
 carry_fact m numeric rank. carry_fact m depth number.
 exact (and_right _ _ _ (Grade.at_rows J (act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (Grade.trace_move _ _ _ _ _ m world) raw ht (m _ raw_room) (m _ height_room)
   (m _ paid) rank number data (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m independent))).
Qed.

Lemma in_extension G e tags W V d C s a g cap y j n
 (world : Agreement.trace G e tags) (raw_room : le G W (e 0)) (height_room : le G V (e 18))
 (paid : le G cap (e 8)) (numeric : derives G (row (e 0) (e 1) Natural [a;g]))
 (depth : derives G (row (e 0) (e 1) Natural [d;n]))
 (known : derives G (Extension.result W V (tj d C s (U a)) cap))
 (independent : FormationChoice.selected G e tags d C s y j) : derives G (Eq g j).
Proof.
 eapply (RoundLogic.eliminate _ 2 _ _ _ _ _ known). intros J f m t fits data.
 cbn [map] in data. rewrite Extension.literal in data.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename, ArithmeticArgumentPruning.unary_rename in data.
 carry_fact m numeric rank. carry_fact m depth number.
 eapply (in_tables J (act f e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Grade.trace_move _ _ _ _ _ m world)
   (and_left _ _ _ data) (and_left _ _ _ (and_right _ _ _ data)) (m _ raw_room)
   (m _ height_room) (m _ paid) rank number (and_right _ _ _ (and_right _ _ _ data))).
 exact (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m independent).
Qed.

Theorem from_port G e tags q a Y u g parent out y j n
 (world : Agreement.trace G e tags) (raw_room : le G out (e 0)) (height_room : le G out (e 18))
 (paid : le G parent (e 8)) (numeric : derives G (row (e 0) (e 1) Natural [u;g]))
 (depth : derives G (row (e 0) (e 1) Natural [a 3;n]))
 (known : derives G (Port.result q a Y u parent out))
 (independent : FormationChoice.selected G e tags (a 3) (binary GExtend (a 1) (a 4)) Y y j) :
 derives G (Eq g j).
Proof.
 eapply (Invariant.read _ _ _ _ _ _ _ _ (Invariant.from_port _ _ _ _ _ _ _ known)).
 intros J f m W V wv vv stored. carry_fact m numeric rank. carry_fact m depth number.
 eapply (in_extension J (act f e) _ _ _ _ _ _ _ _ _ _ _ _ (Grade.trace_move _ _ _ _ _ m world)
   (transitive _ _ _ _ wv (m _ raw_room)) (transitive _ _ _ _ vv (m _ height_room))
   (m _ paid) rank number (and_right _ _ _ (and_right _ _ _ stored))).
 exact (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m independent).
Qed.
Print Assumptions from_port.
