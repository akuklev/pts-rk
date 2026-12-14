(** Read a completed original formation in the checker used by the measured
    interpreter. Every requested source subtree uses the same formation digit. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Payment.
From SourceInduction Require Assembler Certificate OriginalPackets PacketRows SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticAdditionCancellation
 ArithmeticTypedSourceTreeViews ArithmeticSourcePremiseInduction ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rr V R := (fact R (Succ V)).
Local Abbreviation claim := ArithmeticTypedSourceTreeViews.bottom_claim.
Local Abbreviation root := ArithmeticTypedSourceTreeViews.root_point.
Definition schedule (a : nat -> term) k :=
 nth k [a 20;a 21;a 11;a 12;a 13;a 14;a 15;a 16] Zero.

Theorem at_subtree G a p j bin len (entry : derives G (TraceEntry.entry a))
 (subtree : derives G (rr (a 20) (a 21) Tree [p;j]))
 (binary : derives G (rr (a 20) (a 21) Binary [p;bin;len]))
 (length : derives G (Le len (a 10))) : derives G (OriginalPackets.completed (a 0) p j).
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (fields := and_right _ _ _ (and_right _ _ _ frame)).
 pose (start := and_right _ _ _ fields).
 pose (segment := and_left _ _ _ fields).
 pose (mark := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
 assert (room : derives G (Le (Formation.stop a) (a 11))).
 { eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
   exact (PriorOccurrence.inside _ (TraceEntry.initial a) Zero frame (zero _ _)). }
 pose (node := ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ segment room).
 pose (fits := and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ node mark)).
 rewrite <- OriginalPackets.actual.
 eapply (Assembler.assemble 814 OriginalPackets.original OriginalPackets.small (Certificate.operations 814 ltac:(lia))
   G (schedule a) p j bin len (Formation.stop a) (a 0)).
 - exact (and_left _ _ _ frame).
 - apply and_intro; [exact segment|]. apply and_intro; [exact (and_left _ _ _ start)|exact (and_left _ _ _ (and_right _ _ _ start))].
 - exact subtree.
 - exact binary.
 - exact (SourceLengths.index_mono 814 G (a 15) len (a 10) length).
 - exact room.
 - exact fits.
 - exact mark.
Qed.

Theorem at_occurrence G a x j (entry : derives G (TraceEntry.entry a))
 (subtree : derives G (rr (a 20) (a 21) Tree [x;j]))
 (physical : derives G (PhysicalOccurrence.occurs (a 20) (a 8) x)) :
 derives G (OriginalPackets.completed (a 0) x j).
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (point := and_left _ _ _ (and_right _ _ _ frame)).
 pose (bytes := Binary.from_occurrence G (a 20) (a 21) (a 8) (a 7) (a 10) x
   (and_left _ _ _ frame) (and_left _ _ _ point) (Payment.within _ _ _ _ _ 0 subtree) physical).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact bytes].
 match goal with |-derives (?F::?C) _ => pose (m := ArithmeticSourceModelWitnesses.under_block 2 G (a 20) F);
 pose (row := and_left _ _ _ (here C F)); pose (length := and_right _ _ _ (here C F)) end.
 pose proof (m _ entry) as moved; rewrite TraceEntry.entry_ren in moved.
 pose proof (m _ subtree) as child; rewrite fact_rename in child.
 unfold ArithmeticQuantifierBlocks.raise; rewrite OriginalPackets.completed_ren.
 exact (at_subtree _ _ _ _ (Var 1) (Var 0) moved child row length).
Qed.

Theorem formations b G a p d D t u A bin len (entry : derives G (TraceEntry.entry a))
 (subtree : derives G (rr (a 20) (a 21) Tree [p;PacketRows.label b d D t u A]))
 (binary : derives G (rr (a 20) (a 21) Binary [p;bin;len]))
 (length : derives G (Le len (a 10))) :
 derives G (PacketRows.decoded (a 0) (a 1) d D t (PacketRows.right_term b t u) A).
Proof.
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 exact (PacketRows.read b G (a 0) p d D t u A (a 0) (a 1)
   (at_subtree _ _ _ _ _ _ entry subtree binary length) (reflexive _ _) (Resources.original _ _ env)).
Qed.

Theorem bottom G a (entry : derives G (TraceEntry.entry a)) :
 derives G (PacketRows.decoded (a 0) (a 1) (nc 0) (atom StructuralCodes.GEmpty)
   (a 9) (a 9) ArithmeticTypedSourceTreeViews.bottom_type).
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (point := and_left _ _ _ (and_right _ _ _ frame)).
 exact (formations false G a (a 8) (nc 0) (atom StructuralCodes.GEmpty) (a 9) (a 9)
   ArithmeticTypedSourceTreeViews.bottom_type (a 7) (a 10) entry
   (and_right _ _ _ point) (and_left _ _ _ point) (reflexive _ _)).
Qed.
Print Assumptions at_subtree.
Print Assumptions at_occurrence.
Print Assumptions formations.
Print Assumptions bottom.
