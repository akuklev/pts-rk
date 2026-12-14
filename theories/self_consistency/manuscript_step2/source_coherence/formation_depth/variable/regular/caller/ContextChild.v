(** The sole child of the physical variable rule is its context proof.  The
    original occurrence supplies both its position and its height allowance. *)
From Stdlib Require Import List.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationGraph Require MeasuredGraft RuleGraph.
From ManuscriptFormationOperator Require Packet Reserve Side.
From ManuscriptFormationEquality Require Joint.
From ManuscriptTraceRegularity Require Trace ApplicationCase.
From SourceInduction Require PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticBoundedQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation k := RuleGraph.variable.

Definition node a b := MeasuredGraft.digit (RuleGraph.label k a) (RuleGraph.key k a) [b].

Lemma below G a b : le G b (node a b).
Proof.
  unfold node, MeasuredGraft.digit, GraftBudget.node.
  eapply transitive; [apply ArithmeticCallBounds.forget_successor, ArithmeticPairDeductions.left_bound|].
  eapply transitive; apply ArithmeticCallBounds.forget_successor, ArithmeticPairDeductions.right_bound.
Qed.

Lemma occurs G W root a b (hit : derives G (PhysicalOccurrence.occurs W root (node a b)))
 (fit : le G (node a b) W) : derives G (PhysicalOccurrence.occurs W root b).
Proof.
  pose (key := RuleGraph.key k a). pose (j := RuleGraph.label k a).
  pose (tail := pair_term key (codes [b])).
  pose (one := PhysicalOccurrence.children G W root j tail hit fit).
  assert (tr : le G tail W) by
   (eapply transitive; [apply ArithmeticCallBounds.forget_successor, ArithmeticPairDeductions.right_bound|exact fit]).
  pose (two := PhysicalOccurrence.children G W root key (codes [b]) (and_right _ _ _ one) tr).
  assert (br : le G (codes [b]) W) by
   (eapply transitive; [apply ArithmeticCallBounds.forget_successor, ArithmeticPairDeductions.right_bound|exact tr]).
  exact (and_left _ _ _ (PhysicalOccurrence.children G W root b (codes []) (and_right _ _ _ two) br)).
Qed.

Theorem charge G z Z0 d D X b c (stage : le G z Z0) (clock : le G b c)
 (old : derives G (Reserve.typed z d D X b)) : derives G (Reserve.typed Z0 d D X c).
Proof.
  eapply (Reserve.read _ _ _ _ _ _ _ old). intros J f m inner room packet.
  rewrite Reserve.moved. apply (Reserve.put _ _ _ _ _ _ inner (transitive _ _ _ _ room (m _ stage))).
  eapply (ManuscriptFormationOperator.Packet.read _ _ _ _ _ _ _ packet). intros K g u v fits rows.
  rewrite ManuscriptFormationOperator.Packet.moved. apply (ManuscriptFormationOperator.Packet.put _ _ _ _ _ _ v fits).
  exact (and_intro _ _ _ (and_left _ _ _ rows) (and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ rows))
    (Side.height _ _ _ _ _ _ _ _ (u _ (m _ clock)) (and_right _ _ _ (and_right _ _ _ rows))))).
Qed.

Theorem joint G z a b (ctx : derives G (Reserve.typed z (a 0) (a 1) (a 6) b)) :
 derives G (PacketSchedule.packet Joint.joint z (node a b) (RuleGraph.label k a)).
Proof.
  rewrite Joint.components. apply and_intro.
  - apply ApplicationCase.typing. exact (charge _ _ _ _ _ _ _ _ (reflexive _ _) (below G a b) ctx).
  - apply ArithmeticBoundedQuantifierBlocks.introduce, imp_intro, false_elim.
    eapply (ArithmeticTreeDeductions.unary_distinct _ CVar ERefl); [discriminate|apply here].
Qed.
Print Assumptions occurs.
Print Assumptions joint.
