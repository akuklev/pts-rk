(** The domain equality at a product or lambda congruence pays for its
    left declaration formation even when their proof numbers differ. *)
From Stdlib Require Import List.
From SourceInduction Require PacketSchedule.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOffer Require Publish Measured.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationEquality Require Joint.
From ManuscriptSingleWeakening Require Physical.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition receiver (e a : env) p i :=
  match i with 5 => a 0 | 6 => a 1 | 7 => a 4 | 8 => p | _ => e i end.

Definition domain_grade k :=
  match k with RuleGraph.product_eq => 8 | _ => 9 end.

Theorem from_child G k (a e : env) p ps c cap W R z Z
  (binder : k = RuleGraph.product_eq \/ k = RuleGraph.lambda_eq)
  (first : nth_error ps 0 = Some p)
  (physical : derives G (Eq (pair_term (RuleGraph.label k a)
    (pair_term (RuleGraph.key k a) (codes ps))) c))
  (within : derives G (Le c cap))
  (tables : derives G (Publish.models e))
  (source : derives G (Le W z))
  (raw_room : derives G (Le z (e 0))) (depth_room : derives G (Le z (e 3)))
  (row : derives G (fact R (Succ W) Tree [p; hd Zero (RuleGraph.kids k a)]))
  (prior : derives G (PacketSchedule.packet Joint.joint z p (hd Zero (RuleGraph.kids k a))))
  (use : forall J f, mv G J f -> forall v,
    derives J (Measured.data (act f (receiver e a p)) v) ->
    derives J (Le (Succ (Succ (v 5))) (rename_term f cap)) ->
    derives J (rename_formula f Z)) : derives G Z.
Proof.
  assert (label : hd Zero (RuleGraph.kids k a) =
    ej (a 0) (a 1) (a 4) (a 5) (unary TSort (a (domain_grade k)))).
  { destruct binder as [-> | ->]; reflexivity. }
  rewrite label in row, prior.
  pose (sides := Joint.read G z p _ _ _ _ _ W R source row prior).
  pose (formation := Side.classify _ z z _ _ _ _ p p
    (reflexive _ _) (reflexive _ _) (and_left _ _ _ sides)).
  pose (selected := Publish.from_stage G (receiver e a p) z tables raw_room depth_room formation).
  pose (room := Physical.credit G _ _ ps 0 p c cap first physical within).
  eapply (ManuscriptFormationOffer.Measured.read G _ _ selected). intros J f move v result.
  apply (use J f move v result).
  eapply transitive; [|exact (move _ room)].
  do 2 apply ArithmeticSuccessorDeductions.successor_monotone.
  exact (and_right _ _ _ (and_right _ _ _ result)).
Qed.
Print Assumptions from_child.
