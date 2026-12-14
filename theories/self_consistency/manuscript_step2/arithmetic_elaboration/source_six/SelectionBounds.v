(** A single bound for both arbitrary physical formation sites. It depends
    only on the three table widths, including for the nested classifier. *)
From ManuscriptSourceSix Require Export SignedSteps.
From ManuscriptArithmeticDecoration Require Storage.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition width Q V:=Add Q(Add(Storage.ceiling Q)V).
Lemma classifier_room G W R c d D t A (h:derives G(fact R(Succ W)Tree[c;tj d D t A])):derives G(Le A W).
Proof.
 pose(H:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 h)).
 unfold tj,unary in H;cbn[nth]in H.
 eapply transitive;[|exact H].
 do 3(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Lemma fields G e t a (s:derives G(selected e t a)):site_fits G(width(e 0)(e 3))a.
Proof.
 pose(tree:=and_left _ _ _ s);pose(ready:=and_left _ _ _ (and_right _ _ _ s)).
 pose(erasure:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ s))).
 pose(T:=classifier_room _ _ _ _ _ _ _ _ tree);pose(P:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 tree)).
 pose(tag:=and_left _ _ _ ready).
 pose(X:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 tag));
 pose(H:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 tag)).
 pose(E:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 erasure)).
 unfold site_fits,fits,registers,width.
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] hi;try lia;cbn[SignedRows.regs nth].
 all: first [eapply transitive;[exact T|apply ArithmeticAdditionCancellation.extend_right]|
 eapply transitive;[exact P|apply ArithmeticAdditionCancellation.extend_right]|
 eapply transitive;[exact X|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]|
 eapply transitive;[exact H|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]|
 eapply transitive;[exact E|eapply transitive;apply ArithmeticDigitBounds.extend_left]].
Qed.
Theorem both G e l r a b (left:derives G(selected e l a))(right:derives G(selected e r b)):
 fits G(width(e 0)(e 3))a b.
Proof.
 pose(L:=fields _ _ _ _ left);pose(R:=fields _ _ _ _ right).
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] hi;try lia;
 first[exact(L 0 ltac:(lia))|exact(L 1 ltac:(lia))|exact(L 2 ltac:(lia))|exact(L 3 ltac:(lia))|exact(L 4 ltac:(lia))|
 exact(R 0 ltac:(lia))|exact(R 1 ltac:(lia))|exact(R 2 ltac:(lia))|exact(R 3 ltac:(lia))|exact(R 4 ltac:(lia))].
Qed.
Print Assumptions fields.
Print Assumptions both.
