(** Both root beta directions fit the single manuscript conversion-edge price. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Envelope.
From ObserverExpansion Require WalkCostGraft.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rate:=ArithmeticEnvelope.price.
Lemma six G:derives G(Le(numeral 6)(Exp ArithmeticEnvelope.three)).
Proof. eapply right_equality;[apply ArithmeticEquality.symmetry;apply arithmetic,exponent_successor|].
 eapply left_equality;[exact(ArithmeticNumeralDeductions.add 3 3 G)|apply ArithmeticAdditionOrder.monotone;apply ArithmeticExponentLaws.lower]. Qed.
Theorem expansion G U K q d p k h (M:derives G(CostProgram.model U K))(F:derives G(ask K U(wt true q d p k)))
 (H:derives G(Le h(WalkCostGraft.cap k))):derives G(Le h(rate k)).
Proof.
 pose proof(weight_bounds _ _ _ true _ _ _ _ M F) as Z.
 pose proof(transitive _ _ _ _(and_left _ _ _(and_left _ _ _ Z))(and_left _ _ _(and_right _ _ _ Z))) as pos.
 eapply transitive;[exact H|];eapply transitive with(t:=Mul k(numeral 6)).
 - eapply right_equality;[apply ArithmeticEquality.symmetry;apply arithmetic,multiplication_successor|].
   eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone,pos].
 - eapply transitive with(t:=ArithmeticEnvelope.scale k).
   + eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticProductComparison.left_monotone,six].
   + eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone,pos].
Qed.
Theorem contraction G k h (H:derives G(Le h(Mul k k))):derives G(Le h(rate k)).
Proof. eapply transitive;[exact H|apply ArithmeticProductComparison.left_monotone,ArithmeticDigitBounds.product_lower,ArithmeticDigitBounds.positive]. Qed.
Print Assumptions expansion.
Print Assumptions contraction.
