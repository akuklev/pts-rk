(** Pay the height of a regenerated proof from two fields of a physical
    parent when they bound its payload and the number of replay steps. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require GraftBudget.
From ManuscriptChosenClassifier Require ProofSize.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationDepth Require Margin.
From ManuscriptFormationBounds Require HeightCredit.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes
 ArithmeticSuccessorDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticMultiplicationOrder ArithmeticRawExponentBudget ArithmeticPairEnvelope
 ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticNumeralDeductions
 ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ambient := ArithmeticNumericEnvelopes.ambient.
Definition credit e s := Add (ambient (Add (numeral 26) e)) (ambient (Add Zero (Mul (numeral 3) s))).
Lemma from_envelope G e s p (cost : derives G (ArithmeticPairEnvelope.envelope (GraftBudget.budget e s) p)) :
 derives G (HeightCredit.fits (credit e s) p).
Proof.
 eapply transitive; [eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact cost]|].
 apply ArithmeticExponentLaws.monotone. unfold credit.
 eapply right_equality; [apply ArithmeticEquality.symmetry,ArithmeticExponentLaws.sum|].
 apply ArithmeticProductComparison.monotone; [apply ArithmeticExponentLaws.lower|apply reflexive].
Qed.

Lemma parent_credit G j r xs i t m u e s (first : nth_error xs i = Some t)
 (second : nth_error xs m = Some u) (payload : derives G (Le e t)) (steps : derives G (Le s u)) :
 derives G (Le (credit e s) (GraftBudget.node j r xs)).
Proof.
 set (L := codes xs).
 assert (pad : derives G (Le (Add (numeral 32) e) L)).
 { eapply transitive; [apply ArithmeticAdditionOrder.right_monotone;exact payload|exact (Margin.list_margin G xs i t first)]. }
 assert (remaining : derives G (Le (Add (numeral 32) s) L)).
 { eapply transitive; [apply ArithmeticAdditionOrder.right_monotone;exact steps|exact (Margin.list_margin G xs m u second)]. }
 assert (small : forall k, k<=32 -> derives G (Le (numeral k) L)).
 { intros k bound; eapply transitive; [exact (ArithmeticNumeralDeductions.order 32 k bound G)|].
   eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact pad]. }
 assert (left : derives G (Le (ambient (Add (numeral 26) e)) (Mul L L))).
 { apply ArithmeticProductComparison.monotone; [apply small;lia|].
   eapply transitive;[|exact pad]. eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
   apply ArithmeticAdditionOrder.left_monotone;exact (ArithmeticNumeralDeductions.order 32 27 ltac:(lia) G). }
 assert (available : derives G (Le (Succ s) L)).
 { eapply transitive;[|exact remaining]. eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
   apply ArithmeticAdditionOrder.left_monotone;exact (ArithmeticNumeralDeductions.order 32 1 ltac:(lia) G). }
 assert (right : derives G (Le (ambient (Add Zero (Mul (numeral 3) s))) (Mul (numeral 16) (Mul L L)))).
 { apply ArithmeticMultiplicationOrder.right_monotone.
   eapply left_equality;[apply ArithmeticEquality.successor,ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   eapply transitive;[apply ArithmeticRawExponentBudget.successor_scaled;exact (ArithmeticNumeralDeductions.order 3 1 ltac:(lia) G)|].
   apply ArithmeticProductComparison.monotone; [apply small;lia|exact available]. }
 assert (squared : derives G (Le L (Mul L L))).
 { apply ArithmeticDigitBounds.product_lower; exact (small 1 ltac:(lia)). }
 eapply transitive;[unfold credit;apply ArithmeticAdditionOrder.monotone; [exact left|exact right]|].
 eapply transitive;[|apply Margin.square_right,Margin.square_right,reflexive].
 eapply left_equality; [apply ArithmeticAdditionOrder.commutative|].
 eapply left_equality; [apply ArithmeticMultiplicationLaws.successor_left|].
 apply ArithmeticProductComparison.monotone; [exact (transitive _ _ _ _ (small 17 ltac:(lia)) squared)|apply reflexive].
Qed.

Theorem from_parent G j r xs i t m u e s p (first : nth_error xs i = Some t)
 (second : nth_error xs m = Some u) (payload : derives G (Le e t)) (steps : derives G (Le s u))
 (cost : derives G (ArithmeticPairEnvelope.envelope (GraftBudget.budget e s) p)) :
 derives G (HeightCredit.fits (GraftBudget.node j r xs) p).
Proof.
 eapply transitive;[exact (from_envelope G e s p cost)|].
 apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.monotone.
 exact (parent_credit G j r xs i t m u e s first second payload steps).
Qed.
Print Assumptions from_parent.

Theorem measured G a j r xs i t m u e s p label
 (entry : derives G (TraceEntry.entry a))
 (first : nth_error xs i = Some t) (second : nth_error xs m = Some u)
 (current : derives G (Le (GraftBudget.node j r xs) (a 8)))
 (payload : derives G (Le e t)) (steps : derives G (Le s u))
 (row : derives G (ArithmeticCheckerFacts.fact (a 1) (Succ (a 0)) Tree [p;label]))
 (cost : derives G (ArithmeticPairEnvelope.envelope (GraftBudget.budget e s) p)) :
 derives G (Depth.tree (a 18) (a 19) p (GraftBudget.node j r xs)).
Proof.
 eapply ProofSize.measured;[exact entry|exact current|exact row|].
 exact (from_parent G j r xs i t m u e s p first second payload steps cost).
Qed.
Print Assumptions measured.
