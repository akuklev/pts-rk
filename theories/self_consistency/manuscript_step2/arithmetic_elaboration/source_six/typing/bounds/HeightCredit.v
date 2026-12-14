(** A comparison rank is independent of the numeric payload of a proof.
    At successor rank, the original pairing pays for a square of each
    physical child's code. At rank zero an original node cannot fit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticProductComparison ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNumeralExponent ArithmeticNumeralDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition limit h:=Exp(Exp h).
Definition fits h p:=Le p(limit h).
Lemma double G h:derives G(Eq(limit(Succ h))(Mul(limit h)(limit h))).
Proof.
 unfold limit;eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.exponential;apply arithmetic,exponent_successor|apply ArithmeticExponentLaws.sum].
Qed.
Lemma un_square G x b (bound:derives G(Le(Mul x x)(Mul b b))):derives G(Le x b).
Proof.
 eapply or_elim;[apply ArithmeticDiscreteOrder.compare|apply here|apply false_elim].
 match goal with |- derives (?A::?J) _ =>
 pose(strict:=ArithmeticProductComparison.square_gap (A::J) b x(here J A));
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|];
 eapply transitive;[|exact(under J A _ bound)];
 eapply transitive;[|exact strict];apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right end.
Qed.
Lemma square_child G j rest x (inside:derives G(Le x rest)):
 derives G(Le(Mul x x)(pair_term j rest)).
Proof.
 pose(sum:=transitive _ _ _ _ inside(ArithmeticDigitBounds.extend_left G j rest)).
 unfold pair_term;eapply transitive;[apply ArithmeticProductComparison.monotone;exact sum|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma slot xs i G:derives G(Le(nth i xs Zero)(codes xs)).
Proof. revert i;induction xs as [|v xs IH];intros [|i];cbn[nth codes];try apply zero.
 - apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply transitive;[apply IH|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Theorem descend G h j key cs i
 (parent:derives G(fits(Succ h)(pair_term j(pair_term key(codes cs))))):
 derives G(fits h(nth i cs Zero)).
Proof.
 eapply un_square;eapply transitive;[|exact(right_equality _ _ _ _ (double G h)parent)].
 apply square_child;eapply transitive;[apply slot|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Theorem no_node G j r (impossible:derives G(fits Zero(pair_term j r))):derives G Bot.
Proof.
 assert(two:derives G(Eq(limit Zero)(numeral 2))).
 { unfold limit;eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.exponential;apply arithmetic,exponent_zero|exact(ArithmeticNumeralExponent.power 1 G)]. }
 pose(low:=ArithmeticPairDeductions.tag_bound G j r).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[|exact(transitive _ _ _ _ low(right_equality _ _ _ _ two impossible))].
 exact(ArithmeticNumeralDeductions.order 32 3 ltac:(lia) G).
Qed.
Print Assumptions descend.
Print Assumptions no_node.
