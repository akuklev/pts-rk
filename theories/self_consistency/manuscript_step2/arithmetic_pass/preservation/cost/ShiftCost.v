(** A six-rule weakening copies the certificate spine. The two exceptional
    small index increments are absorbed by the actual CVar field-list terminator. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticNaturalSuccessorBound ArithmeticPositiveCases ArithmeticNaturalFunctionality
 ArithmeticPositiveChildCodes ArithmeticPositiveSuccessor ArithmeticSuccessorCodeBounds ArithmeticPaddedPairBounds ArithmeticPairDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticCallBounds ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticNaturalTotality ArithmeticShiftPolynomial.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Import Physical.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation node:=TypingProgram.node.
Definition pad x y:=Add(Add x y)(Add(numeral 32)x).
Lemma padded G x y:derives G(Le(pair_term x y)(sq(pad x y))).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right with(t:=Zero)|].
 eapply left_equality;[apply symmetry,ArithmeticPaddedPairBounds.padding_equation|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone|apply ArithmeticPaddedPairBounds.sum_squares].
 eapply left_equality;[apply symmetry,addition_right,arithmetic,addition_zero|apply ArithmeticPairSquaring.lower]. Qed.
Lemma exceptional G i j (h:derives G(Le(pad j(atom GEmpty))(pair_term Zero(atom GEmpty)))):
 derives G(Le(node CVar[j])(sq(node CVar[i]))).
Proof. apply ArithmeticPairSquaring.unary_bound. eapply transitive;[apply padded|]. apply ArithmeticPairSquaring.monotone.
 eapply transitive;[exact h|apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive]]. Qed.
Lemma large G t u (p:derives G(Le u(sq t))):derives G(Le(node CVar[u])(sq(node CVar[t]))).
Proof. apply ArithmeticPairSquaring.unary_bound,ArithmeticPairSquaring.changed_tag;[exact p|apply ArithmeticPairSquaring.lower]. Qed.
Lemma variable G W R i j n (M:derives G(model W R(Succ W)))(a:derives G(fact R(Succ W)Natural[i;n]))
 (b:derives G(fact R(Succ W)Natural[j;Succ n])):derives G(Le(node CVar[j])(sq(node CVar[i]))).
Proof.
 pose(P:=ArithmeticNaturalSuccessorBound.positive_successor _ _ _ _ _ M b).
 eapply or_elim;[exact(ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ M a)| |].
 - assert(eq:derives _ (Eq j(Succ Zero)))by(eapply ArithmeticPositiveChildCodes.one_code;[apply under;exact M|]
   ;eapply two_equal;[apply eq_reflexivity|apply successor;eapply and_right;apply here|apply under;exact P]).
   apply exceptional;eapply left_equality;[apply symmetry;unfold pad;apply addition;[apply addition_left|apply addition_right];exact eq|].
   unfold pad,atom,tag_number,pair_term;ArithmeticSuccessorCodeBounds.literal_bound.
 - eapply or_elim;[eapply ArithmeticPositiveSuccessor.bound;[apply under;exact M|apply here|apply under;exact P]| |apply large,here].
   apply exceptional;eapply left_equality;[apply symmetry;unfold pad;apply addition;[apply addition_left|apply addition_right];eapply and_right;apply here|].
   unfold pad,ArithmeticSuccessorCodeBounds.two_code,ArithmeticSuccessorCodeBounds.one,ArithmeticPositiveCases.constructor,unary,atom,ArithmeticPositiveCases.tag,tag_number,pair_term;
    ArithmeticSuccessorCodeBounds.literal_bound.
Qed.
Lemma spine G xs ys (len:length xs=length ys)
 (p:forall i x y,nth_error xs i=Some x->nth_error ys i=Some y->derives G(Le y(sq x))):derives G(Le(codes ys)(sq(codes xs))).
Proof. revert ys len p;induction xs as [|x xs ih];intros [|y ys] len p;try discriminate;cbn [codes].
 - apply ArithmeticPairSquaring.lower.
 - apply ArithmeticPairSquaring.changed_tag;[exact(p 0 x y eq_refl eq_refl)|].
   apply ih;[now injection len|intros i u v;exact(p(S i)u v)]. Qed.
Theorem certificate G tag xs ys (len:length xs=length ys)
 (p:forall i x y,nth_error xs i=Some x->nth_error ys i=Some y->derives G(Le y(sq x))):
 derives G(Le(node tag ys)(sq(node tag xs))).
Proof. apply ArithmeticPairSquaring.unary_bound,spine;assumption. Qed.
Print Assumptions variable.
Print Assumptions certificate.

