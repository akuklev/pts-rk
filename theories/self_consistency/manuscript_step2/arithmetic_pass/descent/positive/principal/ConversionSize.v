(** A written conversion pays for a transitivity link independently of
    the number of conversions preceding it. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticTreeDeductions ArithmeticStructuralCallBounds
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem composed G A B p e t (small:derives G(Le t p)):
 derives G(Le(binary ETrans t e)(node CConversion[A;B;p;e])).
Proof.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticTreeDeductions.numeral_order;cbn;lia|].
 eapply transitive with(t:=codes[p;e]).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[exact small|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
 - eapply transitive with(t:=codes[B;p;e]);apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Print Assumptions composed.
