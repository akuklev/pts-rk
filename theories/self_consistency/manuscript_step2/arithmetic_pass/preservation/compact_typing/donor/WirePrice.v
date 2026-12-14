(** Price erasure of a processed wire bounded by the double exponential of
    its input Scope width. The physical Scope address pays for the constant. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNumeralExponent
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticSuccessorDeductions ArithmeticProductComparison ArithmeticNumeralDeductions ArithmeticEquality.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptCompactDonor Require Processed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Theorem priced G z S n s t(scope:derives G(RawViews.sc z S n s))
 (wire:derives G(Le t(Exp(Exp z)))):derives G(Le(amb t)(Exp(Exp(Exp z)))).
Proof.
 pose(e:=Exp z);pose(q:=Exp e).
 assert(five:derives G(Le(numeral 5)e)).
 { eapply transitive;[exact(ArithmeticNumeralDeductions.order 16 5 ltac:(lia) G)|].
   eapply transitive;[apply (ArithmeticDigitBounds.extend_left G s)|].
   eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_lower|].
   eapply transitive;[exact(Processed.field_price G z S Scope[n;s] 1 s eq_refl scope)|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. }
 assert(double:derives G(Le(Succ q)(Exp(Succ e)))).
 { eapply right_equality;[apply symmetry,arithmetic,exponent_successor|].
   eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticDigitBounds.positive. }
 assert(literal:derives G(Le(numeral 16)(Exp(numeral 4)))).
 { exact(left_equality _ _ _ _ (ArithmeticNumeralExponent.power 4 G)(reflexive _ _)). }
 eapply transitive;[exact(ArithmeticNumericSlack.ambient_monotone _ _ _ wire)|].
 eapply transitive;[exact(ArithmeticProductComparison.monotone _ _ _ _ _ literal double)|].
 eapply left_equality;[apply ArithmeticExponentLaws.sum|];apply ArithmeticExponentLaws.monotone.
 eapply left_equality with(s:=Add(numeral 5)e).
 - eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,arithmetic,addition_successor].
 - eapply transitive;[exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ five(reflexive G e))|].
   eapply left_equality;[apply arithmetic,exponent_successor|apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.lower].
Qed.
Print Assumptions priced.
