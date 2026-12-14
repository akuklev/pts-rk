(** Both witnesses in the strong conclusion use the scheduled receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedPositive Require Guards.
From ManuscriptPricedNested Require Signed.
From ManuscriptRetainedOperatorRule Require Firing.
From ManuscriptRetainedOperatorClosed Require Physical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Theorem construct G signed e a t d (physical:derives G(Matrix.input e a t))
 (body:derives G(Physical.eligible(t 11))):derives G(Guards.conclusion signed e a t d).
Proof.
 apply(Signed.finish G signed e a t d physical).
 eapply(Physical.open_body _ _ _ body);intros J f move k ends good.
 rewrite AtApplication.result_ren.
 pose proof(move _ physical)as input;rewrite Matrix.input_ren in input.
 exact(Firing.from_hit J(act f e)(act f a)(act f t)(rn f(t 11))k
   (Matrix.unpack _ _ _ _ input)ends good).
Qed.
Lemma deduction G signed z:derives G(Physical.inference signed z).
Proof. do 2 apply imp_intro;eapply construct;[apply under,here|apply here]. Qed.
Theorem universal signed:derives [] (Physical.sentence signed).
Proof. destruct signed;[do 56 apply all_intro|do 53 apply all_intro];apply deduction. Qed.
Print Assumptions construct.
Print Assumptions universal.
