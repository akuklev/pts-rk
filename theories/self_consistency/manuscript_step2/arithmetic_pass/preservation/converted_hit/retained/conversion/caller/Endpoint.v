(** Both witnesses in the strong conclusion use the scheduled receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedPositive Require Guards.
From ManuscriptPricedNested Require Signed.
From ManuscriptConversionCaller Require Physical Caller.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Theorem construct G signed e a t d (physical:derives G(Matrix.input e a t)):
 derives G(Guards.conclusion signed e a t d).
Proof. apply(Signed.finish G signed e a t d physical); exact(Caller.from_hit _ _ _ _ (Matrix.unpack _ _ _ _ physical)). Qed.

Local Lemma deduction G signed z:derives G(Physical.inference signed z).
Proof. apply imp_intro;apply construct,here. Qed.
Theorem universal signed:derives [] (Physical.sentence signed).
Proof. destruct signed;[do 56 apply all_intro|do 53 apply all_intro];apply deduction. Qed.
Print Assumptions construct.
Print Assumptions universal.
