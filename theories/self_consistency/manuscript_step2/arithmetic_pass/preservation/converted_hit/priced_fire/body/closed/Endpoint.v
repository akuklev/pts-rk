(** Closed positive firing with one conversion on the operator and one
    conversion on the physical body certificate above its leaf. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedFireBody Require Nested.
From ManuscriptPricedPositive Require Guards.
From ManuscriptPricedNested Require Physical Signed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Theorem construct G signed e a t d C cp (input:derives G(Matrix.input e a t))
 (key:derives G(Physical.layout a t d C cp))(tags:derives G(Guards.leaves(d 6)(d 8))):
 derives G(Guards.conclusion signed e a t d).
Proof.
 apply(Signed.finish _ _ _ _ _ _ input).
 eapply(Guards.select _ _ _ _ tags);intros J lift kind actual.
 exact(ManuscriptPricedFireBody.Nested.from_hit J e a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)C(d 6)(d 7)cp kind(d 8)
  (Matrix.unpack _ _ _ _(lift _ input))(lift _ key)actual).
Qed.
Lemma deduction G signed z:derives G(Physical.inference signed z).
Proof.
 do 3 apply imp_intro;eapply construct;[apply under,under,here|apply under,here|apply here].
Qed.
Theorem universal signed:derives [] (Physical.sentence signed).
Proof. destruct signed;[do 67 apply all_intro|do 64 apply all_intro];apply deduction. Qed.
Print Assumptions construct.
Print Assumptions universal.
