(** Close the physical retained-abstraction firing rule in object EA. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedPositive Require Guards.
From ManuscriptRetainedFire Require Endpoint.
From ManuscriptRetainedClosed Require Physical Dispatch.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem construct G signed e a t d inner (input:derives G(Matrix.input e a t))
 (key:derives G(Physical.layout a t d inner))(tag:derives G(Guards.leaves(d 6)(d 8))):
 derives G(Guards.conclusion signed e a t d).
Proof.
 apply(Dispatch.cases _ _ _ _ _ _ _ input key tag);intros J kind frame actual leaf.
 exact(ManuscriptRetainedFire.Endpoint.from_hit J e a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)
  (inner 0)(inner 1)(inner 2)(inner 3)(inner 4)(d 6)(d 7)kind(d 8)frame actual leaf).
Qed.
Lemma deduction G signed z:derives G(Physical.inference signed z).
Proof.
 do 3 apply imp_intro;eapply construct;[apply under,under,here|apply under,here|apply here].
Qed.
Theorem universal signed:derives [] (Physical.sentence signed).
Proof. destruct signed;[do 70 apply all_intro|do 67 apply all_intro];apply deduction. Qed.
Print Assumptions construct.
Print Assumptions universal.
