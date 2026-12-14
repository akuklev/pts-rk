(** Inspect the tag on the inner abstraction's child. The three typing
    branches share one continuation for the optional forward parent row. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedPositive Require Guards.
From ManuscriptPricedNested Require Signed.
From ManuscriptRetainedClosed Require Physical.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.

Lemma cases G signed e a t d inner (input:derives G(Matrix.input e a t))
 (layout:derives G(Physical.layout a t d inner))(tags:derives G(Guards.leaves(d 6)(d 8)))
 (run:forall J kind,ManuscriptPricedFire.Frame.input J e a t->
  derives J(Physical.layout a t d inner)->derives J(Leaf.leaf(d 6)kind(d 8))->
  derives J(AtApplication.result e a(t 6)(t 7))):
 derives G(Guards.conclusion signed e a t d).
Proof.
 apply(Signed.finish _ _ _ _ _ _ input).
 eapply(Guards.select _ _ _ _ tags);intros J lift kind actual.
 exact(run J kind(Matrix.unpack _ _ _ _(lift _ input))(lift _ layout)actual).
Qed.
Print Assumptions cases.
