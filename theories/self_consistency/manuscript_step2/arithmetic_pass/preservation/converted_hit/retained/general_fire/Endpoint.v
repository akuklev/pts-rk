(** Positive selection at the caller's classifier for an arbitrary number
    of retained body binders. The strong sentence supplies the forward
    equation in the same scheduled six-rule table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptPricedPositive Require Guards.
From ManuscriptPricedNested Require Signed.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedFire Require Intake.
From ManuscriptRetainedGeneralFire Require Select Physical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.

Theorem from_hit G e a t M A0 ca cb A b B k ep (frame:ManuscriptPricedFire.Frame.input G e a t)
 (literal:derives G (Leaf.literal a t A0 ca cb A b B k ep)) (valid:derives G (Domain.good M k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 refine (Intake.from_hit (fun s key=>Domain.good (s 0) key) _ _ G e a t (fun _=>M)
   A0 ca cb A b B k ep frame literal valid).
 - intros; apply Domain.good_ren.
 - intros J ej aj tj d W P H K v s code site head world got same good.
   exact (Select.at_rows _ _ _ _ _ _ _ _ _ _ _ site head world got (Domain.transport _ _ _ _ (symmetry _ _ _ same) good)).
Qed.

Theorem construct G signed e a t d (input:derives G (Matrix.input e a t))
 (layout:derives G (Guards.layout a t d)) (body:derives G (Domain.good (d 8) (d 6))) :
 derives G (Guards.conclusion signed e a t d).
Proof.
 apply (Signed.finish G signed e a t d input).
 exact (from_hit G e a t (d 8) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)
  (Matrix.unpack _ _ _ _ input) layout body).
Qed.
Lemma deduction G signed z : derives G (Physical.inference signed z).
Proof. do 3 apply imp_intro; eapply construct; [apply under,under,here|apply under,here|apply here]. Qed.
Theorem universal signed : derives [] (Physical.sentence signed).
Proof. destruct signed; [do 65 apply all_intro|do 62 apply all_intro];apply deduction. Qed.
Print Assumptions from_hit.
Print Assumptions universal.
