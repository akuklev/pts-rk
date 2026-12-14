(** An arbitrary processed operator can carry any number of conversions.
    Generation supplies the literal body key used in both alternatives. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireClosed Require Matrix.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedGeneralFire Require Select.
From ManuscriptRetainedDispatch Require Site Split.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation frame:=ManuscriptPricedFire.Frame.input.
Definition result:=Site.result.
Theorem from_hit G e a t(s:frame G e a t):derives G(result e a t).
Proof.
 apply(Split.from_hit Site.test Site.action);[|exact s].
 intros J ee aa tt d W P H K v site head world data good.
 exact(Select.at_rows _ _ _ _ _ _ _ _ _ _ (v 3) site head world data good).
Qed.
Theorem at_generated G e a t d W P H K v (s:frame G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(got:derives G(Selected.packet e a t d W H K v)):
 derives G(Or(AtApplication.result e a(t 6)(t 7))
  (And(Selected.packet e a t d W H K v)(Not(Domain.good(v 3)(v 3))))).
Proof.
 eapply or_elim;[exact(classical G(Domain.good(v 3)(v 3)))| |].
 - apply or_left;eapply(Select.at_rows _ e a t d W P H K v(v 3)).
   + exact(Matrix.unpack _ _ _ _(under _ _ _ (Matrix.pack _ _ _ _ s))).
   + destruct head;constructor;apply under;assumption.
   + destruct world;constructor;apply under;assumption.
   + exact(under _ _ _ got).
   + apply here.
 - apply or_right,and_intro;[exact(under _ _ _ got)|apply here].
Qed.
Print Assumptions from_hit.
Print Assumptions at_generated.
