(** Route the certificate in slot five of the processed abstraction to its
    selection rule.  The PTS classifier of the final result is fixed by
    the original application. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedOneConversion Require Pinned.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireBody Require Generate.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Section FromBody.
 Variable domain : env -> term -> formula.
 Variable domain_ren : forall s k f, rename_formula f (domain s k) = domain (act f s) (rn f k).
 Variable select_body : forall G e a t d W P H K v s k,
   ManuscriptPricedFire.Frame.input G e a t -> Exposure.exposed G t d -> Receiver.worlds G W P H K ->
   derives G (Selected.packet e a t d W H K v) -> derives G (Eq (v 3) k) ->
   derives G (domain s k) -> derives G (AtApplication.result e a (t 6) (t 7)).

 Lemma pinned G e a t d W P H K s B k
   (frame:ManuscriptPricedFire.Frame.input G e a t) (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
   (got:derives G (Leaf.packet e a t d W H K B k)) (valid:derives G (domain s k)) :
   derives G (AtApplication.result e a (t 6) (t 7)).
 Proof.
  eapply (Pinned.read _ _ _ _ _ _ _ _ _ _ _ got); intros J f m v rows code family.
  rewrite AtApplication.result_ren.
  pose proof (m _ valid) as ok; rewrite domain_ren in ok.
  exact (select_body J (act f e) (act f a) (act f t) (act f d) (rn f W) (rn f P)
    (rn f H) (rn f K) v (act f s) (rn f k) (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame)
    (Exposure.move _ _ _ _ _ m head) (Models.move _ _ _ _ _ _ _ _ _ m world) rows code ok).
 Qed.

 Lemma exposed G e a t d s A0 ca cb A b B k ep (frame:ManuscriptPricedFire.Frame.input G e a t)
   (head:Exposure.exposed G t d) (literal:derives G (Leaf.literal a t A0 ca cb A b B k ep))
   (valid:derives G (domain s k)) : derives G (AtApplication.result e a (t 6) (t 7)).
 Proof.
  eapply (Generate.visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame head literal).
  intros J f m W P H K world got; rewrite AtApplication.result_ren.
  pose proof (m _ valid) as ok; rewrite domain_ren in ok.
  exact (pinned _ _ _ _ _ _ _ _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame)
    (Exposure.move _ _ _ _ _ m head) world got ok).
 Qed.

 Theorem from_hit G e a t s A0 ca cb A b B k ep (frame:ManuscriptPricedFire.Frame.input G e a t)
   (literal:derives G (Leaf.literal a t A0 ca cb A b B k ep)) (valid:derives G (domain s k)) :
   derives G (AtApplication.result e a (t 6) (t 7)).
 Proof.
  eapply (Exposure.open_site _ _ _ _ _ frame); intros J f m d head; rewrite AtApplication.result_ren.
  pose proof (m _ literal) as key; rewrite Leaf.literal_ren in key.
  pose proof (m _ valid) as ok; rewrite domain_ren in ok.
  exact (exposed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame) head key ok).
 Qed.
End FromBody.
Print Assumptions from_hit.
