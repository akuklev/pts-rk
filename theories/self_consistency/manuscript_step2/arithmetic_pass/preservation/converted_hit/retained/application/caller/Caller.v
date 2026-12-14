(** The selected body is processed in the receiver of the original firing
    application. Selection returns the ticket at that application's price. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure.
From ManuscriptRetainedOperator Require Ends.
From ManuscriptApplicationDomain Require Domain.
From ManuscriptApplicationSelect Require Select.
From ManuscriptApplicationCaller Require Generation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Local Lemma in_world G e a t d W P H K M k (site:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (room:derives G (Le (Exposure.width e a) W))
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (ManuscriptApplicationDomain.Domain.good M k)):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Generation.with_rows _ _ _ _ _ _ _ _ _ _ _ _ site head world room ends good).
 intros J f m v rows valid; rewrite AtApplication.result_ren.
 exact (ManuscriptApplicationSelect.Select.at_rows _ _ _ _ _ _ _ _ _ v _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site)
   (Exposure.move _ _ _ _ _ m head) (Models.move _ _ _ _ _ _ _ _ _ m world) rows valid).
Qed.

Local Lemma exposed G e a t d M k (site:ManuscriptPricedFire.Frame.input G e a t) (head:Exposure.exposed G t d)
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (ManuscriptApplicationDomain.Domain.good M k)):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Receiver.allocate G (Exposure.width e a)); intros J f m P H K _ _ _ world.
 rewrite AtApplication.result_ren; rewrite Exposure.width_ren in world.
 pose proof (m _ ends) as terminal; rewrite Ends.at_ren in terminal.
 pose proof (m _ good) as valid; rewrite ManuscriptApplicationDomain.Domain.good_ren in valid.
 exact (in_world _ _ _ _ _ _ P H K _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site)
   (Exposure.move _ _ _ _ _ m head) world (reflexive _ _) terminal valid).
Qed.

Theorem from_hit G e a t M k (site:ManuscriptPricedFire.Frame.input G e a t)
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (ManuscriptApplicationDomain.Domain.good M k)):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Exposure.open_site _ _ _ _ _ site); intros J f m d head.
 rewrite AtApplication.result_ren.
 pose proof (m _ ends) as terminal; rewrite Ends.at_ren in terminal.
 pose proof (m _ good) as valid; rewrite ManuscriptApplicationDomain.Domain.good_ren in valid.
 exact (exposed _ _ _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site) head terminal valid).
Qed.
Print Assumptions from_hit.
