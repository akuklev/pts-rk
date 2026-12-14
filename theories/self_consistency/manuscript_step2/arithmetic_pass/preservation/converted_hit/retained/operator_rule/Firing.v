(** Follow the conversions of the processed operator to its physical
    abstraction. Select the body certificate named by slot five there. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedOneConversion Require Pinned.
From ManuscriptRetainedOperator Require Ends.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedGeneralFire Require Select.
From ManuscriptRetainedOperatorFire Require Witness Generation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation frame := ManuscriptPricedFire.Frame.input.

Lemma at_body G e a t d W P H K B M k (site:frame G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (packet:derives G (Leaf.packet e a t d W H K B k))
 (good:derives G (Domain.good M k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (ManuscriptPricedOneConversion.Pinned.read _ _ _ _ _ _ _ _ _ _ _ packet).
 intros J f m v rows body family; rewrite AtApplication.result_ren.
 pose proof (m _ good) as valid; rewrite Domain.good_ren in valid.
 exact (Select.at_rows J (act f e) (act f a) (act f t) (act f d)
  (rn f W) (rn f P) (rn f H) (rn f K) v (rn f M)
  (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site) (Exposure.move _ _ _ _ _ m head)
  (Models.move _ _ _ _ _ _ _ _ _ m world) rows
  (Domain.transport _ _ _ _ (symmetry _ _ _ body) valid)).
Qed.

Definition generated e a t d W H K k :=
 Witness.result (Exposure.source e a d) (Exposure.call a t) W H K (AtApplication.pool e a) k.

Lemma generate G e a t d W P H K M k (site:frame G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (room:derives G (Le (Exposure.width e a) W)) (ends:derives G (Ends.at_ M (t 11) k)) :
 derives G (generated e a t d W H K k).
Proof.
 pose (models:=ManuscriptPricedFire.Frame.models site).
 pose (fired:=ManuscriptPricedFire.Frame.fired site).
 pose (orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ fired).
 pose (prices:=ManuscriptPricedFire.Frame.prices _ _ _ _ site).
 unfold generated.
 apply (ManuscriptRetainedOperatorFire.Generation.from_models G (Exposure.source e a d) (Exposure.call a t)
   (AtApplication.pool e a) W P H K M k).
 - exact (Settings.raw _ _ models).
 - exact (and_intro _ _ _ (Settings.dest_typing _ _ models) (Settings.dest_labels _ _ models)).
 - exact (TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (ManuscriptPricedFire.Frame.operator site) (Exposure.full head) (Exposure.marks head)).
 - exact (ManuscriptPricedFire.Frame.operand site).
 - exact (Settings.original _ _ models _ _ (orig 0 _ _ eq_refl)).
 - exact (Settings.original _ _ models _ _ (orig 1 _ _ eq_refl)).
 - exact (ManuscriptHitPricedStart.Endpoint.member _ _ (ManuscriptHitPricedStart.Endpoint.data a (t 2) (t 4) (t 11) (t 12) Zero (t 15)) 20 _ eq_refl prices).
 - exact (ManuscriptHitPricedStart.Endpoint.member _ _ (ManuscriptHitPricedStart.Endpoint.data a (t 2) (t 4) (t 11) (t 12) Zero (t 15)) 21 _ eq_refl prices).
 - exact (ManuscriptHitPricedStart.Endpoint.member _ _ (ManuscriptHitPricedStart.Endpoint.data a (t 2) (t 4) (t 11) (t 12) Zero (t 15)) 16 _ eq_refl prices).
 - exact world.
 - exact room.
 - exact ends.
Qed.

Lemma in_world G e a t d W P H K M k (site:frame G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (room:derives G (Le (Exposure.width e a) W))
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (Domain.good M k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 pose (got:=generate _ _ _ _ _ _ _ _ _ _ _ site head world room ends).
 eapply (Witness.read _ _ _ _ _ _ _ _ _ got).
 intros J f m B cap packet; rewrite AtApplication.result_ren.
 pose proof (m _ good) as valid; rewrite Domain.good_ren in valid.
 exact (at_body J (act f e) (act f a) (act f t) (act f d)
  (rn f W) (rn f P) (rn f H) (rn f K) B (rn f M) (rn f k)
  (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site) (Exposure.move _ _ _ _ _ m head)
  (Models.move _ _ _ _ _ _ _ _ _ m world) packet valid).
Qed.

Lemma exposed G e a t d M k (site:frame G e a t) (head:Exposure.exposed G t d)
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (Domain.good M k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Receiver.allocate G (Exposure.width e a)); intros J f m P H K rp hp kp world.
 rewrite AtApplication.result_ren; rewrite Exposure.width_ren in world.
 pose proof (m _ ends) as terminal; rewrite Ends.at_ren in terminal.
 pose proof (m _ good) as valid; rewrite Domain.good_ren in valid.
 eapply (in_world J (act f e) (act f a) (act f t) (act f d) _ P H K (rn f M) (rn f k)
  (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site) (Exposure.move _ _ _ _ _ m head)
  world (reflexive _ _) terminal valid).
Qed.

Theorem from_hit G e a t M k (site:frame G e a t)
 (ends:derives G (Ends.at_ M (t 11) k)) (good:derives G (Domain.good M k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Exposure.open_site _ _ _ _ _ site); intros J f m d head.
 rewrite AtApplication.result_ren.
 pose proof (m _ ends) as terminal; rewrite Ends.at_ren in terminal.
 pose proof (m _ good) as valid; rewrite Domain.good_ren in valid.
 exact (exposed _ _ _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site)
   head terminal valid).
Qed.
Print Assumptions from_hit.
