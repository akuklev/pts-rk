(** Physical flag-one firing with a retained abstraction in the body.
    Its innermost child can be a variable, sort or dependent product. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication Heights.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptPricedOneConversion Require Lambda.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireBody Require Account Input Resume.
From ManuscriptRetainedRoot Require Root.
From ManuscriptRetainedFire Require Intake Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition domain kind (s:env) key :=
 And (Eq key (Lambda.key (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)))
     (Leaf.leaf (s 5) kind (s 6)).
Lemma domain_ren kind s k f :
 rename_formula f (domain kind s k) = domain kind (act f s) (rn f k).
Proof. unfold domain; cbn [rename_formula]; rewrite Lambda.key_ren,Leaf.leaf_ren; reflexivity. Qed.

Theorem selected kind G e a t d W P H K v s k
 (frame:ManuscriptPricedFire.Frame.input G e a t) (head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K) (got:derives G (Selected.packet e a t d W H K v))
 (code:derives G (Eq (v 3) k)) (valid:derives G (domain kind s k)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 pose (z:=AtApplication.pool e a); pose (models:=ManuscriptPricedFire.Frame.models frame).
 pose (data:=Input.data a t d v).
 pose (shape:=transitivity _ _ _ _ code (and_left _ _ _ valid)).
 eapply (Root.from_link G W P W H W K (e 18) (e 19) (e 16) (e 17) (Succ (e 4))
  (Input.label d) kind data (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)
  (Account.operand z) (Account.operator z) _ world (and_left _ _ _ got)
  (and_left _ _ _ (and_right _ _ _ got)) (Settings.phy_raw _ _ models) (Settings.phy_pass _ _ models)
  (Input.fired _ _ _ _ _ v frame head) shape (and_right _ _ _ valid) (Input.prices _ _ _ _ _ _ _ _ _ _ world got)).
 intros J f m U R X L Y q dst cut price typed.
 rewrite AtApplication.result_ren.
 pose proof (m _ got) as packet; rewrite Selected.packet_ren in packet.
 eapply (Resume.install J (act f e) (act f a) (act f t) (act f d) (rn f W) (rn f P)
  (rn f H) (rn f K) (act f v) U R X L Y q (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame)
  (Models.move _ _ _ _ _ _ _ _ _ m world) packet dst cut typed).
 exact (Payment.at_application _ _ _ (Heights.unit _ _ _ _) price).
Qed.

Theorem from_hit G e a t A0 ca cb A b B inner_ca inner_cb domain_type body_type_value family k ep kind tail
 (frame:ManuscriptPricedFire.Frame.input G e a t)
 (literal:derives G (Leaf.literal a t A0 ca cb A b B
           (Lambda.key inner_ca inner_cb domain_type body_type_value family k) ep))
 (tag:derives G (Leaf.leaf k kind tail)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 pose (s:=fields [inner_ca;inner_cb;domain_type;body_type_value;family;k;tail] (fun _=>Zero)).
 exact (Intake.from_hit (domain kind) (domain_ren kind) (selected kind) G e a t s
  A0 ca cb A b B _ ep frame literal (and_intro _ _ _ (eq_reflexivity _ _) tag)).
Qed.
Print Assumptions from_hit.
