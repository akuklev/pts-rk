(** A conversion at the operator and a second genuine conversion on its
    body. The two signed certificates and the processed operand are arbitrary. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallCongruence.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication Shell.
From ManuscriptPricedOneConversion Require Pinned.
From ManuscriptPricedFire Require Exposure Frame.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedFireBody Require Generate Rule.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma family_equal G C B B0 k ep (same:derives G(Eq B B0)):
 derives G(Eq(Shell.key C B k ep)(Shell.key C B0 k ep)).
Proof. do 2(apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|]).
 apply ArithmeticCallCongruence.pair_equal;[exact same|apply eq_reflexivity]. Qed.
Lemma pinned G e a t d W P H K B C k cp kind tail (s:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d)(world:Receiver.worlds G W P H K)
 (got:derives G(Leaf.packet e a t d W H K B(Shell.key C B k cp)))(tag:derives G(Leaf.leaf k kind tail)):
 derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply(Pinned.read _ _ _ _ _ _ _ _ _ _ _ got);intros J f m v rows code family.
 rewrite AtApplication.result_ren;rewrite Shell.key_ren in code.
 pose proof(m _ tag)as short;rewrite Leaf.leaf_ren in short.
 exact(Rule.selected J(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f P)(rn f H)(rn f K)v
  (rn f C)(rn f k)(rn f cp)kind(rn f tail)(ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)
  (Exposure.move _ _ _ _ _ m head)(Models.move _ _ _ _ _ _ _ _ _ m world)rows
  (transitivity _ _ _ _ code(family_equal _ _ _ _ _ _(symmetry _ _ _ family))) short).
Qed.
Theorem from_head G e a t d A0 ca cb A b B C k ep cp kind tail (s:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d)(literal:derives G(Leaf.literal a t A0 ca cb A b B(Shell.key C B k cp)ep))
 (tag:derives G(Leaf.leaf k kind tail)):derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply(Generate.visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ s head literal).
 intros J f m W P H K world got;rewrite AtApplication.result_ren;rewrite Shell.key_ren in got.
 pose proof(m _ tag)as short;rewrite Leaf.leaf_ren in short.
 exact(pinned _ _ _ _ _ _ _ _ _ _ _ _ _ kind _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)
  (Exposure.move _ _ _ _ _ m head)world got short).
Qed.
Theorem from_hit G e a t A0 ca cb A b B C k ep cp kind tail (s:ManuscriptPricedFire.Frame.input G e a t)
 (literal:derives G(Leaf.literal a t A0 ca cb A b B(Shell.key C B k cp)ep))
 (tag:derives G(Leaf.leaf k kind tail)):derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply(Exposure.open_site _ _ _ _ _ s);intros J f m d head;rewrite AtApplication.result_ren.
 pose proof(m _ literal)as l;rewrite Leaf.literal_ren,Shell.key_ren in l.
 pose proof(m _ tag)as h;rewrite Leaf.leaf_ren in h.
 exact(from_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kind _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m s)head l h).
Qed.
Print Assumptions from_hit.
