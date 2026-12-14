(** Recover the particular body key and principal classifier written inside
    the converted lambda.  Later conversions on the body use both identities. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedOneConversion Require SourceExact Pinned.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem visit G e a t d A0 ca cb A b B k ep Z (s:ManuscriptPricedFire.Frame.input G e a t)(head:Exposure.exposed G t d)
 (literal:derives G(ManuscriptPricedFireOne.Leaf.literal a t A0 ca cb A b B k ep))
 (use:forall J f,TypingViews.moves G J f->forall W P H K,
  Receiver.worlds J W P H K->
  derives J(ManuscriptPricedFireOne.Leaf.packet(act f e)(act f a)(act f t)(act f d) W H K (rn f B)(rn f k))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(M:=ManuscriptPricedFire.Frame.models s);pose(site:=ManuscriptPricedFire.Frame.fired s).
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
 pose(price:=ManuscriptPricedFire.Frame.prices _ _ _ _ s);pose(bank:=ManuscriptPricedFire.Frame.bank e).
 pose(operator:=TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ManuscriptPricedFire.Frame.operator s)(Exposure.full head)(Exposure.marks head)).
 eapply(SourceExact.from_children G (Exposure.source e a d)(Exposure.call a t)bank bank(e 2)(e 3)(AtApplication.pool e a)
 A0 ca cb A b B k ep _ (Settings.raw _ _ M)
 (ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M operator)
 (ManuscriptPricedFire.Frame.at_bank _ _ _ _ _ _ _ _ _ _ M(ManuscriptPricedFire.Frame.operand s))
 (Settings.original _ _ M _ _(orig 0 _ _ eq_refl))(Settings.original _ _ M _ _(orig 1 _ _ eq_refl))
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 20 _ eq_refl price)
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 21 _ eq_refl price)
 (Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 16 _ eq_refl price)literal).
 intros J f m P H K W _ _ _ world got.
 exact(use J f m W P H K world got).
Qed.
Print Assumptions visit.
