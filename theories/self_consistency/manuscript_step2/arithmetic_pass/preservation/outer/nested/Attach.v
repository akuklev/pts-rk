(** Install the operand proof chosen in the scheduled receiver at the
    parent's physical flag-one site. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPositiveRouting Require HitTyping Principal RoundBudget.
From ManuscriptHitSite Require Physical.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptHitCommon Require Edge.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPricedReturn Require AtApplication Judgment.
From ManuscriptPricedFire Require Frame.
From ManuscriptConversionCaller Require Caller.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Record parent G e a t:Type:={
 models:derives G(HitTyping.models e);
 funding:derives G(RoundBudget.funding e);
 firing:Frame.hit G e a t;
 operator:derives G(Frame.fn e a t);
 operator_price:derives G(Composition.ticket(e 20)(a 9)(t 11))
}.
Lemma move G J f e a t(m:TypingViews.moves G J f)(p:parent G e a t):parent J(act f e)(act f a)(act f t).
Proof.
 destruct p as [model funds site op paid];constructor.
 - pose proof(m _ model)as h;rewrite HitTyping.models_ren in h;exact h.
 - pose proof(m _ funds)as h;rewrite Physical.funds_ren in h;exact h.
 - eapply Physical.move;[exact m|exact site].
 - pose proof(m _ op)as h;unfold Frame.fn,HitTyping.pair in h;rewrite Result.pair_ren,Principal.product_ren in h;exact h.
 - exact(m _ paid).
Qed.

Definition choice (e a t:env):=Judgment.judgment(e 6)(e 7)(e 8)(e 9)(a 0)(a 1)(a 2)
  (t 4)(t 5)(a 5)(a 11)(e 20)(a 10).
Lemma choice_ren e a t f:rename_formula f(choice e a t)=choice(act f e)(act f a)(act f t).
Proof. apply Judgment.judgment_ren. Qed.

Theorem run G e a t l r ep (p:parent G e a t)(chosen:derives G(choice e a t))
 (forward:derives G(Edge.rows(e 6)(e 7)(a 0)(a 8)(t 4)l r ep))
 (edge_price:derives G(Composition.ticket(e 20)(a 10)ep)):derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 eapply Judgment.read;[exact chosen|];intros J f m q price paired.
 rewrite AtApplication.result_ren.
 pose(u:=act f t).
 pose(v:=Frame.wires(u 0)(u 1)(u 2)(u 3)(u 4)(u 5)(u 6)(u 7)(u 8)(u 9)(u 10)(u 11)q(rn f l)(rn f r)(rn f ep)).
 destruct(move _ _ _ _ _ _ m p)as [model funds site op paid].
 apply(Caller.from_hit J(act f e)(act f a)v).
 constructor;try first[exact model|exact funds|exact site|exact op|exact paid|exact paired|exact price|exact(m _ edge_price)].
 pose proof(m _ forward)as h;unfold Edge.rows,Edge.code,Edge.tree in h;cbn [rename_formula]in h;
 rewrite !fact_rename in h;exact h.
Qed.
Print Assumptions run.
