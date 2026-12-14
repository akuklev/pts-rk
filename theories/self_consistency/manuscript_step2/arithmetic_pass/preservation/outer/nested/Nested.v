(** The retained application is the actual operand of the firing
    application, including its old key, label wire and physical count. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame.
From ManuscriptOuterRetained Require Site Endpoint.
From ManuscriptOuterSubject Require Endpoint.
From ManuscriptOuterNested Require Attach.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation ap:=TypingProgram.ap.

(** a and t describe the retained child.  b and u supply just the
    remaining original and physical registers of the enclosing application. *)
Definition parent (a b:env):env:=
 fields[a 0;a 1;a 2;b 3;b 4;a 14;b 6;b 7;ap(a 7)(a 8);b 9;
   HitTyping.app_cert a;a 12;b 12;b 13;b 14](fun _=>Zero).
Definition wires (t u:env):env:=
 Frame.wires(u 0)(ap(t 0)(t 1))(u 2)(u 3)(t 6)(t 7)(u 6)(u 7)(u 8)(t 10)(u 10)(u 11)
   Zero Zero Zero Zero.

Theorem from_site G e a t b u l g ef (child:Site.input G e a t)
 (op:derives G(Edge.rows(e 6)(e 7)(a 0)(a 7)(t 2)l g ef))
 (paid:derives G(Composition.ticket(e 20)(a 9)ef))
 (firing:Frame.hit G e(parent a b)(wires t u))
 (parent_op:derives G(Frame.fn e(parent a b)(wires t u)))
 (parent_price:derives G(Composition.ticket(e 20)(b 9)(u 11))):
 derives G(AtApplication.result e(parent a b)(u 6)(u 7)).
Proof.
 pose(A:=parent a b);pose(P:=wires t u).
 pose(site:=Attach.Build_parent G e A P(Site.models child)(Site.funding child)firing parent_op parent_price).
 assert(chosen:derives G(Attach.choice e A P))by(exact(ManuscriptOuterRetained.Endpoint.from_site G e a t child)).
 eapply(ManuscriptOuterSubject.Endpoint.read G e a t l g ef child op paid).
 intros J f m ep rows ticket;rewrite AtApplication.result_ren.
 pose proof(m _ chosen)as q;rewrite Attach.choice_ren in q.
 exact(Attach.run J(act f e)(act f A)(act f P)_ _ ep(Attach.move _ _ _ _ _ _ m site)q rows ticket).
Qed.
Print Assumptions from_site.
