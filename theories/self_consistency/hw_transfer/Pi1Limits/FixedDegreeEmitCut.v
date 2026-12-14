(** The family of the successor arrow is a weakened closed term. Write
    every clause of its actual substitution for an arbitrary closed
    object-wire operand, using the same physical shift under each binder. *)
From Equations Require Import Equations.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticSubstitutionBinaryConstructors
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticNumeralDeductions.
From Pi1Limits Require Export FixedDegreeQuoteSyntax.

Lemma same_number n (t:Term nat n) : forall m (f:Fin n->Fin m),
 (forall i,fin_number(f i)=fin_number i) -> encode_term(rename f t)=encode_term t.
Proof.
 induction t; intros m rho agree; cbn [rename encode_term];
 try rewrite IHt1 by assumption; try rewrite IHt2 by assumption; try rewrite agree; try reflexivity.
 all: rewrite IHt2; [reflexivity|intro i; dependent elimination i; [reflexivity|cbn [weak fin_match fin_number eq_rect]; now rewrite agree]].
Qed.
Lemma raised_wire (A:expr 0) : SixCode.wire(ren fsucc A)=SixCode.wire A.
Proof.
 unfold SixCode.wire;rewrite full_ren,same_number;[reflexivity|intros i;inversion i].
Qed.

Definition ask n u {k}(t:Term nat k):=invoke Substitute
 [numeral n;u;AgreementNames.quoted_term t;AgreementNames.quoted_term t].
Fixpoint fee {n}(t:Term nat n)u := Add (ask n u t) (match t with
 | 𝓤 i => RawServices.price(RawServices.natural i)
 | Syntax.var i => RawServices.price(RawServices.natural(fin_number i))
 | Π A B => Add(fee A u)(fee B u)
 | Syntax.lam A b => Add(fee A u)(fee b u)
 | Syntax.app f v => Add(fee f u)(fee v u) end).

Definition cut {n}(t:Term nat n) : forall G W R u,
 derives G(model W R(Succ W)) -> derives G(Le(fee t u)W) ->
 derives G(fact R(Succ W)Code[u]) -> derives G(fact R(Succ W)Shift[Zero;u;u]) ->
 derives G(fact R(Succ W)Substitute[numeral n;u;AgreementNames.quoted_term t;AgreementNames.quoted_term t]).
Proof.
 induction t as [n i|n A ih B ib|n i|n A ih B ib|n f ih v ib];intros G W R u m fit code shift.
 - eapply (ArithmeticSubstitutionConstructors.copy G false);[exact m|exact code|
   exact(RawServices.issue(RawServices.natural i)_ _ _ m (RawServices.right _ _ _ _ fit))|
   apply eq_reflexivity|exact(RawServices.left _ _ _ _ fit)].
 - eapply (ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ _ _ u);[exact m|exact shift|
   eapply ih;[exact m|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   eapply ib;[exact m|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   exact(RawServices.left _ _ _ _ fit)].
 - eapply (ArithmeticSubstitutionConstructors.copy G true);[exact m|exact code|
   exact(RawServices.issue(RawServices.natural(fin_number i))_ _ _ m (RawServices.right _ _ _ _ fit))|
   exact(ArithmeticNumeralDeductions.order n _ (CodeSubstitution.fin_number_bound i) G)|exact(RawServices.left _ _ _ _ fit)].
 - eapply (ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.LamNode _ _ _ _ u);[exact m|exact shift|
   eapply ih;[exact m|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   eapply ib;[exact m|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   exact(RawServices.left _ _ _ _ fit)].
 - eapply (ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ _ _ u);[exact m|apply eq_reflexivity|
   eapply ih;[exact m|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   eapply ib;[exact m|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact shift]|
   exact(RawServices.left _ _ _ _ fit)].
Defined.
Print Assumptions cut.
