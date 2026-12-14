(** Replace the distinguished outer variable in a fixed standard family.
    The replacement is an object term and can encode a nonstandard numeral. *)
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticSubstitutionBinaryConstructors
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticNumeralDeductions ArithmeticAdditionOrder.
From Pi1Limits Require Export FixedDegreeEmitCircuit.
Local Abbreviation wire:=AgreementNames.quoted_term.
Local Abbreviation natrow:=RawServices.natural.
Fixpoint image {n}(t:Term nat n)(k:nat)(u:term):term:=
 match t with
 | 𝓤 a=>unary TSort(nc a)
 | Syntax.var i=>if Nat.eqb(fin_number i)k then u else unary TVar(nc(fin_number i))
 | Π a b=>binary TPi(image a k u)(image b (S k) u)
 | Syntax.lam a b=>binary TLam(image a k u)(image b (S k) u)
 | Syntax.app a b=>binary TApp(image a k u)(image b k u) end.
Definition address {n}(t:Term nat n) k u:=invoke Substitute[numeral k;u;wire t;image t k u].
Fixpoint room {n}(t:Term nat n)(k:nat)(u:term):term:=Add(address t k u)(match t with
 |𝓤 a=>RawServices.price(natrow a)
 |Syntax.var i=>RawServices.price(natrow(fin_number i))
 |Π a b=>Add(room a k u)(room b(S k)u)
 |Syntax.lam a b=>Add(room a k u)(room b(S k)u)
 |Syntax.app a b=>Add(room a k u)(room b k u) end).
Lemma fill {n}(t:Term nat n):forall k, n=S k->forall G W R u,
 derives G(model W R(Succ W))->derives G(Le(room t k u)W)->
 derives G(fact R(Succ W)Code[u])->derives G(fact R(Succ W)Shift[Zero;u;u])->
 derives G(fact R(Succ W)Substitute[numeral k;u;wire t;image t k u]).
Proof.
 induction t as [n a|n a ih b ib|n i|n a ih b ib|n a ih b ib];intros k dep G W R u raw fit code lift.
 - apply(ArithmeticSubstitutionConstructors.copy G false W R (numeral k)u(nc a)(numeral a)raw code
   (RawServices.issue(natrow a)_ _ _ raw(RawServices.right _ _ _ _ fit))(eq_reflexivity _ _)(RawServices.left _ _ _ _ fit)).
 - eapply(ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ _ _ u);[exact raw|exact lift|
   apply ih;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   apply (ib (S k));[congruence|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   exact(RawServices.left _ _ _ _ fit)].
 - pose proof(RawServices.issue(natrow(fin_number i))_ _ _ raw(RawServices.right _ _ _ _ fit)) as N.
   pose proof(RawServices.left _ _ _ _ fit) as bound.
   unfold address in bound;cbn [image] in bound|-*.
   destruct(Nat.eqb(fin_number i)k)eqn:eq.
   + apply PeanoNat.Nat.eqb_eq in eq;subst k;eapply ArithmeticSubstitutionConstructors.selected;eassumption.
   + apply PeanoNat.Nat.eqb_neq in eq;apply(ArithmeticSubstitutionConstructors.copy G true W R(numeral k)u(nc(fin_number i))(numeral(fin_number i))raw code N);
     [exact(ArithmeticNumeralDeductions.order k (S(fin_number i)) ltac:(pose proof(CodeSubstitution.fin_number_bound i);lia) G)|exact bound].
 - eapply(ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.LamNode _ _ _ _ u);[exact raw|exact lift|
   apply ih;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   apply (ib (S k));[congruence|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   exact(RawServices.left _ _ _ _ fit)].
 - eapply(ArithmeticSubstitutionConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ _ _ u);[exact raw|apply eq_reflexivity|
   apply ih;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   apply ib;[exact dep|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ fit))|exact code|exact lift]|
   exact(RawServices.left _ _ _ _ fit)].
Qed.
Lemma image_mono {n}(t:Term nat n):forall k G u V, derives G(Le u V)->derives G(Le(image t k u)(image t k V)).
Proof.
 induction t;intros k G u V money;cbn [image];try apply reflexive;
 try (destruct Nat.eqb;[exact money|apply reflexive]);
 match goal with |-derives _ (Le(binary ?tag ?a ?b)(binary _ ?x ?y))=>
 apply(term_mono(binary tag (Var 0)(Var 1)) G (RoundLogic.fields[a;b](fun _=>u))(RoundLogic.fields[x;y](fun _=>V)));
 intros [|[|j]];first[apply IHt1,money|apply IHt2,money|exact money] end.
Qed.
Lemma room_mono {n}(t:Term nat n):forall k G u V, derives G(Le u V)->derives G(Le(room t k u)(room t k V)).
Proof.
 induction t;intros k G u V money;cbn [room];apply ArithmeticAdditionOrder.monotone;try apply reflexive;
 try(apply ArithmeticAdditionOrder.monotone;[apply IHt1,money|apply IHt2,money]);
 unfold address;
 match goal with |-derives _ (Le(invoke Substitute[?n;u;?t;?y]) (invoke _[_;_;_;?z])) =>
 apply(term_mono(invoke Substitute[Var 0;Var 1;Var 2;Var 3]) G (RoundLogic.fields[n;u;t;y](fun _=>u))(RoundLogic.fields[n;V;t;z](fun _=>V)));
 intros [|[|[|[|j]]]];first[apply reflexive|exact money|apply image_mono,money] end.
Qed.
Print Assumptions fill.
Print Assumptions room_mono.
