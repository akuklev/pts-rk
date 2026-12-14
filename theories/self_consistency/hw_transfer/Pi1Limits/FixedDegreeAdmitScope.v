From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticScopeWeakening ArithmeticBinaryConstructors
 ArithmeticNumeralDeductions ArithmeticCallSyntax.
From Pi1Limits Require Export FixedDegreeAdmitFamily.
Local Abbreviation claim t k x:= (invoke Scope[numeral k;image t k x]).
Fixpoint fee {n}(t:Term nat n)(k:nat)x:=Add(claim t k x)
 (match t with
 |𝓤 a=>RawServices.price(RawServices.natural a)
 |Syntax.var i=>RawServices.price(RawServices.natural(fin_number i))
 |Π a b=>Add(fee a k x)(fee b(S k)x)
 |Syntax.lam a b=>Add(fee a k x)(fee b(S k)x)
 |Syntax.app a b=>Add(fee a k x)(fee b k x) end).
Lemma certify {n}(t:Term nat n):forall k, n=S k->forall G W R x,
 derives G(model W R(Succ W))->derives G(Le(fee t k x)W)->derives G(fact R(Succ W)Scope[Zero;x])->
 derives G(fact R(Succ W)Scope[numeral k;image t k x]).
Proof.
 induction t as [n a|n a ia b ib|n i|n a ia b ib|n a ia b ib];intros k dep G W R x raw bill sc.
 - eapply(ArithmeticScopeConstructors.leaf G false);[exact raw|exact(RawServices.issue(RawServices.natural a)_ _ _ raw(RawServices.right _ _ _ _ bill))|apply eq_reflexivity|exact(RawServices.left _ _ _ _ bill)].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode);[exact raw|eapply ia;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|
 apply(ib(S k));[congruence|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|exact(RawServices.left _ _ _ _ bill)].
 - pose proof(RawServices.left _ _ _ _ bill)as room;cbn [image]in room|-*;destruct Nat.eqb eqn:e.
   + eapply ArithmeticScopeWeakening.scope_weaken;[exact raw|apply zero|exact sc|exact room].
   + eapply(ArithmeticScopeConstructors.leaf G true);[exact raw|exact(RawServices.issue(RawServices.natural(fin_number i))_ _ _ raw(RawServices.right _ _ _ _ bill))| |exact room].
     change(derives G(Le(numeral(S(fin_number i)))(numeral k)));apply ArithmeticNumeralDeductions.order;apply PeanoNat.Nat.eqb_neq in e;pose proof(CodeSubstitution.fin_number_bound i);lia.
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode);[exact raw|eapply ia;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|
 apply(ib(S k));[congruence|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|exact(RawServices.left _ _ _ _ bill)].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|eapply ia;[exact dep|exact raw|exact(RawServices.left _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|
 apply(ib k);[exact dep|exact raw|exact(RawServices.right _ _ _ _(RawServices.right _ _ _ _ bill))|exact sc]|exact(RawServices.left _ _ _ _ bill)].
Qed.
Lemma fee_sub {n}(t:Term nat n):forall k x f,subst_term f(fee t k x)=fee t k(subst_term f x).
Proof. induction t;intros;cbn [fee subst_term];rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite !ArithmeticCallSyntax.numeral_subst,image_sub,?cap_sub,?IHt1,?IHt2;reflexivity. Qed.
Print Assumptions certify.
