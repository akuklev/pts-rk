(** Compact consecutive conversions in the actual six-rule witness. Its
    instruction count is linear; only the classifier and equality fields
    can still require a separate size estimate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels OriginalEndpoint.
From ManuscriptElaborationCost Require Import Weight TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization WrittenSize.
Unset Implicit Arguments.

Fixpoint instructions {n G s T g}(p:@judgment n G s T g):nat:=match p with
 |intro_abs _ _ _ _ _ _ q|convert q _=>S(instructions q)
 |elim_app _ _ _ _ _ _ _ f u=>S(instructions f+instructions u)|_=>1 end.
Fixpoint levels {n G s T g}(p:@judgment n G s T g):nat:=match p with
 |ax_var _ _=>0 |ax_sort _ i=>i |ax_product _ a b _ _=>rank a b
 |intro_abs _ a b _ _ _ q=>Nat.max(rank a b)(levels q)
 |elim_app _ a b _ _ _ _ f u=>Nat.max(rank a b)(Nat.max(levels f)(levels u))
 |convert q _=>levels q end.
Fixpoint hidden {n G s T g}(p:@judgment n G s T g):nat:=match p with
 |intro_abs _ _ _ _ _ B q=>Nat.max(span B)(hidden q)
 |elim_app _ _ _ A B _ _ f u=>Nat.max(span A+span B)(Nat.max(hidden f)(hidden u))
 |@convert _ _ _ A B _ q e=>Nat.max(span A+span B+cost e)(hidden q)
 |_=>0 end.
Definition field_limit {n G s T g}(p:@judgment n G s T g):=
 32+2*levels p+2*span s+hidden p.

Local Lemma unary_mass own c n w W : own<=W -> c<=n*w -> w<=W -> own+c<=S n*W.
Proof. intros o body step;pose proof(Nat.mul_le_mono_l _ _ n step);lia. Qed.
Local Lemma binary_mass own c e n m w v W : own<=W -> c<=n*w ->e<=m*v -> w<=W -> v<=W ->
 own+c+e<=S(n+m)*W.
Proof. intros o l r a b;pose proof(Nat.mul_le_mono_l _ _ n a);pose proof(Nat.mul_le_mono_l _ _ m b);
 rewrite Nat.mul_succ_l,Nat.mul_add_distr_r;lia. Qed.

Lemma mass_bound n G s T g (p:@judgment n G s T g):mass p<=instructions p*field_limit p.
Proof.
 induction p;unfold field_limit in *;cbn [span mass instructions levels hidden] in *;unfold rank in *.
 all:try lia.
 - eapply unary_mass;[lia|exact IHp|lia].
 - eapply binary_mass;[lia|exact IHp1|exact IHp2|lia|lia].
 - replace (8+span A+span B+mass p+cost c) with (8+span A+span B+cost c+mass p) by lia.
   eapply unary_mass;[lia|exact IHp|lia].
Qed.

Definition principal {n G s T g}(p:@judgment n G s T g):=
 {U & {q:judgment G s U g & {e:conv U T |
 select q=select p /\ levels q=levels p /\ S(instructions q)<=2*nodes(forget s)}}}.
Definition gather n G s T g (p:@judgment n G s T g):principal p.
Proof.
 induction p as [n D i|n D i|n D a b A B|n D a b A t B p ih|n D a b A B f u p ih q kh|n D t A B a p ih e].
 - exists _,(ax_var D i),(identical _);repeat split;easy.
 - exists _,(ax_sort D i),(identical _);repeat split;easy.
 - exists _,(ax_product D a b A B),(identical _);repeat split;cbn [instructions forget nodes];lia.
 - destruct ih as [U [q [edge [mark [grade len]]]]].
   exists _,(intro_abs D a b A t B (convert q edge)),(identical _).
   cbn [select levels instructions forget nodes];rewrite mark,grade;repeat split;lia.
 - destruct ih as [U [j [edge [mark [grade len]]]]],kh as [V [k [eqn [label [stamp size]]]]].
   exists _,(elim_app D a b A B f u (convert j edge)(convert k eqn)),(identical _).
   cbn [select levels instructions forget nodes];rewrite mark,grade,label,stamp;repeat split;lia.
 - destruct ih as [U [j [edge vis]]];exists U,j,(compose edge e);exact vis.
Defined.
Definition compact n G s T g (p:@judgment n G s T g):
 {q:judgment G s T g | select q=select p /\ levels q=levels p /\ instructions q<=2*nodes(forget s)}.
Proof. destruct(gather _ _ _ _ _ p)as [U [q [edge h]]];exists(convert q edge);exact h. Defined.
Lemma key_bound n G s T g(p:@judgment n G s T g):
 ArithmeticTreeCodes.encode(written p)<WrittenSize.limit n(instructions p*field_limit p).
Proof. apply WrittenSize.key_size,mass_bound. Qed.
Print Assumptions compact.
Print Assumptions key_bound.
