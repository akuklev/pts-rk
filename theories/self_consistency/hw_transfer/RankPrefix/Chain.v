(** On a maximal base rank an unbounded two-step membership witness is
    equivalent to membership in its greatest lower complete level. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From RankCut Require Geometry.
From RankExt Require Law.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least Diagnostic.
From RankPrefix Require Bank TopGeometry.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation C:=(Bank.condition Bank.palette).
Local Abbreviation lhs u:=(conjunction_left _ _ _ _ u).
Local Abbreviation rhs u:=(conjunction_right _ _ _ _ u).
Local Abbreviation mp u v:=(implication_elim _ _ _ _ u v).
Local Ltac fetch e H F:=constr:(mem C H F ltac:(cbn;tauto) _ e).
Local Ltac nm e H c h id:=let v:=fetch e H (named true c h) in pose(id:=v);rewrite Bank.read_name in id by discriminate.
Definition inner:=no(forall_name true 8 9(no(member 6 7 8 9))).
Definition double:=andH(member 4 5 6 7)inner.
Definition sees:=no(forall_name true 6 7(no double)).
Definition top:=ex 10(ex 11(meet(named true 10 11)(TopGeometry.strict 1 11))).
Definition below:=forall_name true 8 9(leq 9 1).
Definition floor:=TopGeometry.previous 12 1.
Lemma full {n} G (a h:term n)(nm:derives G(Bank.name Bank.palette a h)):derives G(Bank.name Bank.palette h h).
Proof. exact(conjunction_intro _ _ _ _ (Law.full G a h(lhs nm))(rhs nm)). Qed.
Lemma enter {n} G (e:nat->term n) i j body a h
 (admitted:derives G(read C(set(set e i a)j h)(named true i j)))
 (ok:derives G(read C(set(set e i a)j h)body)):
 derives G(read C e(no(forall_name true i j(no body)))).
Proof. apply implication_intro;pose(v:=here_rule G(read C e(forall_name true i j(no body)))).
 exact(mp(mp(all_at C _ _ j _ h(all_at C _ e i _ a v))(under _ _ _ admitted))(under _ _ _ ok)).
Qed.
Lemma compose {n} G (e:nat->term n) z k v l
 (one:derives G(Bank.name Bank.palette z k))(two:derives G(Bank.name Bank.palette v l))
 (xz:derives G(HierarchyTest.Graphs.member(e 4)(e 5) z k))
 (zv:derives G(HierarchyTest.Graphs.member z k v l)):derives G(read C e sees).
Proof. apply(enter G e 6 7 double z k);[rewrite Bank.read_name by discriminate;exact one|].
 apply implication_intro. match goal with |-derives (?M::?J)_=>pose(against:=here_rule J M)end.
 eapply implication_elim;[exact(mp against(under _ _ _ xz))|].
 apply(enter _ (set(set e 6 z)7 k)8 9 (member 6 7 8 9) v l);
 [rewrite Bank.read_name by discriminate;apply under;exact two|apply under;exact zv].
Qed.
Lemma ceiling:seq C[no top;named true 0 1]below.
Proof.
 intro_all;intro_all;assume.
 apply(have C _ (no(TopGeometry.strict 1 9))).
 { assume;apply(useA _ _ top);[hyp|].
   intros n e;apply(ex_at C _ e 10 _ (e 8)),(ex_at C _ _ 11 _ (e 9)),conjunction_intro.
   - rewrite Bank.read_name by discriminate;match goal with |-derives(map _ ?H)_=>nm e H 8 9 a;exact a end.
   - apply here_rule. }
 intros n e;match goal with |-derives(map _ ?H)_=>nm e H 0 1 a end.
 exact(Geometry.opposite _ _ _ (Geometry.order_rank _ _ _ (lhs(lhs a)))(here_rule _ _)).
Qed.
Lemma elevated:seq C[named true 10 11;TopGeometry.strict 1 11;member 4 5 0 1;named true 0 1]sees.
Proof. intros n e;match goal with |-derives(map _ ?H)_=>nm e H 0 1 a;nm e H 10 11 upper;
 let edge:=fetch e H (member 4 5 0 1)in pose(xz:=edge);
 let less:=fetch e H (TopGeometry.strict 1 11)in pose(lt:=less) end.
 apply(compose _ e (e 0)(e 1)(e 11)(e 11) a (full _ _ _ upper) xz),conjunction_intro;[exact lt|apply disjunction_left,equality_refl].
Qed.
Lemma from_floor:seq C[named true 12 12;floor;member 4 5 12 12;named true 0 1]sees.
Proof. intros n e;match goal with |-derives(map _ ?H)_=>nm e H 12 12 r;nm e H 0 1 a;
 let edge:=fetch e H (member 4 5 12 12)in pose(xz:=edge);let p:=fetch e H floor in pose(pr:=p)end.
 apply(compose _ e (e 12)(e 12)(e 1)(e 1) r (full _ _ _ a) xz),conjunction_intro;[exact(lhs pr)|apply disjunction_left,equality_refl].
Qed.
Lemma upper_bound:seq C[leq 9 1;member 6 7 8 9;member 4 5 6 7;floor;named true 12 12;
 named true 6 7;named true 8 9;named true 0 1](member 4 5 12 12).
Proof.
 intros n e;match goal with |-derives(map _ ?H)_=>nm e H 0 1 a;nm e H 12 12 r;nm e H 6 7 z;nm e H 8 9 upper;
 let p:=fetch e H (member 6 7 8 9)in pose(zv:=p);let p:=fetch e H (member 4 5 6 7)in pose(xz:=p);
 let p:=fetch e H floor in pose(adj:=p)end.
 pose(zh:=Geometry.strict_le _ _ _ _ (Geometry.order_rank _ _ _(lhs(lhs upper)))(Geometry.order_rank _ _ _(lhs(lhs a)))(lhs zv)(here_rule _ _)).
 pose(zr:=Geometry.floor_at _ _ _ _ adj zh (rhs(lhs(lhs(lhs(lhs z)))))).
 apply conjunction_intro;[exact(Geometry.strict_le _ _ _ _(Geometry.order_rank _ _ _(lhs(lhs z)))(Geometry.order_rank _ _ _(lhs(lhs r)))(lhs xz) zr)|apply disjunction_left,equality_refl].
Qed.
Lemma to_floor:seq C[sees;below;floor;named true 12 12;named true 0 1](member 4 5 12 12).
Proof. apply classical_seq;apply(useA _ _ (forall_name true 6 7(no double)));[hyp|].
 intro_all;intro_all;assume;assume.
 apply(have C _ (member 4 5 6 7));[apply(hleft _ _ _ inner);hyp|].
 apply(useA _ _(forall_name true 8 9(no(member 6 7 8 9))));[apply(hright _ _(member 4 5 6 7));hyp|].
 intro_all;intro_all;assume;assume;apply(useA _ _(member 4 5 12 12));[hyp|].
 apply(have C _ (leq 9 1));[apply(useA _ _(named true 8 9));[apply(take _ _ 9),(take _ _ 8);hyp|hyp]|inherited upper_bound].
Qed.
Print Assumptions ceiling.
Print Assumptions to_floor.
Print Assumptions from_floor.
