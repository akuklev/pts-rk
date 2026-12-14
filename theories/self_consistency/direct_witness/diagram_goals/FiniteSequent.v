From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWindow Require Import Window Sequent Replay Ladder Observer.
Import E ListNotations.

Lemma agrees a : forall r v w, (forall i,i<arity a -> v i=w i) ->
 read r v a=read r w a.
Proof.
 induction a;intros r v w h;cbn [arity] in h;cbn [read].
 all:try solve [rewrite (term_agree t v w ltac:(intros;apply h;lia)),
  (term_agree t0 v w ltac:(intros;apply h;lia));reflexivity|reflexivity].
 all:try solve [rewrite (IHa1 r v w ltac:(intros;apply h;lia)),(IHa2 r v w ltac:(intros;apply h;lia));reflexivity].
 all:try apply f_equal;apply scan_ext;intros x _;try apply f_equal;apply IHa;
  intros [|i] hi;cbn;auto;apply h;lia.
Qed.
Lemma substitution a : forall r v w f, (forall i,term_value v(f i)=w i) ->
 read r v (subst_formula f a)=read r w a.
Proof.
 induction a;intros r v w f same;cbn [subst_formula read].
 all:try solve [rewrite !subst_term_value,(term_ext _ _ _ same),(term_ext t0 _ _ same);reflexivity|reflexivity].
 all:try solve [rewrite (IHa1 r v w f same),(IHa2 r v w f same);reflexivity].
 all:try apply f_equal;apply scan_ext;intros x _;try apply f_equal;apply IHa;
   intros i;rewrite lifted_value;destruct i;cbn;auto.
Qed.
Lemma instance_read r v t a : read r v(inst t a)=read r(extend(term_value v t)v)a.
Proof. unfold inst;apply substitution;intros [|i];reflexivity. Qed.

Lemma open_binders k a r : forall base v, inside r v -> (forall i,v(k+i)=base i) ->
 read r base(bind k a)=true -> read r v a=true.
Proof.
 induction k as [|k ih];intros base v fit tail yes.
 - rewrite (agrees a r v base ltac:(intros i _;apply(tail i)));exact yes.
 -
   apply (ih (extend(v k)base) v fit).
   + intros [|i];cbn;[now rewrite Nat.add_0_r|rewrite Nat.add_succ_r;apply (tail i)].
   + apply (proj1(all_read _ _ _)yes);apply fit.
Qed.
Lemma close_binders k a r (all:forall v,inside r v->read r v a=true) :
 forall v,inside r v->read r v(bind k a)=true.
Proof.
 induction k;intros v fits;[apply all;exact fits|].
 apply all_read;intros x paid;apply IHk,extend_inside;assumption.
Qed.
Lemma assumptions r v G a :
 read r v(body(G,a))=true <-> ((forall b,In b G->read r v b=true)->read r v a=true).
Proof.
 induction G as [|b G ih];[cbn;intuition|].
 change (read r v(Imp b (body(G,a)))=true <-> ((forall d,In d (b::G)->read r v d=true)->read r v a=true)).
 rewrite imp_read,ih;split.
 - intros f env;apply f;[apply env;now left|intros;apply env;now right].
 - intros f hb env;apply f;intros d [<-|at_d];auto.
Qed.
Definition holds_row r G a := forall v,inside r v ->
 (forall b,In b G->read r v b=true)->read r v a=true.
Lemma closed_row r G a : read r zero_env(sentence(G,a))=true <-> holds_row r G a.
Proof.
 unfold holds_row,sentence;set(k:=arity(body(G,a)));split.
 - intros h v fit H;set(u:=fun i=>if i <? k then v i else 0).
   assert(eq:read r v(body(G,a))=read r u(body(G,a))).
   { apply agrees;intros i bound;unfold u;destruct(Nat.ltb_spec i k);[reflexivity|unfold k in *;lia]. }
   enough (z:read r v(body(G,a))=true) by exact ((proj1(assumptions r v G a) z) H).
   rewrite eq;apply(open_binders k _ r zero_env u);auto.
   + intro i;unfold u;destruct(i <? k);[apply fit|lia].
   + intro i;unfold u,zero_env;destruct(Nat.ltb_spec(k+i)k);lia.

 - intros all;apply close_binders;[intros v fit;apply assumptions,all,fit|intro i;unfold zero_env;lia].
Qed.
Print Assumptions closed_row.
