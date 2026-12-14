From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Replay Sequent Observer Rule Ports.
Import E ListNotations.

Lemma scan_same f g r : (forall x, f x=g x) -> Observation.scan f r=Observation.scan g r.
Proof. intro H; induction r; simpl; now rewrite ?IHr, H. Qed.

Theorem constant_range a r : forall k v, depth a<=k ->
 eval (repeat r k) v a = read r v a.
Proof.
 induction a; intros k v room; cbn [depth] in room;
 cbn [eval read]; try reflexivity;
 try solve [rewrite IHa1, IHa2 by lia; reflexivity].
 all: destruct k as [|k]; [lia|]; cbn [repeat hd tl];
 try apply f_equal; apply scan_same; intro x; now rewrite IHa by lia.
Qed.

Definition levels a f p w :=
 let n := Nat.max p w in
 repeat (radius n) (2 + Nat.max (depth a) (Nat.max (depth dom) (depth (scoped f)))).

Theorem only_ledger a f p w : verify a f p w (levels a f p w) =
 eval (levels a f p w) zero_env a.
Proof.
 unfold levels. set (n:=Nat.max p w).
 set (k:=Nat.max (depth a) (Nat.max (depth dom) (depth (scoped f)))).
 set (r:=radius n).
 assert (hp:p<=n) by (unfold n;lia). assert (hw:w<=n) by (unfold n;lia).
 assert (nr:n<=r) by exact (proj1(covers n)).
 change (((p<=?r) && (w<=?r) && eval (repeat r (S(S k))) zero_env a &&
  eval (repeat r (S k)) (extend p zero_env) dom &&
  eval (repeat r k) (Observation.environment p w) dom &&
  Bool.eqb (eval (repeat r k) (Observation.environment p w) (scoped f))
    (Observation.accepts f p w))%bool = eval (repeat r (S(S k))) zero_env a).
 assert (ep:(p<=?r)=true) by (apply Nat.leb_le;lia).
 assert (ew:(w<=?r)=true) by (apply Nat.leb_le;lia).
 rewrite ep,ew. cbn [andb].
 rewrite (constant_range dom r (S k)), (constant_range dom r k),
         (constant_range (scoped f) r k) by (unfold k;lia).
 assert (d1:read r (extend p zero_env) dom=true) by
   (apply (membership n); [lia|reflexivity|exact hp]).
 assert (d2:read r (Observation.environment p w) dom=true) by
   (apply (membership n); [lia|reflexivity|exact hw]).
 assert (env:inside n (Observation.environment p w)) by
   (intros [|[|i]];cbn [Observation.environment extend];lia).
 pose proof (Bool.eq_true_iff_eq _ _ (at_matrix f n r _ env (Nat.le_refl _))) as agree.
 unfold scoped, Observation.accepts. rewrite d1,d2,agree, Bool.eqb_reflx.
 now rewrite !andb_true_r.
Qed.

Lemma close_true n a : (forall L v, eval L v a=true) ->
 forall L v, eval L v (bind n a)=true.
Proof.
 intro H;induction n; intros;[apply H|].
 cbn [bind eval]; apply Observation.scan_true; intros; apply IHn.
Qed.
Theorem classical_row G a L v : eval L v (sentence (G,Or a (Not a)))=true.
Proof.
 apply close_true. induction G as [|b G ih]; intros levels env.
 - change ((eval levels env a || (negb (eval levels env a) || false))%bool=true).
   destruct (eval levels env a);reflexivity.
 - change ((negb(eval levels env b) || eval levels env (body (G,Or a (Not a))))%bool=true).
   now rewrite ih,orb_true_r.
Qed.
Print Assumptions only_ledger.
Print Assumptions classical_row.

Definition classical_inventory (q:sequent) := exists G a, q=(G,Or a (Not a)).
Theorem finite_classical_ledger names ws :
 (forall w, In w ws -> classical_inventory (label names (snd w))) ->
 forall L v, eval L v (ledger names ws)=true.
Proof.
 induction ws as [|[pre out] rest ih];intros tagged L v;[reflexivity|].
 change ((eval L v (spec names (pre,out)) && eval L v (ledger names rest))%bool=true).
 apply Bool.andb_true_iff;split;[|apply ih;intros;apply tagged;now right].
 destruct (tagged _ (or_introl eq_refl)) as [G [a shape]];cbn [snd] in shape.
 unfold spec,clause;cbn [fst snd];rewrite shape.
 clear tagged ih; induction pre as [|i pre rec]; [apply classical_row|].
 cbn [map fold_right eval];now rewrite rec,orb_true_r.
Qed.
Print Assumptions finite_classical_ledger.
