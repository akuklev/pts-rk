(** On n positions the size of the lower set ranks a total preorder.
    Counting positions, including repeated values, preserves strict comparisons. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint count n (p:nat -> bool) :=
  match n with 0 => 0 | S k => count k p + (if p k then 1 else 0) end.

Lemma cap n p : count n p <= n.
Proof. induction n;cbn;[lia|destruct (p n);lia]. Qed.

Lemma inclusion n p q (inc:forall i,i<n -> p i=true -> q i=true) :
  count n p <= count n q.
Proof.
 induction n as [|n ih];cbn;[lia|].
 specialize(ih ltac:(intros;apply inc;auto with arith)).
 specialize(inc n (Nat.lt_succ_diag_r n));destruct(p n),(q n);cbn in *;intuition lia.
Qed.

Lemma proper n p q i (inside:i<n) (inc:forall j,j<n -> p j=true -> q j=true)
 (missing:p i=false) (present:q i=true) : count n p < count n q.
Proof.
 induction n as [|n ih];[lia|]. cbn. destruct(Nat.eq_dec i n)as [->|ne].
 - rewrite missing,present. pose proof(inclusion n p q ltac:(intros;apply inc;auto with arith));lia.
 - specialize(ih ltac:(lia) ltac:(intros;apply inc;auto with arith)).
   specialize(inc n (Nat.lt_succ_diag_r n));destruct(p n),(q n);cbn in *;intuition lia.
Qed.

Definition rank n (r:nat->nat->bool) i := count n (fun j=>r j i).
Theorem represents n r
 (total:forall i j,i<n->j<n->r i j=true \/ r j i=true)
 (trans:forall i j k,i<n->j<n->k<n->r i j=true->r j k=true->r i k=true)
 i j (hi:i<n)(hj:j<n) : r i j=true <-> rank n r i <= rank n r j.
Proof.
 split.
 - intro ij;apply inclusion;intros k hk ki;exact(trans k i j hk hi hj ki ij).
 - intros small;destruct(r i j)eqn:ij;[reflexivity|exfalso].
   destruct(total i j hi hj)as [bad|ji];[congruence|].
   assert(ii:r i i=true)by(destruct(total i i hi hi);assumption).
   assert(large:rank n r j < rank n r i).
   { apply (proper n _ _ i hi);[intros k hk kj;exact(trans k j i hk hj hi kj ji)|exact ij|exact ii]. }
   lia.
Qed.

(** Enumerate the full cube, including descending patterns and the empty tuple. *)
Fixpoint tuples n bound : list(list nat) :=
 match n with 0=>[[]] | S k=>flat_map(fun x=>map(cons x)(tuples k bound))(seq 0 (S bound)) end.
Lemma issued n b xs : In xs(tuples n b) <-> length xs=n /\ Forall(fun x=>x<=b)xs.
Proof.
 revert xs;induction n as [|n ih];intros xs;cbn [tuples].
 - split;[intros [<-|[]];auto|intros [len _];destruct xs;cbn in *;auto;lia].
 - split.
   + intros h;apply in_flat_map in h as [x [range h]];apply in_map_iff in h as [ys [<- h]].
     apply ih in h as [len rest];apply in_seq in range;cbn;split;[lia|constructor;[lia|exact rest]].
   + destruct xs as [|x ys];cbn [length];intros [len bounds];[lia|];inversion bounds;subst.
     apply in_flat_map;exists x;split;[apply in_seq;lia|apply in_map;apply ih;auto].
Qed.
Print Assumptions represents.
