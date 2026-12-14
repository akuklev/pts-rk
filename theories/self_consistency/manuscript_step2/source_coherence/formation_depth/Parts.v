From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From ManuscriptSourceDecoration Require Import SourceCut Formation.
From ManuscriptFormationDepth Require Import Transform Lookup Cut Change.
Definition cap {n}(G:Ctx nat n)(t:Term nat n):split_for G t->nat->Prop:=
 match t return split_for G t->nat->Prop with
 |Π A B=>fun parts x=>ht(proof(fst parts))<=x /\ ht(proof(snd parts))<=x
 |_=>fun _ _=>True end.
Lemma cap_more n G t (parts:@split_for n G t) x y (h:cap G t parts x)(le:x<=y):cap G t parts y.
Proof. destruct t;cbn[cap]in *;intuition lia. Qed.
Lemma inverted n G t T(p:@E.typ n G t T):cap G t(apart p)(ht p).
Proof. induction p;cbn[ht apart cap];try exact I.
 - cbn[fst snd proof];split;apply Nat.le_le_succ_r;[apply Nat.le_max_l|apply Nat.le_max_r].
 - eapply cap_more;[exact IHp|apply Nat.le_le_succ_r,Nat.le_max_l].
Qed.
Definition move {n G A R a t T}(edge:@E.equal n G A R(𝓤 a))(dest:E.typ G R(𝓤 a))(src:E.typ(G&A)t T):
 {out:E.typ(G&R)t T | ht out<=S(ht dest)+(2+he edge)*ht src}:=
 Change.move_t(E.wf_extend _ _ _ dest)(E.equal_symmetric _ _ _ _ edge)Change.empty_suffix src.
Lemma instance_bound n G A B u v a b (d:@E.typ n G A(𝓤 a))(f:E.typ(G&A)B(𝓤 b))
 (x:E.typ G u A)(y:E.typ G v A)(e:E.equal G u v A) z:
 ht d<=z->ht f<=z->ht x<=z->ht y<=z->he e<=z->he(instance_eq d f x y e)<=z+8.
Proof. intros;unfold instance_eq;cbn[he ht hw]; repeat match goal with |-context[Nat.max ?p ?q]=>destruct (Nat.max_spec p q) as [[? ->]|[? ->]] end;lia. Qed.
