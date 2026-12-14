(** Keep w fixed while replacing one genuine proof number by another
    genuine proof number beyond w. Any finite summary of p has a collision
    of this kind. The decision procedure may still read all of w. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From DirectWitness Require Import Machine Graph Observation.
From DirectBinary Require Import Language Formula Evaluate.
From DirectLoops Require Import Bound.
Import ListNotations.
Lemma unique_map (f:nat->nat) xs :
 (forall i j,f i=f j -> i=j) -> NoDup xs -> NoDup(map f xs).
Proof.
 intros inj H;induction H;cbn;constructor;auto.
 intro hit;apply in_map_iff in hit as [j [E J]]. apply inj in E;subst;contradiction.
Qed.
Lemma arbitrarily_large bound : exists j, bound<number j.
Proof.
 pose (xs:=map number(seq 0 (bound+2))).
 destruct (existsb (Nat.ltb bound) xs) eqn:E.
 - apply existsb_exists in E as [x [I h]]. apply in_map_iff in I as [j [<- _]].
   exists j;now apply Nat.ltb_lt.
 - exfalso;assert (incl xs (seq 0 (S bound))).
   { intros x H. apply in_seq. destruct (Nat.ltb bound x) eqn:T.
     - assert (existsb (Nat.ltb bound) xs=true) by (apply existsb_exists;exists x;auto).
       congruence.
     - apply Nat.ltb_ge in T;lia. }
   assert (N:NoDup xs) by (apply unique_map;[apply injective|apply seq_NoDup]).
   pose proof(NoDup_incl_length N H) as L. unfold xs in L;rewrite length_map,!length_seq in L;lia.
Qed.
Definition accepted j w := accepts Published.ProofTrace (number j) w.
Definition bound_of (xs:list(nat*nat)) := fold_right Nat.max 0(map snd xs).
Lemma previous_bound j w xs : In (j,w) xs -> w<=bound_of xs.
Proof. induction xs as [|[k u] xs IH];cbn;[contradiction|]. intros [eq|I];
 [injection eq as -> ->;apply Nat.le_max_l|eapply Nat.le_trans;[exact(IH I)|apply Nat.le_max_r]]. Qed.
Section Finite.
Variable summary : nat->nat.
Definition color (jw:nat*nat) := summary(number(fst jw)).
Definition collision := exists i j w, summary(number i)=summary(number j) /\
 accepted i w=true /\ w<number j /\ accepted j w=false.
Local Opaque number accepts Published.ProofTrace.
Lemma gather n : collision \/ exists xs,length xs=n /\ NoDup(map color xs) /\
 forall j w,In (j,w) xs -> accepted j w=true.
Proof.
 induction n as [|n IH];[right;exists [];repeat split;try constructor;intros;contradiction|].
 destruct IH as [done|[xs [len [uniq valid]]]];[now left|].
 destruct (arbitrarily_large(bound_of xs)) as [j big].
 destruct (inhabited j) as [wj good].
 destruct (in_dec Nat.eq_dec (summary(number j))(map color xs)) as [hit|new].
 - apply in_map_iff in hit as [[i w] [eq old]]. left;exists i,j,w;split;[exact eq|]. split;[exact(valid i w old)|]. split.
   + eapply Nat.le_lt_trans;[exact(previous_bound _ _ _ old)|exact big].
   + destruct(accepted j w) eqn:H;[|reflexivity].
     unfold accepted in H;apply proof_bound in H;pose proof(previous_bound _ _ _ old);lia.
 - right;exists((j,wj)::xs);split;[cbn;now rewrite len|].
   split;[constructor;assumption|]. intros k u [eq|I];[injection eq as <- <-;exact good|now apply valid].
Qed.
Theorem mixed q : (forall p,summary p<q) -> collision.
Proof.
 intro small;destruct(gather(S q)) as [done|[xs [len [uniq _]]]];auto.
 exfalso;assert(incl(map color xs)(seq 0 q)).
 { intros x I;apply in_map_iff in I as [pair [<- _]]. apply in_seq;unfold color;pose proof(small(number(fst pair)));lia. }
 pose proof(NoDup_incl_length uniq H) as L;rewrite length_map,len,length_seq in L;lia.
Qed.
Theorem no_finite_reader q (read:nat->nat->bool) : (forall p,summary p<q) ->
 ~(forall p w,read(summary p)w=accepts Published.ProofTrace p w).
Proof.
 intros small exact. destruct (mixed q small) as [i [j [w [eq [on [_ off]]]]]].
 unfold accepted in on,off;rewrite <-(exact (number i) w) in on;rewrite <-(exact (number j) w) in off;congruence.
Qed.
End Finite.
(** Specialize to the literal program and the positive bit in the existing
    graph reading. Even accepting all genuine rows forces a false success
    through any single finite bottom-up algebra. *)
Fixpoint fold (empty:nat) (branch:nat->nat->nat) t :=
 match t with tip=>empty|fork l r=>branch(fold empty branch l)(fold empty branch r)end.
Definition graph p w := claim(Evaluate.compiler(query Op.ProofQuery))(Machine.input p w)(num 1).
Local Opaque Evaluate.compiler Formula.query.
Theorem graph_collision empty branch q (bounded:forall n,fold empty branch(num n)<q) :
 exists i j w,fold empty branch(graph(number i)w)=fold empty branch(graph(number j)w) /\
 accepted i w=true /\ accepted j w=false.
Proof.
 destruct(mixed(fun p=>fold empty branch(num p))q bounded) as [i [j [w [eq [good [_ bad]]]]]].
 exists i,j,w;split;[unfold graph,claim,Machine.input;cbn [fold];now rewrite eq|auto].
Qed.
Print Assumptions mixed.
Print Assumptions no_finite_reader.
Print Assumptions graph_collision.
