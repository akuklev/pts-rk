(** The finite separator only inspects finitely many ground patterns. Its
    bottom-up state contains a bit for each subpattern. Arbitrary trees in
    the eleven evaluator clauses may be larger than the recorded run. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From DirectWitness Require Import Machine Graph.
From DirectBinary Require Import Dictionary.
From DirectPremise Require Import Separator.
Import ListNotations.
Inductive pat := any | empty | pair (l r:pat).
Fixpoint literal t := match t with tip=>empty | fork l r=>pair(literal l)(literal r) end.
Fixpoint fits p t :=
 match p,t with any,_=>true | empty,tip=>true | pair a b,fork x y=>fits a x && fits b y | _,_=>false end.
Lemma ground p t : fits(literal p)t=equal t p.
Proof. revert t;induction p;destruct t;cbn;auto;now rewrite IHp1,IHp2. Qed.
Definition key j := pair(literal(left j))(pair(literal(Separator.input j))any).
Definition entire j := pair(literal(left j))(pair(literal(Separator.input j))(literal(output j))).
Fixpoint parts p := p :: match p with pair l r=>parts l++parts r | _=>[] end.
Definition patterns log := flat_map (fun s=>parts(key(head s))++parts(entire(head s)))log.
Definition eq_dec (a b:pat) : {a=b}+{a<>b}. Proof. decide equality. Defined.
Definition state := list bool.
Fixpoint get (ps:list pat)(s:state)p :=
 match ps,s with q::rs,b::bs=>if eq_dec p q then b else get rs bs p | _,_=>false end.
Definition represent ps t := map (fun p=>fits p t) ps.
Lemma at_slot ps p t : In p ps -> get ps(represent ps t)p=fits p t.
Proof.
 induction ps;[contradiction|]. intros [<-|inside];cbn [represent map get];
 destruct (eq_dec _ _);subst;try reflexivity;try contradiction;auto.
Qed.
Lemma self_part p : In p(parts p). Proof. destruct p;now left. Qed.
Lemma subtree_parts p a b : In(pair a b)(parts p) -> In a(parts p) /\ In b(parts p).
Proof.
 induction p as [| |x X y Y];cbn [parts];intros [H|H];try discriminate;try contradiction.
 - injection H as -> ->. split;right;apply in_or_app;[left|right];apply self_part.
 - apply in_app_iff in H as [I|I];[destruct (X I)|destruct(Y I)];
   split;right;apply in_or_app;auto.
Qed.
Lemma in_parts log p : In p(patterns log) <->
 exists s, In s log /\ (In p(parts(key(head s))) \/ In p(parts(entire(head s)))).
Proof. unfold patterns;rewrite in_flat_map;setoid_rewrite in_app_iff;reflexivity. Qed.
Lemma complete log a b : In(pair a b)(patterns log) ->
 In a(patterns log) /\ In b(patterns log).
Proof.
 rewrite !in_parts. intros [s [I [K|K]]]; destruct (subtree_parts _ _ _ K);
 split;exists s;auto.
Qed.
Definition leaf ps := represent ps tip.
Definition join ps (l r:state) := map (fun p=>match p with
 | any=>true | empty=>false | pair x y=>get ps l x && get ps r y end) ps.
Fixpoint fold ps t := match t with tip=>leaf ps|fork l r=>join ps(fold ps l)(fold ps r)end.
Lemma exact_state log t : fold(patterns log)t=represent(patterns log)t.
Proof.
 induction t;[reflexivity|]. cbn [fold];rewrite IHt1,IHt2.
 unfold join,represent at 3. apply map_ext_in. intros [| |a b] I;try reflexivity.
 destruct (complete _ _ _ I);cbn [fits];now rewrite !at_slot.
Qed.
Definition decide log st := forallb(fun s=> negb(get(patterns log)st(key(head s))) ||
 get(patterns log)st(entire(head s)))log.
Lemma include_tests log s : In s log -> In(key(head s))(patterns log) /\ In(entire(head s))(patterns log).
Proof. intro I;rewrite !in_parts;split;exists s;split;auto;[left|right];apply self_part. Qed.
Lemma recognized log p x y :
 decide log(fold(patterns log)(fork p(fork x y)))=finite_test log(fork p(fork x y)).
Proof.
 apply Bool.eq_true_iff_eq. unfold decide,finite_test;rewrite exact_state,forallb_forall,forallb_forall.
 split;intros H s I.
 - apply in_map_iff in I as [a [<- inside]]. specialize (H a inside).
   destruct (include_tests _ _ inside) as [K T]. rewrite (at_slot _ _ _ K),(at_slot _ _ _ T) in H.
   unfold key,entire in H;cbn [fits] in H;rewrite !ground in H.
   cbn [left right Separator.input output].
   destruct (equal p (left(head a))),(equal x (Separator.input(head a))),(equal y(output(head a)));exact H.
 - specialize (H (head s)(in_map head log s I)). destruct(include_tests _ _ I) as [K T].
   rewrite (at_slot _ _ _ K),(at_slot _ _ _ T). unfold key,entire;cbn [fits];rewrite !ground.
   cbn [left right Separator.input output] in H.
   destruct (equal p(left(head s))),(equal x(Separator.input(head s))),(equal y(output(head s)));exact H.
Qed.
Print Assumptions exact_state.
Print Assumptions recognized.
