(** Name the truth relation of every subformula. Two local implications
    fix each name on every tuple, including under quantifiers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Syntax.
Module H:=Hw.Syntax.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint size (p:H.formula) := match p with
 | H.All q | H.Not q=>S(size q) | H.Imp a b=>S(size a+size b) | _=>1 end.

Inductive clause := atom (p:H.formula) | implies (i j:nat) | denies (i:nat) | every (i:nat).
Definition instruction i p := match p with
 | H.Imp a _=>implies (S i) (S i+size a)
 | H.Not _=>denies (S i) | H.All _=>every (S i) | a=>atom a end.
Fixpoint entries (p:H.formula) := p::(match p with
 | H.Imp a b=>entries a++entries b | H.Not a | H.All a=>entries a | _=>[] end).
Lemma length_entries p : length(entries p)=size p.
Proof. induction p;cbn;rewrite ?length_app,?IHp,?IHp1,?IHp2;reflexivity. Qed.
Definition table (X:Type) := nat -> list X -> Prop.
Definition shift {X} (x:X)(v:nat->X) i := match i with 0=>x | S j=>v j end.
Definition key {X} count (v:nat->X) := map v (seq 0 count).

Section Meaning.
Context {X:Type} (base:X) (L:nat).
Variable ground : H.formula -> (nat->X) -> Prop.
Fixpoint meaning p v := match p with
 | H.Imp a b=>meaning a v -> meaning b v
 | H.Not a=>~meaning a v | H.All a=>forall x,meaning a(shift x v)
 | a=>ground a v end.
Definition read (r:table X) i v := r i (key L v).
Definition local (r:table X) c v := match c with
 | atom a=>ground a v | implies i j=>read r i v->read r j v
 | denies i=>~read r i v | every i=>forall x,read r i (shift x v) end.
Definition agrees (r:table X) i p := forall v, read r i v <-> local r (instruction i p) v.
Definition fits p := forall a, In a(entries p) -> forall v w,
 (forall i,i<L -> v i=w i) -> (meaning a v <-> meaning a w).

Lemma read_tree r p : forall start,
 (forall j a, nth_error(entries p)j=Some a -> agrees r (start+j) a) ->
 forall v,read r start v <-> meaning p v.
Proof.
 induction p;intros i good v;
 pose proof (good 0 _ eq_refl v) as root;rewrite Nat.add_0_r in root;
 try exact root.
 - assert(left:forall v,read r (S i) v <-> meaning p1 v).
   { apply IHp1;intros j a hit;replace (S i+j) with (i+S j) by lia.
     apply good;cbn [entries nth_error];rewrite nth_error_app1;[exact hit|apply nth_error_Some;congruence]. }
   assert(right:forall v,read r (S i+size p1) v <-> meaning p2 v).
   { apply IHp2;intros j a hit;replace (S i+size p1+j) with (i+S(length(entries p1)+j)) by (rewrite length_entries;lia).
     apply good;cbn [entries nth_error];rewrite nth_error_app2 by lia;now replace (_+j-_) with j by lia. }
   change(read r i v <-> (read r (S i) v -> read r (S i+size p1) v)) in root;now rewrite left,right in root.
 - assert(child:forall v,read r (S i) v <-> meaning p v).
   { apply IHp;intros j a hit;replace(S i+j) with (i+S j) by lia;apply good,hit. }
   change(read r i v <-> ~read r (S i) v) in root;now rewrite child in root.
 - assert(child:forall v,read r (S i) v <-> meaning p v).
   { apply IHp;intros j a hit;replace(S i+j) with (i+S j) by lia;apply good,hit. }
   transitivity(forall x,read r (S i)(shift x v));[exact root|].
   split;intros yes x;apply child,yes.
Qed.

Definition system p v := forall r:table X,
 (forall i a,nth_error(entries p)i=Some a -> agrees r i a) -> read r 0 v.
Lemma exact_if p v (interpret:exists r,forall i a,nth_error(entries p)i=Some a->agrees r i a):
 system p v <-> meaning p v.
Proof.
 assert(same:forall r,(forall i a,nth_error(entries p)i=Some a->agrees r i a) ->
 read r 0 v <-> meaning p v)by(intros;apply(read_tree r p 0);assumption).
 split;[intros all;destruct interpret as [r ok];apply(same r ok),all,ok|].
 intros yes r ok;apply(same r ok),yes.
Qed.
End Meaning.
Print Assumptions read_tree.
Print Assumptions exact_if.

Lemma subtree p : forall i a,nth_error(entries p)i=Some a ->
 exists before after,entries p=before++entries a++after /\ length before=i.
Proof.
 induction p;intros [|i] a hit;try (injection hit as <-;exists [],[];cbn [length app];rewrite app_nil_r;auto;fail);
 try (destruct i;discriminate).
 - cbn [entries nth_error] in hit;destruct(Nat.lt_ge_cases i(length(entries p1)))as [left|right].
   + rewrite nth_error_app1 in hit by assumption.
     destruct(IHp1 _ _ hit)as (pre & post & eq & len).
     exists(H.Imp p1 p2::pre),(post++entries p2);cbn;rewrite eq,!app_assoc;auto.
   + rewrite nth_error_app2 in hit by lia.
     destruct(IHp2 _ _ hit)as (pre & post & eq & len).
     exists(H.Imp p1 p2::entries p1++pre),post;cbn;rewrite eq,length_app,!app_assoc;split;congruence || lia.
 - destruct(IHp _ _ hit)as (pre & post & eq & len).
   exists(H.Not p::pre),post;cbn;now rewrite eq,len.
 - destruct(IHp _ _ hit)as (pre & post & eq & len).
   exists(H.All p::pre),post;cbn;now rewrite eq,len.
Qed.
Lemma after p i a j t (found:nth_error(entries p)i=Some a)(child:nth_error(entries a)j=Some t):
 nth_error(entries p)(i+j)=Some t.
Proof.
 destruct(subtree _ _ _ found)as (pre & post & -> & <-);rewrite nth_error_app2 by lia.
 replace(length pre+j-length pre) with j by lia;rewrite nth_error_app1;[exact child|apply nth_error_Some;congruence].
Qed.

Section Interpret.
Context {X:Type}(base:X)(L:nat)(ground:H.formula -> (nat->X) -> Prop).
Definition truthful p :table X:=fun i xs=>match nth_error(entries p)i with
 | Some a=>meaning ground a(fun j=>nth j xs base) | None=>False end.
Lemma value p (scope:fits L ground p) i a (hit:nth_error(entries p)i=Some a) v :
 read L(truthful p)i v <-> meaning ground a v.
Proof.
 unfold read,truthful;rewrite hit;apply scope;[eapply nth_error_In;eassumption|].
 intros j fit;unfold key. transitivity(nth j (map v(seq 0 L))(v 0)).
 - apply nth_indep;rewrite length_map,length_seq;lia.
 - rewrite map_nth,seq_nth by assumption;reflexivity.
Qed.
Theorem full p (scope:fits L ground p) v : system L ground p v <->meaning ground p v.
Proof.
 apply exact_if;exists(truthful p);intros i a hit env.
 rewrite(value _ scope _ _ hit);destruct a;try reflexivity.
 - cbn [meaning instruction local].
   rewrite(value _ scope (S i) a1), (value _ scope (S i+size a1) a2);try reflexivity.
   + replace(S i+size a1)with(i+S(length(entries a1)))by(rewrite length_entries;lia).
     apply(after _ _ _ _ _ hit);cbn [entries nth_error];rewrite nth_error_app2 by lia.
     rewrite Nat.sub_diag;destruct a2;reflexivity.
   + replace(S i)with(i+1)by lia;apply(after _ _ _ _ _ hit);cbn [entries nth_error].
     destruct a1;reflexivity.
 - cbn [meaning instruction local];rewrite(value _ scope (S i) a);[reflexivity|].
   replace(S i)with(i+1)by lia;apply(after _ _ _ _ _ hit);destruct a;reflexivity.
 - cbn [meaning instruction local];assert(found:nth_error(entries p)(S i)=Some a).
   { replace(S i)with(i+1)by lia;apply(after _ _ _ _ _ hit);destruct a;reflexivity. }
   split;intros yes x;apply(value _ scope _ _ found),yes.
Qed.
End Interpret.
Print Assumptions full.
