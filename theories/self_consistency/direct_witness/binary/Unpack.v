(** Execute the dictionary in the same seven-instruction language as the
    checker. The iteration counter does not inspect the list payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From DirectWitness Require Import Machine.
From DirectBinary Require Import Dictionary.
Import ListNotations.
Definition advance body := Both (Then Head Tail)
 (Then (Both (Then Head Head) Tail) body).
Definition each body := Then (loop Head Id Id (Then prev (advance body))) Tail.
Lemma iterate_const f fuel start :
 iterate start (fun _ x=>f x) fuel=Nat.iter (count fuel) f start.
Proof. induction fuel; cbn [iterate count Nat.iter]; [reflexivity|change (f (iterate start (fun _ x=>f x) fuel2)=f (Nat.iter (count fuel2) f start)); now rewrite IHfuel2]. Qed.
Lemma scan_cursor body stream stack : run (each body) (fork stream stack)=
 right(Nat.iter(count stream)(run(advance body))(fork stream stack)).
Proof. unfold each,loop; cbn [run left right prev]; rewrite <- iterate_const; reflexivity. Qed.
Lemma each_ok A {B:Type} (xs:list A) f step (update:B->A->B) (encode:B->tree) :
 (forall a s,run step (fork (f a)(encode s))=encode(update s a)) ->
 forall s, run (each step)(fork(sequence f xs)(encode s))=encode(fold_left update xs s).
Proof.
 intros U; induction xs; intro s; rewrite scan_cursor in *; [reflexivity|].
 cbn [sequence count fold_left]. rewrite Nat.iter_succ_r.
 change (right(Nat.iter(count(sequence f xs))(run(advance step))
   (fork(sequence f xs)(run step(fork(f a)(encode s)))))=encode (fold_left update xs(update s a))).
 rewrite U,<-scan_cursor; apply IHxs.
Qed.
Definition bit := plus (plus Tail Tail) Head.
Definition integer := Then (Both Id Nil)(each bit).
Lemma integer_ok n : run integer (number n)=num n.
Proof. unfold integer,number; cbn [run]. rewrite <- (digits_value n) at 2.
 refine (each_ok bool (digits n) (fun b=>num(encode_bool b)) bit digit_value num _ 0).
 intros b a; unfold bit,digit_value. apply add_run; [apply add_run|destruct b];reflexivity.
Qed.
Definition dropn := loop Head Tail Id (Then prev Tail).
Lemma drop_ok n s : run dropn(fork(num n)s)=Nat.iter n right s.
Proof. unfold dropn,loop; cbn [run left right prev].
 change (iterate s (fun _ a=>right a)(num n)=Nat.iter n right s).
 rewrite iterate_const,count_num; reflexivity. Qed.
Definition reference := Then (Both (Then Head integer)(Both Nil Tail)) (Then dropn Head).
Lemma reference_ok n s : run reference(fork(number n)(sequence (fun x=>x) s))=fetch s n.
Proof. unfold reference; cbn [run left right]; rewrite integer_ok,drop_ok.
 change (left(Nat.iter n right(sequence (fun x=>x)(tip::s)))=nth n (tip::s) tip).
 generalize (tip::s) as xs; induction n; intros xs; [destruct xs;reflexivity|].
 rewrite Nat.iter_succ_r. destruct xs; [specialize (IHn []); destruct n; exact IHn|apply IHn].
Qed.
Definition write_one := Both (Both (Then (Both (Then Head Head) Tail) reference)
 (Then (Both (Then Head Tail) Tail) reference)) Tail.
Lemma writes e s : run write_one (fork(record e)(sequence (fun t=>t) s))=
 sequence (fun t=>t)(write s e).
Proof. destruct e; unfold write_one,record; cbn [run left right fst snd write sequence].
 now rewrite !reference_ok. Qed.
Definition decoder := Then (Both Id Nil)(Then (each(each(each(each write_one)))) Head).
Lemma batch {A} (xs:list(list A)) f step (update:list tree->A->list tree)
 (H:forall i s,run step(fork(f i)(sequence (fun x=>x)s))=sequence (fun x=>x)(update s i)) :
 forall s,run(each(each step))(fork(sequence(sequence f) xs)(sequence (fun x=>x)s))=
 sequence (fun x=>x)(fold_left update (concat xs)s).
Proof.
 intro s. rewrite (each_ok _ xs (sequence f) (each step) (fun st ys=>fold_left update ys st) (sequence (fun x=>x)) (fun ys=>each_ok _ ys f step update _ H)).
 revert s;induction xs; intro; cbn; [reflexivity|rewrite fold_left_app;apply IHxs].
Qed.
Theorem decoder_ok s : run decoder(board s)=decode s.
Proof.
 unfold decoder,board; cbn [run].
 assert (C:forall xs stack, run (each(each write_one))(fork(sequence(sequence record)xs)(sequence (fun x=>x)stack))=
 sequence (fun x=>x)(fold_left write (concat xs)stack)) by (intros;eapply batch,writes).
 remember (groups(groups(groups s))) as chunks.
 change (left(run(each(each(each(each write_one))))(fork (sequence (sequence (sequence (sequence record))) chunks)(sequence (fun x=>x) [])))=decode s).
 rewrite (batch chunks _ (each(each write_one)) (fun st xs=>fold_left write (concat xs)st) C).
 subst chunks; rewrite groups_ok. unfold decode.
 assert (L:forall xs st,fold_left (fun st ys=>fold_left write (concat ys)st) xs st=
 fold_left write (concat(concat xs)) st).
 { induction xs;intro;cbn;[reflexivity|rewrite concat_app,fold_left_app;apply IHxs]. }
 rewrite L,!groups_ok. destruct(fold_left write s []);reflexivity.
Qed.
Print Assumptions integer_ok.
Print Assumptions decoder_ok.
