(** A straight-line dictionary. Reference zero denotes the empty tree,
    one the most recent entry. Blocks keep the physical input shallow. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith PArith.Pnat Lia FSets.FMapPositive.
From DirectWitness Require Import Machine.
Import ListNotations.
Definition entry := (nat*nat)%type.
Definition fetch (stack:list tree) (r:nat) := nth r (tip::stack) tip.
Definition write (stack:list tree) (e:entry) :=
 fork (fetch stack (fst e))(fetch stack (snd e))::stack.
Definition decode (s:list entry) := hd tip (fold_left write s []).
Fixpoint equal a b := match a,b with
 | tip,tip=>true | fork x y,fork l r=>andb (equal x l)(equal y r) | _,_=>false end.
Lemma equal_true a b : equal a b=true <-> a=b.
Proof. revert b; induction a; intros []; cbn; try (split;congruence).
 rewrite Bool.andb_true_iff,IHa1,IHa2; split; [intros [-> ->]|intro E; inversion E]; auto. Qed.

(* Pair keys through two positive tries. Lookup remains independent of the
   size of the tree being interned. An independent decoder checks the result. *)
Definition trie := PositiveMap.t (PositiveMap.t positive).
Record state := heap { entries:list entry; last:positive; index:trie }.
Definition initial := heap [] xH (PositiveMap.empty _).
Definition put l r h :=
 let row:=match PositiveMap.find l (index h) with Some row=>row | None=>PositiveMap.empty _ end in
 match PositiveMap.find r row with Some i=>(i,h) | None=>
 let i:=Pos.succ(last h) in
 let ref x:=if Pos.eqb x xH then 0 else Pos.to_nat (Pos.sub i x) in
 (i,heap ((ref l,ref r)::entries h) i
 (PositiveMap.add l (PositiveMap.add r i row)(index h))) end.
Fixpoint visit t h := match t with tip=>(xH,h) | fork a b=>
 let '(l,s):=visit a h in let '(r,s):=visit b s in put l r s end.
Definition candidate t := rev_append (entries(snd(visit t initial))) [].
Definition packed t := candidate t.
Definition valid t := equal (decode(packed t)) t.
Lemma validated t : valid t=true -> decode(packed t)=t.
Proof. apply equal_true. Qed.

Fixpoint digits_pos p (rest:list bool) := match p with xH=>true::rest
 | xI k=>digits_pos k(true::rest) | xO k=>digits_pos k(false::rest) end.
Definition digits n := match N.of_nat n with N0=>[]|Npos p=>digits_pos p [] end.
Definition digit_value (a:nat) (b:bool) := a+a+if b then 1 else 0.
Lemma digits_pos_value p : forall rest,
 fold_left digit_value (digits_pos p rest) 0=fold_left digit_value rest (Pos.to_nat p).
Proof. induction p; intro; cbn [digits_pos]; rewrite ?IHp;
 cbn [fold_left digit_value]; rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO; try reflexivity; f_equal; unfold digit_value; lia. Qed.
Lemma digits_value n : fold_left digit_value (digits n) 0=n.
Proof. unfold digits. generalize (Nat2N.id n). destruct (N.of_nat n) as [|p]; cbn; intros <-;
 [reflexivity|apply digits_pos_value]. Qed.
Fixpoint sequence {A} (f:A->tree) xs := match xs with []=>tip|x::ys=>fork(f x)(sequence f ys)end.
Definition number n := sequence (fun b=>num(encode_bool b)) (digits n).
Definition record (e:entry) := fork(number(fst e))(number(snd e)).
Fixpoint group_from {A} (xs:list A) room (current:list A) := match xs with []=>[rev current]
 | x::ys=>match room with 0=>rev current::group_from ys 31 [x] | S k=>group_from ys k (x::current) end end.
Definition groups {A} (xs:list A) := group_from xs 32 [].
Lemma join_groups {A} (xs:list A) : forall room current,
 concat(group_from xs room current)=rev current++xs.
Proof.
 induction xs; intros n current; cbn [group_from concat]; [reflexivity|].
 destruct n; cbn [concat]; rewrite IHxs; cbn [rev]; rewrite <- ?app_assoc; reflexivity.
Qed.
Lemma groups_ok {A} (xs:list A) : concat(groups xs)=xs.
Proof. apply (join_groups xs 32 []). Qed.
Definition board s := sequence (sequence (sequence (sequence record))) (groups (groups (groups s))).
Print Assumptions validated.
Print Assumptions digits_value.
Print Assumptions groups_ok.
