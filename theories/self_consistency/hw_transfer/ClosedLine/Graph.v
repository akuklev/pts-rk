(** Width and slot count are externally supplied capacities. Exactly one
    occurrence of each possible index and payload length is considered;
    neither the old proof nor the formula syntax is enumerated. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require BitAccess Syntax.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ClosedLine Require Wire.

Fixpoint cases upto (P:nat->stmt) :=
 match upto with 0=>Bot | S r=>Either(cases r P)(P r) end.
Lemma cases_holds v n P : Validation.holds v(cases n P) <->
 exists j,j<n /\ Validation.holds v(P j).
Proof.
 induction n;[cbn;split;[contradiction|intros [i [bad _]];lia]|].
 cbn [cases Validation.holds].
 rewrite IHn. split.
 - intros [[j [lt hit]]|hit];[exists j|exists n];split;auto;lia.
 - intros [j [lt hit]];destruct(Nat.eq_dec j n)as[->|diff];[now right|left;exists j;split;auto;lia].
Qed.
Lemma cases_bounded n P (ok:forall j,Reflection.bounded(P j)):Reflection.bounded(cases n P).
Proof. induction n;constructor;auto. Qed.

(** The two division witnesses are bounded by the packed input word. *)
Definition digit D i := witness 7 (V 0)
 (Both (Le (Times(V 7)(N(2^(D*i))))(V 0))
 (Both (Not(Le(Times(Next(V 7))(N(2^(D*i))))(V 0)))
 (Both (Le(Next(V 3))(N(2^D)))
 (witness 8 (V 0)(Eq(V 7)(Plus(Times(V 8)(N(2^D)))(V 3))))))).
Lemma digit_at v D i : Validation.holds v(digit D i) <->
 v 3=N.to_nat(BitAccess.field_at D (N.of_nat(v 0)) i).
Proof.
 rewrite BitAccess.field_at_arithmetic,N2Nat.inj_mod,N2Nat.inj_div,Nat2N.id,!Wire.exponent.
 set (p:=2^(D*i));set(b:=2^D).
 assert(P:0<p)by(unfold p;apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 assert(B:0<b)by(unfold b;apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 change ((exists q,q<=v 0 /\ q*p<=v 0 /\ ~S q*p<=v 0 /\ S(v 3)<=b /\
   exists z,z<=v 0 /\ q=z*b+v 3) <-> v 3=v 0 / p mod b).
 split.
 - intros [q [_ [lo [hi [rem [z [_ prod]]]]]]].
   assert(Q:q=v 0/p)by(apply Nat.div_unique with (r:=v 0-q*p);nia).
   rewrite <-Q. apply Nat.mod_unique with (q:=z);nia.
 - intro H. exists(v 0/p). pose proof(Nat.div_mod (v 0) p ltac:(lia)).
   pose proof(Nat.mod_upper_bound(v 0)p ltac:(lia)).
   pose proof(Nat.div_mod (v 0/p) b ltac:(lia)).
   pose proof(Nat.mod_upper_bound(v 0/p)b ltac:(lia)).
   repeat split;try nia. exists(v 0/p/b);split;nia.
Qed.

Definition all_head := Wire.B.Atom 6.
Definition scale k := 2^k.
Definition fork_test left len_l right len_r result :=
 Eq (Plus result(N(scale len_r)))
    (Plus (Times (Plus left(N(2*scale len_l)))(N(scale len_r))) right).
Definition shape i k := Both (Le(N(scale k))(V 3))
 (Both (Le(Next(V 3))(N(scale(S k))))
 (Both (Eq(V 5)(N(Wire.code(Wire.reason i))))
 (Both (fork_test (N(Wire.code all_head))(Wire.width all_head)(V 3)k(V 4))
       (fork_test (V 4)(S(Wire.width all_head+k))(V 5)(Wire.width(Wire.reason i))(V 6))))).
Definition reference D i := Both (Eq(V 2)(N i)) (Both (digit D i)(cases D(shape i))).
Definition manifest D slots := Both (Le(Next(V 2))(V 1))
 (Both (Le(V 1)(N slots)) (cases slots (reference D))).

Local Ltac bounds := repeat first [apply cases_bounded;intro|apply Reflection.b_ex;[discriminate|]
 |apply Reflection.b_both|apply Reflection.b_arr|apply Reflection.b_eq|apply Reflection.b_le|apply Reflection.b_bot].
Lemma bounded D slots : Reflection.bounded(manifest D slots).
Proof. unfold manifest,reference,shape,digit,fork_test,Not;bounds. Qed.
Print Assumptions digit_at.
Print Assumptions bounded.
