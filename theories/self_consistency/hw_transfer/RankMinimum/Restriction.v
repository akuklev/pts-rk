(** A validated level contains one CRT table for all prefix powers. Restrict
    its rows to a smaller exponent without replacing either table scalar. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language Certificates GroundLogic Validation.
From ModelPacking Require Import Reflection.
From HierarchyTest Require Graphs Arithmetic.

Definition body:=Both (functional 6 7 8 power(V 1))
 (Both(power(N 0)(N 1))(Both(power(V 0)(V 1))
    (increment power(fun a b=>Eq b(Plus a a))(V 0)(V 1)))).
Definition block := witness 14 (V 16)(witness 15 (V 16)
 (Both(Le(Next(V 15))(V 1))(Eq(V 16)(Plus(Times(Next(Plus(V 14)(V 14)))(V 1))(V 15))))).
Local Ltac bounds := repeat first[apply b_both|apply b_arr|apply b_either|
 apply b_all;[discriminate|]|apply b_ex;[discriminate|]|apply b_eq|apply b_le|apply b_bot].
Definition body_bound : bounded body. Proof. bounds. Defined.
Definition block_bound : bounded block. Proof. bounds. Defined.
Definition certificate := Both(Le(V 9)(V 1))(Both(Le(V 0)(V 1))(Both(Le(N 1)(V 1))checked)).
Definition cert_bound : bounded certificate. Proof. bounds. Defined.

Lemma prefix v (C:Validation.holds v certificate) i (fit:i<=v 0):
 let p:=2^i in p<=v 1 /\ Validation.holds(set(set v 0 i)1 p)body.
Proof.
 destruct C as [L [M [Z [P [R [PB [RB [RE [PE [PS RS]]]]]]]]]].
 pose(fn:=function_read v 2 3 (or_introl eq_refl)(or_introl eq_refl)P).
 pose(fr:=function_read v 4 5 (or_intror eq_refl)(or_intror eq_refl)R).
 unfold power,rank in PB,RB,RE.
 apply row_iff in PB,RB,RE;try discriminate;try(intros;reflexivity).
 pose(pow:=read_power _ _ _ L Z fn PB(power_steps _ PS)).
 destruct(read_rank _ _ _ _ _ M L fr fn RB(rank_steps _ RS)pow (v 0)(Nat.le_refl _))as [sz last].
 assert(endrow:v 9=FiniteCodes.tower(v 0))by(exact(fr _ _ _ M L sz RE last)).
 assert(ii:i<=v 9)by(rewrite endrow;pose proof(Arithmetic.height_le(v 0));lia).
 destruct(pow i ii)as [small hit];split;[exact small|].
 split.
 - intros j dj x dx y dy [X Y]. unfold power in X,Y;apply row_iff in X,Y;try discriminate;try(intros;reflexivity).
   change(j<=2^i)in dj;change(x<=2^i)in dx;change(y<=2^i)in dy.
   exact(fn j x y (Nat.le_trans _ _ _ dj small) (Nat.le_trans _ _ _ dx small) (Nat.le_trans _ _ _ dy small) X Y).
 - split;[unfold power;rewrite row_iff by(first[discriminate|intros;reflexivity]);exact PB|].
   split;[unfold power;rewrite row_iff by(first[discriminate|intros;reflexivity]);exact hit|].
   intros j dj ne;change(j<=i)in dj;change(j<>i)in ne.
   assert(sj:S j<=i)by lia.
   exists (2^j);split;[apply Nat.pow_le_mono_r;lia|].
   exists (2^(S j));split;[apply Nat.pow_le_mono_r;lia|].
   split;[unfold power;rewrite row_iff by(first[discriminate|intros;reflexivity]);exact(proj2(pow j (Nat.le_trans _ _ _ dj ii)))|].
   split;[unfold power;rewrite row_iff by(first[discriminate|intros;reflexivity]);exact(proj2(pow (S j) (Nat.le_trans _ _ _ sj ii)))|].
   change(2^(S j)=2^j+2^j);cbn;lia.
Qed.
Print Assumptions prefix.
