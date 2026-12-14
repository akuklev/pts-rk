(** Evaluate the eight literal hierarchy checks and column antisymmetry on
    the ordinal tuple. The winner and the counterexample both read column 2
    of their input pair: respectively b in (a,b), and h in (b,h). *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require FiniteTable Validation.
From TableHierarchy Require Check.
From ModelPacking Require Reflection.
From SelectedModel Require Certificate.
From SeparationTest Require OrdinalRows.
Import ListNotations.
Module Q := TableHierarchy.Check.

Definition cell c x y z : Prop := match c with
 | Q.member => x<y | Q.image => x=y | Q.included => x<=y
 | Q.winner | Q.counter => z=y end.
Fixpoint eval k v q : Prop :=
 let x := fun i=>v(20+i) in match q with
 | Q.bit c i j l => cell c (x i)(x j)(x l)
 | Q.same i j => x i=x j | Q.bottom => False
 | Q.both p r => eval k v p /\ eval k v r
 | Q.arr p r => eval k v p -> eval k v r
 | Q.every i p => forall a,a<=k -> eval k (set v (20+i) a) p
 | Q.some_ i p => exists a,a<=k /\ eval k (set v (20+i) a) p end.

Definition ready k v :=
 (forall i,i<8 -> v i=OrdinalRows.env k i) /\ (forall i,v(20+i)<=k).
Lemma start k : ready k (OrdinalRows.env k).
Proof. split;[reflexivity|intros;change(0<=k);lia]. Qed.
Lemma update k v i a (ok:ready k v)(fit:a<=k) : ready k(set v (20+i)a).
Proof.
 destruct ok as [pars vars];split;intro j;unfold set.
 - intro small;rewrite (proj2(Nat.eqb_neq j (20+i)) ltac:(lia));now apply pars.
 - destruct(20+j=?20+i);auto.
Qed.
Lemma physical_cell k v c i j l (ok:ready k v) :
 Validation.holds v (Q.expand (Q.bit c i j l)) <-> cell c (v(20+i))(v(20+j))(v(20+l)).
Proof.
 destruct ok as [pars vars]. destruct c;cbn [Q.expand Q.field cell];
 rewrite Validation.row_iff by (first [discriminate|intro;reflexivity]).
 - rewrite (pars 1 ltac:(lia)),(pars 2 ltac:(lia));apply OrdinalRows.member;apply vars.
 - rewrite (pars 1 ltac:(lia)),(pars 3 ltac:(lia));apply OrdinalRows.image;apply vars.
 - rewrite (pars 1 ltac:(lia)),(pars 4 ltac:(lia));apply OrdinalRows.subset;apply vars.
 - rewrite (pars 5 ltac:(lia)),(pars 6 ltac:(lia));apply OrdinalRows.chosen;apply vars.
 - rewrite (pars 5 ltac:(lia)),(pars 7 ltac:(lia));apply OrdinalRows.chosen;apply vars.
Qed.
Lemma read k q : forall v,ready k v -> (Validation.holds v (Q.expand q) <-> eval k v q).
Proof.
 induction q;intros v ok.
 - apply (physical_cell k v c i j k0 ok).
 - reflexivity.
 - reflexivity.
 - cbn [Q.expand Validation.holds eval];now rewrite IHq1,IHq2 by exact ok.
 - cbn [Q.expand Validation.holds eval];now rewrite IHq1,IHq2 by exact ok.
 - cbn [Q.expand eval];unfold Q.top;rewrite Reflection.all_eval by lia.
   rewrite (proj1 ok 0 ltac:(lia));split;intros all a fit;apply IHq;
   try apply(update k v i a ok fit);now apply all.
 - cbn [Q.expand eval];unfold Q.top;rewrite Reflection.ex_eval by lia.
   rewrite (proj1 ok 0 ltac:(lia));split;intros [a [fit h]];exists a;split;
   try exact fit;apply IHq;auto using update.
Qed.
Lemma clause k v q (listed:In q Q.clauses) : eval k v q.
Proof.
 destruct listed as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
 - intros a fit;exists a;split;[exact fit|reflexivity].
 - intros a fa b fb h fh;change (a=b -> a=h -> b=h);congruence.
 - intros a fa b fb;exists b;split;[exact fb|reflexivity].
 - intros b fb h fh;exists h;split;[exact fh|reflexivity].
 - intros b fb h fh u fu;change(b<=h -> u<b -> u<h);lia.
 - intros b fb h fh u fu;change(~b<=h -> u=h -> u<b /\ ~u<h);lia.
 - intros a fa b fb va fva z fz h fh;change(a=va -> b<va -> z=b -> z=h -> z<a /\ b<=h);lia.
 - intros a fa b fb va fva z fz h fh;change(a=va -> z<a -> z=h -> b<=h -> b<va);lia.
Qed.
Theorem hierarchy k : Validation.holds (OrdinalRows.env k) Q.validator.
Proof.
 unfold Q.validator. assert (each:forall qs, incl qs Q.clauses ->
   Validation.holds (OrdinalRows.env k) (fold_right Both (Eq (N 0)(N 0))(map Q.expand qs))).
 { induction qs as [|p qs ih];intro sub;[reflexivity|]. split.
   - apply(proj2(read k p _ (start k))),clause,sub;now left.
   - apply ih;intros s inside;apply sub;now right. }
 apply each,incl_refl.
Qed.
Theorem antisym k : Validation.holds (OrdinalRows.env k) (Q.expand Certificate.antisym).
Proof. apply(proj2(read k _ _ (start k)));intros a fa b fb;change(a<=b -> b<=a -> a=b);lia. Qed.
Print Assumptions hierarchy.
Print Assumptions antisym.
