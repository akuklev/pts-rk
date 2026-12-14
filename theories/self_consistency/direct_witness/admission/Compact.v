(** Execute the body once in the loop step, including at index zero.
    The input agreement is the same one used by the published compiler. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Import Machine Observation.
From DirectAdmission Require Import Flat.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Definition step p := andp prev (Then (Both Head param) p).
Definition scan1 bound p := loop (succ bound) Id one (step p).

Lemma inclusive bound body x n f : run bound x = num n ->
 (forall k, run body (fork (num k) x) = num (encode_bool (f k))) ->
 run (scan1 bound body) x = num (encode_bool (scan f n)).
Proof.
 intros L H. unfold scan1. rewrite (execute _ _ _ _ _ (S n))
  by (cbn [succ run num]; now rewrite L).
 clear L. induction n as [|n IH].
 - change (run (step body) (fork tip (fork (num 1) x)) = num (encode_bool (f 0))).
   unfold step. rewrite (bool_and prev (Then (Both Head param) body) (fork tip (fork (num 1) x)) true (f 0) eq_refl (H 0)). reflexivity.
 - change (run (step body) (fork (num (S n)) (fork (loop_run (S n) x one (step body)) x)) = num (encode_bool (scan f (S n)))). unfold step at 1. apply bool_and; [exact IH|apply H].
Qed.

Fixpoint compiler F := match F with
 | Atom a => atom_prog a | PBot=>Nil
 | PAnd a b => andp (compiler a) (compiler b)
 | POr a b => inv (andp (inv (compiler a)) (inv (compiler b)))
 | PImp a b => inv (andp (compiler a) (inv (compiler b)))
 | PAll i a => scan1 (slot i) (compiler a)
 | PEx i a => inv (scan1 (slot i) (inv (compiler a)))
 end.
Theorem exact_run F : forall x v, agrees x v ->
 run (compiler F) x = num (encode_bool (eval F v)).
Proof.
 induction F; intros x v H; cbn [compiler eval].
 - now apply atoms.
 - reflexivity.
 - rewrite <- Bool.negb_involutive with (b:=(_ || _)%bool), negb_orb,negb_involutive.
   apply bool_not,bool_and; [apply IHF1|apply bool_not,IHF2]; exact H.
 - apply bool_and; auto.
 - rewrite <- Bool.negb_involutive with (b:=(_ || _)%bool), negb_orb.
   apply bool_not,bool_and; apply bool_not; auto.
 - apply inclusive; [apply H|intro; apply IHF,pushed,H].
 - apply bool_not,inclusive; [apply H|intro; apply bool_not,IHF,pushed,H].
Qed.
Theorem scan_one_copy lim p :
 (instructions (scan1 lim p) = instructions lim + instructions p + (instructions (scan1 Id Id)-2))%N.
Proof.
 cbn [scan1 step loop succ one prev param andp times plus nonzero instructions]. lia.
Qed.
Print Assumptions exact_run.
Print Assumptions scan_one_copy.
