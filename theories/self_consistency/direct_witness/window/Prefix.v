(** The finite run is built from the row observations alone, before any
    progress or row truth is available. The same program selects every index. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Import Fold.
Import Core Structural.
Section Rows.
Variable row : nat -> bool.
Fixpoint history n := match n with 0=>true|S i=>history i && row i end%bool.
Definition step i := progress (history i) (row i).
Fixpoint good n := match n with 0=>true|S i=>good i && step i end%bool.
Fixpoint entries n : certified(good n,history n) :=
 match n with
 | 0=>exist _ start start_typed
 | S i=>advance (append false (good i)(history i)(row i)) (entries i)
 end.
Definition last i : certified(good(S i),row i) :=
 advance (append true (good i)(history i)(row i)) (entries i).
Lemma weaken_to src dst h : (dst=true->src=true) -> certified(src,h) -> certified(dst,h).
Proof.
 destruct src,dst;intros allowed receipt;try exact receipt.
 - exact(advance(weaken h)receipt).
 - discriminate (allowed eq_refl).
Defined.
Lemma earlier n m : n<=m -> good m=true -> good n=true.
Proof.
 intros h;induction h;auto. cbn;rewrite Bool.andb_true_iff;tauto.
Qed.
Definition select r i (bound:i<=r) : certified(good(S r),row i) :=
 weaken_to (good(S i)) (good(S r)) (row i) (earlier _ _ (proj1(Nat.succ_le_mono _ _)bound)) (last i).
Lemma scanned n : Observation.scan step n=good(S n).
Proof. induction n;[reflexivity|cbn [Observation.scan good] in *;congruence]. Qed.
End Rows.
Print Assumptions select.
