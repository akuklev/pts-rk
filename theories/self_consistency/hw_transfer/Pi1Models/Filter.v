(** A filter deciding a specified countable list of tests. Each stage keeps
    an unbounded half of the previous cell. No choice of an ultrafilter on
    the powerset of N is needed. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import HSetSemantics.
Unset Implicit Arguments.

Definition unbounded (A : nat -> Prop) := forall k, exists i, k <= i /\ A i.
Definition refine A (B : nat -> Prop) i :=
 A i /\ (unbounded (fun j => A j /\ B j) -> B i) /\
        (~ unbounded (fun j => A j /\ B j) -> ~ B i).

Section Filter.
Variable tests : nat -> nat -> Prop.
Fixpoint cell n : nat -> Prop :=
 match n with 0 => fun _ => True | S k => refine (cell k) (tests k) end.

Lemma nested k n : k <= n -> forall i, cell n i -> cell k i.
Proof. induction 1; intros i h; [exact h|apply IHle; exact (proj1 h)]. Qed.

Lemma live (classic : h_classical) n : unbounded (cell n).
Proof.
 induction n as [|n ih].
 - intro k; now exists k.
 - destruct (classic (unbounded (fun j => cell n j /\ tests n j) \/
                     ~ unbounded (fun j => cell n j /\ tests n j)) ltac:(tauto)) as [yes|no].
   + intro k; destruct (yes k) as [i [hi [c b]]]; exists i; split; [exact hi|].
     cbn [cell]; unfold refine; tauto.
   + assert (bounded : exists k, forall i, k <= i -> cell n i -> ~tests n i).
     { apply classic; intro none; apply no; intro k; apply classic; intro absent.
       apply none; exists k; intros i hi c b; apply absent; now exists i. }
     destruct bounded as [k after]; intro j; destruct (ih (Nat.max k j)) as [i [hi c]].
     exists i; split; [lia|]. cbn [cell]; unfold refine; intuition; apply (after i); auto; lia.
Qed.

Definition large (P : nat -> Prop) := exists k n, forall i, k <= i -> cell n i -> P i.
Lemma tail k : large (fun i => k <= i).
Proof. exists k,0; auto. Qed.
Lemma all (P : nat -> Prop) : (forall i, P i) -> large P.
Proof. intros h; exists 0,0; auto. Qed.
Lemma map (P Q : nat -> Prop) : (forall i, P i -> Q i) -> large P -> large Q.
Proof. intros f [k [n h]]; exists k,n; auto. Qed.
Lemma join (P Q R : nat -> Prop) :
 (forall i, P i -> Q i -> R i) -> large P -> large Q -> large R.
Proof.
 intros f [k [n h]] [l [m g]]. exists (Nat.max k l),(Nat.max n m).
 intros i hi c; apply f.
 - apply h; [lia|exact (nested n _ (Nat.le_max_l _ _) i c)].
 - apply g; [lia|exact (nested m _ (Nat.le_max_r _ _) i c)].
Qed.
Lemma proper (classic : h_classical) : ~large (fun _ => False).
Proof. intros [k [n h]]; destruct (live classic n k) as [i [hi c]]; exact (h i hi c). Qed.
Lemma decide (classic : h_classical) n : large (tests n) \/ large (fun i => ~tests n i).
Proof.
 destruct (classic (unbounded (fun j => cell n j /\ tests n j) \/
                    ~unbounded (fun j => cell n j /\ tests n j)) ltac:(tauto)) as [yes|no].
 - left; exists 0,(S n); intros i _ [_ [keep _]]; auto.
 - right; exists 0,(S n); intros i _ [_ [_ keep]]; auto.
Qed.
End Filter.

