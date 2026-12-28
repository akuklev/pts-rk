From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra.
From PTSrk.ExplicitPTS.research Require Import RadixPositiveErase.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A synchronized eraser visits its root once and starts all children
    together. In a list of k completion times, the first signal passes
    through k-1 joins, the next through k-2, and the last is forwarded
    directly. This models the costs of the fork and wait chain before
    compilation into interaction rules. *)
Fixpoint finish (times : list nat) : nat :=
  match times with
  | [] => 0
  | t :: ts => Nat.max (t + length ts) (finish ts)
  end.

Lemma finish_bound ts :
  finish ts <= fold_right Nat.max 0 ts + Nat.pred (length ts).
Proof. induction ts; cbn [finish fold_right length]; lia. Qed.

Section Erasure.
Context {T A : Set} (positive : T -> bool) (arity : T -> nat) (cap : nat).

Fixpoint height (t : term T A) : nat :=
  match t with
  | var _ => 0
  | node _ xs => S (fold_right Nat.max 0 (map height xs))
  end.

Fixpoint internal (t : term T A) : nat :=
  match t with
  | var _ | node _ [] => 0
  | node _ xs => S (fold_right Nat.add 0 (map internal xs))
  end.

Fixpoint work (t : term T A) : nat :=
  match t with
  | var _ => 0
  | node _ xs =>
      1 + Nat.pred (length xs) + fold_right Nat.add 0 (map work xs)
  end.

Fixpoint depth (t : term T A) : nat :=
  match t with
  | var _ => 0
  | node _ xs => S (finish (map depth xs))
  end.

Definition costs (t : term T A) :=
  work t + internal t + 1 = 2 * agents t /\
  depth t <= (cap + 1) * height t.

Lemma children_costs xs :
  Forall (fun t => owned positive arity cap t = true -> costs t) xs ->
  forallb (owned positive arity cap) xs = true ->
  fold_right Nat.add 0 (map work xs) +
    fold_right Nat.add 0 (map internal xs) + length xs =
    2 * fold_right Nat.add 0 (map agents xs) /\
  fold_right Nat.max 0 (map depth xs) <=
    (cap + 1) * fold_right Nat.max 0 (map height xs).
Proof.
  induction 1 as [|t ts Step _ IH]; [cbn; lia|].
  cbn [forallb]. rewrite andb_true_iff. intros [T0 Ts].
  destruct (Step T0) as [W D]. destruct (IH Ts) as [Ws Ds].
  cbn [map fold_right length]. split.
  - lia.
  - rewrite <- Nat.mul_max_distr_l. now apply Nat.max_le_compat.
Qed.

Theorem synchronized (t : term T A) :
  owned positive arity cap t = true ->
  work t + internal t + 1 = 2 * agents t /\
  depth t <= (cap + 1) * height t.
Proof.
  change (owned positive arity cap t = true -> costs t).
  induction t using terms; [discriminate|].
  cbn [owned]. rewrite !andb_true_iff, Nat.leb_le, Nat.eqb_eq.
  intros [[[_ Cap] Size] All].
  destruct (children_costs H All) as [W D].
  unfold costs. split.
  - destruct xs; cbn [work internal agents length map fold_right] in *; lia.
  - pose proof (finish_bound (map depth xs)) as J.
    rewrite length_map in J. cbn [depth height]. rewrite Nat.mul_succ_r. lia.
Qed.
End Erasure.

Print Assumptions synchronized.
