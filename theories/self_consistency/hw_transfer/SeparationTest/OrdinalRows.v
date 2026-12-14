(** The semantic top is k. The larger packing grid supplies addresses only. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Validation FiniteTable.
From ModelData Require Table Auxiliary.
From OrdinalTable Require Raw.

Definition last k (_ b:nat) := Nat.min b k.
Definition edges k := Table.payload k Nat.ltb.
Definition diagonal k := Table.payload k Nat.eqb.
Definition inclusion k := Table.payload k Nat.leb.
Definition pointers k := Auxiliary.pointers k (last k).

Definition tuple k i := match i with
 | 0 | 1 => k
 | 2 => Table.period k
 | 3 => edges k
 | 4 => diagonal k
 | 5 => inclusion k
 | 6 => Auxiliary.pointer_period k
 | 7 | 8 => pointers k
 | 9 => diagonal k
 | _ => 0 end.
Definition env k i := tuple k (S i).

Local Lemma inside k x : x<=k -> x<Table.size k.
Proof. intro paid;apply Table.top_spec. pose proof (Raw.height k);lia. Qed.

Theorem member k x y (hx:x<=k)(hy:y<=k) :
 Validation.entry (env k 1)(env k 2) x y <-> x<y.
Proof. change (Validation.entry (Table.period k)(edges k) x y <-> x<y).
 unfold Validation.entry,edges;rewrite Table.read by now apply inside. apply Nat.ltb_lt. Qed.
Theorem image k x y (hx:x<=k)(hy:y<=k) :
 Validation.entry (env k 1)(env k 3) x y <-> x=y.
Proof. unfold env;change (Validation.entry (Table.period k)(diagonal k) x y <-> x=y).
 unfold Validation.entry,diagonal;rewrite Table.read by now apply inside. apply Nat.eqb_eq. Qed.
Theorem subset k x y (hx:x<=k)(hy:y<=k) :
 Validation.entry (env k 1)(env k 4) x y <-> x<=y.
Proof. change (Validation.entry (Table.period k)(inclusion k) x y <-> x<=y).
 unfold Validation.entry,inclusion;rewrite Table.read by now apply inside. apply Nat.leb_le. Qed.
Theorem chosen k x y z (hx:x<=k)(hy:y<=k)(hz:z<=k) :
 Validation.entry (env k 5)(env k 6) (FiniteTable.address x y) z <-> z=y.
Proof.
 change (Validation.entry (Auxiliary.pointer_period k)(pointers k)(FiniteTable.address x y) z <-> z=y).
 unfold pointers. rewrite Auxiliary.pointer_read; [unfold last;now rewrite Nat.min_l| | | |].
 all: pose proof (Raw.height k);try lia. intros a b;unfold last;pose proof (Nat.le_min_r b k);lia.
Qed.
Print Assumptions member.
Print Assumptions chosen.
