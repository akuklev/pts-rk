From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
Import ListNotations.
Set Implicit Arguments.

(** The packet takes the last eight fields of one input. Fields of
    its partner can precede or follow that interval in the boundary.
    The new active pair presents the packet first, then the receiver. *)
Section Carrier.
Context {A : Type}.

Definition bundle (fields : list A) (start : nat) :=
  (firstn 8 (skipn start fields),
   firstn start fields ++ skipn (start + 8) fields).

Definition unbundle start (parts : list A * list A) :=
  firstn start (snd parts) ++ fst parts ++ skipn start (snd parts).

Theorem carrier fields start :
  start + 8 <= length fields -> length fields <= 16 ->
  let parts := bundle fields start in
  length (fst parts) = 8 /\ length (snd parts) <= 8 /\
  unbundle start parts = fields.
Proof.
  intros L U. unfold unbundle, bundle. cbn [fst snd].
  rewrite length_firstn, length_skipn, length_app, length_firstn, length_skipn.
  split; [lia|]. split; [lia|].
  rewrite firstn_app, skipn_app, length_firstn, firstn_firstn, skipn_firstn_comm.
  replace (start - Nat.min start (length fields)) with 0 by lia.
  rewrite Nat.min_id, Nat.sub_diag. rewrite !firstn_O, !skipn_O.
  rewrite app_nil_r. replace (start + 8) with (8 + start) by lia.
  rewrite <- skipn_skipn, !firstn_skipn. reflexivity.
Qed.

Definition position start k :=
  if k <? start then 8 + k
  else if k <? start + 8 then k - start else k.

Theorem packet_slot (l m r : list A) k :
  length m = 8 ->
  nth_error (m ++ l ++ r) (position (length l) k) =
  nth_error (l ++ m ++ r) k.
Proof.
  intros M. unfold position.
  destruct (Nat.ltb_spec k (length l)).
  - rewrite nth_error_app2, (nth_error_app1 l (m ++ r)) by lia.
    replace (8 + k - length m) with k by lia. apply nth_error_app1. lia.
  - rewrite (nth_error_app2 l (m ++ r)) by lia.
    destruct (Nat.ltb_spec k (length l + 8)).
    + rewrite !nth_error_app1 by lia. reflexivity.
    + rewrite !nth_error_app2 by lia. f_equal. lia.
Qed.
End Carrier.

(** Partition a graph into the agents built now and those built later.
    Boundary ports belong to the first side. Orient a crossing from
    the first side to the second. Wires internal to a side stay put. *)
Section Cut.
Context {A : Type} (later : A -> bool).
Definition crosses (w : A * A) := xorb (later (fst w)) (later (snd w)).
Definition direct (w : A * A) :=
  if andb (crosses w) (later (fst w)) then (snd w, fst w) else w.

Definition across wires := map direct (filter crosses wires).
Definition retained wires := filter (fun w => negb (crosses w)) wires.

(** The two new principals expose the cut in order. With d crossings
    the first takes max(0,d-8) slots and the second takes the rest. *)
Definition slots (xs : list A) :=
  (firstn (length xs - 8) xs, skipn (length xs - 8) xs).

Theorem cut_width xs :
  length xs <= 16 ->
  length (fst (slots xs)) <= 8 /\ length (snd (slots xs)) <= 8.
Proof.
  unfold slots. cbn [fst snd]. rewrite length_firstn, length_skipn. lia.
Qed.

Definition plug wires :=
  let links := across wires in
  let ends := slots (map fst links) in
  retained wires ++ combine (fst ends ++ snd ends) (map snd links).

Lemma zip_ports (ws : list (A * A)) :
  combine (map fst ws) (map snd ws) = ws.
Proof. induction ws as [|[x y] ws IH]; cbn; congruence. Qed.

Theorem rejoin wires :
  Permutation (plug wires) (map direct wires).
Proof.
  unfold plug, slots. cbn [fst snd].
  rewrite firstn_skipn, zip_ports.
  unfold retained, across. induction wires as [|w ws IH]; [constructor|].
  cbn [filter map]. destruct (crosses w) eqn:E; cbn [negb map app].
  - eapply Permutation_trans; [apply Permutation_sym, Permutation_middle|].
    now apply perm_skip.
  - assert (H : direct w = w) by (unfold direct; rewrite E; reflexivity).
    rewrite <- H at 1. apply perm_skip. exact IH.
Qed.
End Cut.

Print Assumptions carrier.
Print Assumptions packet_slot.
Print Assumptions cut_width.
Print Assumptions rejoin.
