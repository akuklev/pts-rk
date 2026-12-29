From Stdlib Require Import Lists.List Sorting.Permutation.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction
  RadixWordScan RadixLookup RadixReplyMachine RadixReplyController
  RadixReplyCollect RadixReplyValues RadixReplyRows.
Import ListNotations.
Set Implicit Arguments.

(** A packet describes the ports left open by a nonempty subtree.
    Only a subtree starting with a reader needs the preceding word.
    Only a subtree containing a write can supply a new word. *)
Inductive packet :=
| Reads (deliver : word -> result)
| Both (deliver : word -> result) (last : bits)
| Writes (answers : result) (last : bits).

Definition receive_word p src :=
  match p with
  | Reads f | Both f _ => f src
  | Writes v _ => v
  end.

Definition outgoing p (src : word) :=
  match p with
  | Reads _ => src
  | Both _ w | Writes _ w => Some w
  end.

(** These nine cases connect sockets without inspecting any word digits.
    An unused writer output is discarded. *)
Definition connect (l r : packet) : packet :=
  match l, r with
  | Reads f, Reads g => Reads (fun z => append (f z) (g z))
  | Reads f, Both g y => Both (fun z => append (f z) (g z)) y
  | Reads f, Writes b y => Both (fun z => append (f z) b) y
  | Both f x, Reads g => Both (fun z => append (f z) (g (Some x))) x
  | Both f x, Both g y => Both (fun z => append (f z) (g (Some x))) y
  | Both f _, Writes b y => Both (fun z => append (f z) b) y
  | Writes a x, Reads g => Writes (append a (g (Some x))) x
  | Writes a x, Both g y => Writes (append a (g (Some x))) y
  | Writes a _, Writes b y => Writes (append a b) y
  end.

Theorem connections l r z :
  receive_word (connect l r) z =
    append (receive_word l z) (receive_word r (outgoing l z)) /\
  outgoing (connect l r) z = outgoing r (outgoing l z).
Proof. destruct l, r; split; reflexivity. Qed.

Section Table.
Variables (vw : nat) (cmp home val : bits -> bits).

Fixpoint route (t : rope bits) : packet :=
  match t with
  | Leaf q =>
      if ask q then Reads (fun z =>
        Some (Leaf (home q, read_payload vw cmp val q z)))
      else Writes None q
  | Fork l r => connect (route l) (route r)
  end.

Definition answer_list xs z :=
  packets vw cmp home val xs (scan_words z (map emit xs)).

Lemma scan_append xs ys z :
  answer_list (xs ++ ys) z =
  answer_list xs z ++ answer_list ys (fold_left latest (map emit xs) z).
Proof.
  unfold answer_list. revert z. induction xs as [|x xs IH]; intro z.
  - reflexivity.
  - cbn [app map fold_left scan_words packets].
    rewrite IH. destruct (ask x); reflexivity.
Qed.

Theorem routed t z :
  opt_contents (receive_word (route t) z) = answer_list (seq_of t) z /\
  outgoing (route t) z = fold_left latest (map emit (seq_of t)) z.
Proof.
  revert z. induction t as [q|l L r R]; intro z.
  - unfold answer_list. cbn [route seq_of map fold_left scan_words packets].
    unfold emit. destruct (ask q); split; reflexivity.
  - cbn [route seq_of].
    destruct (connections (route l) (route r) z) as [A B].
    rewrite A, B, append_contents, scan_append, map_app, fold_left_app.
    destruct (L z) as [C D]. rewrite C, D.
    destruct (R (fold_left latest (map emit (seq_of l)) z)) as [E F].
    rewrite E, F. split; reflexivity.
Qed.

(** Encoding a row places a common leading zero on its address. A writer
    sends exactly the value width in reverse order. A reader retains its
    return key. No condition on the length of the return key is needed. *)
Variable cw : nat.

Definition fields (p : raw) :=
  exists a tail, snd p = a ++ tail /\ length a = S cw /\
                 (fst p = true -> length tail = vw).

Theorem entry_shape xs :
  Forall (size_ok cw vw cmp val) xs ->
  Forall fields (map (encoded cmp home val) xs).
Proof.
  intro H. induction H as [|x xs [A D] _ IH]; [constructor|].
  constructor; [|exact IH]. unfold encoded. destruct (ask x) eqn:Q.
  - exists (false :: cmp x), (home x). cbn [ask_raw fst snd app length].
    split; [reflexivity|]. split; [now rewrite A|discriminate].
  - exists (false :: cmp x), (rev (val x)). cbn [write_raw fst snd app length].
    split; [reflexivity|]. split; [now rewrite A|].
    intro. rewrite length_rev. now apply D.
Qed.

(** The order of answers, including their keys, agrees with repeated
    bit sweeps even on an unsorted tree. The two trees may differ in shape. *)
Theorem sweep_agreement t u :
  seq_of u = map (encoded cmp home val) (seq_of t) ->
  Forall (size_ok cw vw cmp val) (seq_of t) ->
  opt_contents (receive_word (route t) None) =
  opt_contents (collect (final (phases cw vw) (initial u))).
Proof.
  intros Rows Good.
  rewrite (proj1 (routed t None)), collects, final_items, initial_items, Rows, map_map.
  symmetry. exact (proj2 (@each_row cw vw cmp home val (seq_of t) None Good I)).
Qed.

Fixpoint encode_tree (t : rope bits) :=
  match t with
  | Leaf q => Leaf (encoded cmp home val q)
  | Fork l r => Fork (encode_tree l) (encode_tree r)
  end.

Lemma encoding t : seq_of (encode_tree t) = map (encoded cmp home val) (seq_of t).
Proof. induction t; cbn; rewrite ?map_app, ?IHt1, ?IHt2; reflexivity. Qed.

Theorem sorted_answers aw xs t :
  seq_of t = RadixConnectedLookup.sorted aw xs ->
  Forall (size_ok cw vw cmp val) xs ->
  Forall fields (seq_of (encode_tree t)) /\
  Permutation (opt_contents (receive_word (route t) None))
    (map (fun q => (home q, read_payload vw cmp val q
                          (predecessor aw xs (address aw q)))) (filter ask xs)).
Proof.
  intros Rows Good.
  assert (Sized : Forall (size_ok cw vw cmp val) (seq_of t)).
  { rewrite Rows. eapply Permutation_Forall; [apply RadixOrder.sorted_permutation|exact Good]. }
  split.
  - rewrite encoding. now apply entry_shape.
  - rewrite (sweep_agreement t (encode_tree t) (encoding t) Sized).
    refine (proj2 (@collected_answers aw cw vw cmp home val xs (encode_tree t) _ Good)).
    rewrite encoding. now apply f_equal.
Qed.
End Table.

Print Assumptions connections.
Print Assumptions routed.
Print Assumptions entry_shape.
Print Assumptions sweep_agreement.
Print Assumptions sorted_answers.
