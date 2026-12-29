From Stdlib Require Import Arith.PeanoNat Lists.List Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords.
Import ListNotations.

(** Adjacent trees are paired from left to right. An unmatched last
    tree is already a member of the next forest. Its leaves stay opaque. *)
Fixpoint level xs :=
  match xs with
  | a :: b :: tl => Fork a b :: level tl
  | _ => xs
  end.

Fixpoint finish k xs :=
  match k with
  | 0 => hd (Leaf Blank) xs
  | S j => finish j (level xs)
  end.

Definition bank xs := finish (Nat.log2_up (length xs)) (map Leaf xs).

Inductive shaped : tree -> Prop :=
| singleton w : shaped (Leaf w)
| branch l r : shaped l -> shaped r -> shaped (Fork l r).

Fixpoint height t :=
  match t with Fork l r => S (Nat.max (height l) (height r)) | _ => 0 end.

Fixpoint forks t :=
  match t with Fork l r => S (forks l + forks r) | _ => 0 end.

Lemma size_bounds t : shaped t ->
  length (words t) = S (forks t) /\ length (words t) <= 2^height t.
Proof.
  induction 1 as [w|l r _ [El Hl] _ [Er Hr]]; [cbn; lia|].
  cbn [words height forks]. rewrite length_app, Nat.pow_succ_r'.
  pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) (Nat.le_max_l (height l) (height r))).
  pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) (Nat.le_max_r (height l) (height r))).
  lia.
Qed.

Lemma level_length xs :
  length xs <= 2 * length (level xs) <= S (length xs).
Proof. induction xs using pair_ind; cbn; lia. Qed.

Lemma level_words xs : flat_map words (level xs) = flat_map words xs.
Proof.
  induction xs using pair_ind; cbn; [reflexivity|reflexivity|].
  now rewrite IHxs, app_assoc.
Qed.

Definition bounded h t := shaped t /\ height t <= h.

Lemma level_height h xs :
  Forall (bounded h) xs -> Forall (bounded (S h)) (level xs).
Proof.
  induction xs as [|a|a b tl IH] using pair_ind; intros Reg.
  - constructor.
  - inversion Reg as [|? ? [Ha Ea] _]; subst.
    constructor; [split; [exact Ha|lia]|constructor].
  - inversion Reg as [|? ? [Ha Ea] Rest]; subst.
    inversion Rest as [|? ? [Hb Eb] Tail]; subst.
    constructor; [|now apply IH].
    split; [now constructor|cbn [height]; lia].
Qed.

Lemma finish_spec k : forall h xs, 0 < length xs <= 2^k ->
  Forall (bounded h) xs -> bounded (h+k) (finish k xs) /\
  words (finish k xs) = flat_map words xs.
Proof.
  induction k as [|k IH]; intros h xs Size Reg.
  - destruct xs as [|a [|b tl]]; cbn in Size; try lia.
    inversion Reg; subst. cbn [flat_map finish hd].
    now rewrite Nat.add_0_r, app_nil_r.
  - cbn [finish]. rewrite <-level_words.
    replace (h + S k) with (S h + k) by lia.
    apply IH; [|now apply level_height].
    rewrite Nat.pow_succ_r' in Size. pose proof (level_length xs). lia.
Qed.

(** The empty bank is a single blank leaf. Otherwise the bank has exactly
    the supplied leaves and attains the least height that can hold them. *)
Theorem ordered_bank xs :
  shaped (bank xs) /\
  words (bank xs) = (match xs with [] => [Blank] | _ => xs end) /\
  height (bank xs) = Nat.log2_up (length xs) /\
  forks (bank xs) = length xs - 1.
Proof.
  destruct xs as [|a tl].
  - split; [constructor|repeat split; reflexivity].
  - set (xs := a :: tl).
    change (shaped (bank xs) /\ words (bank xs) = xs /\
      height (bank xs) = Nat.log2_up (length xs) /\ forks (bank xs) = length xs - 1).
    assert (Pos : 0 < length xs) by (unfold xs; cbn; lia).
    assert (Cover : 0 < length (map Leaf xs) <= 2^Nat.log2_up (length xs)).
    { rewrite length_map. split; [exact Pos|].
      now apply (proj2 (Nat.log2_up_le_pow2 _ _ Pos)). }
    assert (Init : Forall (bounded 0) (map Leaf xs)).
    { apply Forall_map, Forall_forall. intros x _. split; constructor. }
    destruct (finish_spec _ 0 _ Cover Init) as [[Shape Bound] Order].
    rewrite leaf_sequence in Order. cbn [Nat.add] in Bound.
    fold (bank xs) in Shape, Bound, Order.
    pose proof (size_bounds _ Shape) as [Count Cap].
    rewrite Order in Count, Cap.
    apply (proj1 (Nat.log2_up_le_pow2 _ _ Pos)) in Cap.
    repeat split; auto; lia.
Qed.

Print Assumptions ordered_bank.

(** Local execution in the one-active-pair model of NetWords. At the end
    of an odd forest the saved last tree goes straight onto the reversed
    accumulator. The program inspects neither its shape nor its contents. *)
Definition carry_rule c h :=
  match c, h with
  | Odd, E => Some (Meet Restore (Cell (Wire 0) (Wire 1)) [Nil])
  | _, _ => rule c h
  end.

Lemma integrity c h n : carry_rule c h = Some n ->
  Permutation (boundary n) (seq 0 (arity h + aux c)) /\
  rhs_size n <= 5 /\ well_formed n.
Proof.
  destruct c, h; try apply rule_integrity.
  intros H. inversion H; subst. cbn. split; [reflexivity|auto].
Qed.

Definition step n :=
  match n with
  | Answer _ => None
  | Meet c t xs =>
      match inspect t with
      | None => None
      | Some (h,ch) =>
          if length xs =? aux c then option_map (reconnect (ch ++ xs)) (carry_rule c h)
          else None
      end
  end.

Inductive trace : nat -> net -> net -> Prop :=
| done n : trace 0 n n
| next n p q k : step n = Some p -> trace k p q -> trace (S k) n q.

Lemma append i n p : trace i n p -> forall j q, trace j p q -> trace (i+j) n q.
Proof. induction 1; simpl; eauto using next. Qed.

Lemma wrap xs acc : trace (S (length xs)) (Meet Wrap (chain xs) [chain acc])
  (Meet Restore (chain (rev (map Leaf xs) ++ acc)) [Nil]).
Proof.
  revert acc; induction xs; intros acc; simpl.
  - eapply next; [reflexivity|constructor].
  - rewrite <-app_assoc; cbn. eapply next; [reflexivity|exact (IHxs (Leaf a :: acc))].
Qed.

Lemma restore xs acc : trace (S (length xs)) (Meet Restore (chain xs) [chain acc])
  (Meet Level (chain (rev xs ++ acc)) []).
Proof.
  revert acc; induction xs; intros acc; simpl.
  - eapply next; [reflexivity|constructor].
  - rewrite <-app_assoc; cbn. eapply next; [reflexivity|exact (IHxs (a :: acc))].
Qed.

Lemma gather xs : forall acc,
  trace (S (length xs)) (Meet Gather (chain xs) [chain acc])
    (Meet Restore (chain (rev (level xs) ++ acc)) [Nil]).
Proof.
  induction xs as [|a|a b tl IH] using pair_ind; intro acc; cbn.
  - eapply next; [reflexivity|constructor].
  - do 2 (eapply next; [reflexivity|]). constructor.
  - rewrite <-app_assoc. do 2 (eapply next; [reflexivity|]).
    exact (IH (Fork a b :: acc)).
Qed.

Lemma pass a b tl :
  let xs := a :: b :: tl in
  trace (length xs + S (S (length (level xs))))
    (Meet Level (chain xs) []) (Meet Level (chain (level xs)) []).
Proof.
  cbv zeta. set (ys := rev (level tl) ++ [Fork a b]).
  pose proof (restore ys []) as R.
  unfold ys in R at 1 3. rewrite length_app, length_rev, app_nil_r,
    rev_app_distr, rev_involutive in R.
  replace (length (a :: b :: tl) + S (S (length (level (a :: b :: tl)))))
    with (S (S (S (length tl) + S (length (level tl) + length [Fork a b]))))
    by (cbn [length level]; lia).
  do 2 (eapply next; [reflexivity|]).
  eapply append; [exact (gather tl [Fork a b])|exact R].
Qed.

Lemma finish_trace k : forall xs, 0 < length xs <= 2^k ->
  exists w, trace w (Meet Level (chain xs) []) (Answer (finish k xs)) /\
    w <= 7 * length xs.
Proof.
  induction k as [|k IH]; intros [|a [|b tl]] Size;
    try (cbn [length Nat.pow] in Size; lia).
  - exists 2. split; [do 2 (eapply next; [reflexivity|]); constructor|cbn; lia].
  - assert (Single : finish k [a] = a) by (clear IH Size; induction k; auto).
    cbn [finish level]. rewrite Single.
    exists 2. split; [do 2 (eapply next; [reflexivity|]); constructor|cbn; lia].
  - set (xs := a :: b :: tl) in *.
    pose proof (level_length xs) as Sizes. rewrite Nat.pow_succ_r' in Size.
    destruct (IH (level xs) ltac:(lia)) as [w [Run Bound]].
    assert (2 <= length xs) by (unfold xs; cbn; lia).
    exists (length xs + S (S (length (level xs))) + w).
    split; [eapply append; [exact (pass a b tl)|exact Run]|lia].
Qed.

(** The height bound determines sufficient fuel for the mathematical
    function. The local program receives just the chain and no fuel. *)
Theorem serial_bank xs : exists w,
  trace w (Meet Wrap (chain xs) [Nil]) (Answer (bank xs)) /\
  w <= 9 * length xs + 3.
Proof.
  destruct xs as [|a tl].
  - exists 3. split; [do 3 (eapply next; [reflexivity|]); constructor|cbn; lia].
  - set (xs := a :: tl).
    assert (Pos : 0 < length xs) by (unfold xs; cbn; lia).
    assert (Cover : 0 < length (map Leaf xs) <= 2^Nat.log2_up (length xs)).
    { rewrite length_map. split; [exact Pos|].
      now apply (proj2 (Nat.log2_up_le_pow2 _ _ Pos)). }
    destruct (finish_trace _ _ Cover) as [w [Run Bound]].
    pose proof (wrap xs []) as Start. rewrite app_nil_r in Start.
    pose proof (restore (rev (map Leaf xs)) []) as Back.
    rewrite app_nil_r, rev_involutive, length_rev, length_map in Back.
    exists (S (length xs) + (S (length xs) + w)). split.
    + eapply append; [exact Start|]. eapply append; [exact Back|exact Run].
    + rewrite length_map in Bound. lia.
Qed.

Print Assumptions integrity.
Print Assumptions serial_bank.
