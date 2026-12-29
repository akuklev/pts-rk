From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder.
Set Implicit Arguments.

(** The root receives four optional subtrees in numeric order.
    A missing subtree needs no port in the packet. *)
Section Four.
Context {A : Type}.
Local Abbreviation row := (list bool * A)%type.
Local Abbreviation tree := (option (rope row)).
Local Abbreviation half := (tree * tree)%type.

Definition combine_halves (l r : half) : half :=
  (append (fst l) (fst r), append (snd l) (snd r)).

Definition separate (t : tree) : half :=
  match t with Some s => split_map pop_bit s | None => (None,None) end.

Lemma separate_append (l r : tree) :
  separate (append l r) = combine_halves (separate l) (separate r).
Proof.
  destruct l as [l|], r as [r|]; cbn [separate append split_map];
    unfold combine_halves;
    repeat match goal with
    | |- context [split_map pop_bit ?s] => destruct (split_map pop_bit s) as [[|] [|]]
    end; reflexivity.
Qed.

(** Consume the two low bits once per leaf. The first pair holds
    buckets 0 and 1, the second holds buckets 2 and 3. *)
Fixpoint buckets (t : rope row) : half * half :=
  match t with
  | Leaf x =>
      let '(lo,y) := pop_bit x in
      let '(hi,z) := pop_bit y in
      let p := if lo then (None, Some (Leaf z)) else (Some (Leaf z), None) in
      if hi then ((None,None),p) else (p,(None,None))
  | Fork l r =>
      let '(a,b) := buckets l in
      let '(c,d) := buckets r in
      (combine_halves a c, combine_halves b d)
  end.

Definition transpose (l r : half) : half * half :=
  ((fst l, fst r), (snd l, snd r)).

Theorem restricted t :
  buckets t =
    let '(zero,one) := split_map pop_bit t in
    transpose (separate zero) (separate one).
Proof.
  induction t as [x|l L r R].
  - cbn [buckets split_map].
    destruct (pop_bit x) as [lo y]. destruct lo;
      cbn [separate split_map]; destruct (pop_bit y) as [[] z]; reflexivity.
  - cbn [buckets split_map]. rewrite L,R.
    destruct (split_map pop_bit l) as [a b], (split_map pop_bit r) as [c d].
    rewrite !separate_append. reflexivity.
Qed.

Definition join (p : half) := append (fst p) (snd p).

Definition two (t : tree) : tree :=
  match t with
  | Some s => let '(l,r) := buckets s in append (join l) (join r)
  | None => None
  end.

Lemma one t : pass_map pop_bit t = join (separate t).
Proof.
  destruct t as [t|]; [|reflexivity].
  cbn [pass_map separate]. now destruct (split_map pop_bit t).
Qed.

Theorem two_passes t :
  two t = pass_map pop_bit (pass_map pop_bit t).
Proof.
  destruct t as [t|]; [|reflexivity].
  rewrite one. cbn [two pass_map]. rewrite restricted.
  destruct (split_map pop_bit t) as [l r]. rewrite separate_append. reflexivity.
Qed.

Fixpoint sort (w : nat) (t : tree) : tree :=
  match w with
  | 0 => t
  | 1 => pass_map pop_bit t
  | S (S k) => sort k (two t)
  end.

Theorem exact_tree w t : sort w t = Nat.iter w (pass_map pop_bit) t.
Proof.
  revert w t. fix IH 1. intros [|[|w]] t; try reflexivity.
  cbn [sort]. rewrite (IH w), two_passes, !Nat.iter_succ_r. reflexivity.
Qed.

Theorem stable (key : A -> list bool) w t xs :
  opt_contents t = map (pending key 0) xs ->
  Forall (fun a => length (key a) <= w) xs ->
  let ys := map (@snd (list bool) A) (opt_contents (sort w t)) in
  Permutation xs ys /\ StronglySorted Nat.le (map (value key) ys) /\
  forall k, filter (fun x => value key x =? k) ys = filter (fun x => value key x =? k) xs.
Proof.
  rewrite exact_tree. apply cursor_sort_correct.
Qed.
End Four.

Print Assumptions restricted.
Print Assumptions two_passes.
Print Assumptions exact_tree.
Print Assumptions stable.
