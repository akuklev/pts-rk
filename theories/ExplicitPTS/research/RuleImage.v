From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Set Implicit Arguments.

(** In an oriented rule the boundary lists the auxiliaries of the
    positive agent followed by those of the negative agent. Internally
    the loader orders the two symbols by number. *)
Inductive endpoint :=
| External (slot : nat)
| LocalPort (agent port : nat).

Definition fits a b e :=
  match e with
  | External k => k < a + b
  | LocalPort i p => i < 15 /\ p <= 12
  end.

Definition orient (swap : bool) a b e :=
  match e with
  | External k =>
      External (if swap then if k <? a then b + k else k - a else k)
  | LocalPort i p => LocalPort i p
  end.

Definition encode e :=
  match e with
  | External k => k
  | LocalPort i p => 24 + 13 * i + p
  end.

Definition decode k :=
  if k <? 24 then External k
  else LocalPort ((k - 24) / 13) ((k - 24) mod 13).

Theorem byte_exact swap a b e :
  a <= 12 -> b <= 12 -> fits a b e ->
  let u := orient swap a b e in
  encode u <= 218 /\ decode (encode u) = u.
Proof.
  intros A B H. destruct e as [k|i p].
  - cbn [orient fits] in *.
    set (j := if swap then if k <? a then b + k else k - a else k).
    assert (L : j < 24).
    { unfold j. destruct swap; [destruct (Nat.ltb_spec k a)|]; lia. }
    split; [cbn [encode]; lia|].
    unfold decode. cbn [encode]. rewrite (proj2 (Nat.ltb_lt j 24) L). reflexivity.
  - cbn [orient fits] in *. unfold decode. cbn [encode].
    destruct (Nat.ltb_spec (24 + 13 * i + p) 24); [lia|].
    split; [lia|]. f_equal.
    + symmetry. apply Nat.div_unique with (r:=p); lia.
    + symmetry. apply Nat.mod_unique with (q:=i); lia.
Qed.

(** An external port denotes the wire occupying that boundary slot.
    Internal endpoints keep the replacement agent and port number. *)
Section Wiring.
Context {A : Type}.
Definition resolve (boundary : list A) (e : endpoint) : option A + (nat * nat) :=
  match e with
  | External k => inl (nth_error boundary k)
  | LocalPort i p => inr (i,p)
  end.

Definition read_port (swap : bool) (l r : list A) e :=
  resolve (if swap then r ++ l else l ++ r)
          (decode (encode (orient swap (length l) (length r) e))).

Theorem boundary_order swap l r e :
  length l <= 12 -> length r <= 12 -> fits (length l) (length r) e ->
  read_port swap l r e = resolve (l ++ r) e.
Proof.
  intros L R F. unfold read_port.
  rewrite (proj2 (byte_exact swap e L R F)).
  destruct e as [k|i p]; [|reflexivity]. destruct swap; [|reflexivity].
  cbn [orient resolve]. destruct (Nat.ltb_spec k (length l)).
  - rewrite nth_error_app2, (nth_error_app1 l r) by lia.
    replace (length r + k - length r) with k by lia. reflexivity.
  - cbn [fits] in F. rewrite nth_error_app1, (nth_error_app2 l r) by lia.
    reflexivity.
Qed.

Theorem wiring swap l r (wires : list (endpoint * endpoint)) :
  length l <= 12 -> length r <= 12 ->
  Forall (fun w => fits (length l) (length r) (fst w) /\
                   fits (length l) (length r) (snd w)) wires ->
  map (fun w => (read_port swap l r (fst w), read_port swap l r (snd w))) wires =
  map (fun w => (resolve (l ++ r) (fst w), resolve (l ++ r) (snd w))) wires.
Proof.
  intros L R F. apply map_ext_in. intros w W.
  apply Forall_forall with (x:=w) in F; [|exact W].
  rewrite !boundary_order by tauto. reflexivity.
Qed.
End Wiring.

(** The actual alphabet size is the stride. No row padding is needed. *)
Theorem index_exact n i j :
  i < n -> j < n ->
  let k := i * n + j in k < n * n /\ k / n = i /\ k mod n = j.
Proof.
  intros I J k. unfold k. split; [nia|]. split; symmetry.
  - apply Nat.div_unique with (r:=j); nia.
  - apply Nat.mod_unique with (q:=i); nia.
Qed.

(** The rows of a wiring group list the two input symbols followed by
    the symbols of the replacement agents. Store one column at a time.
    Offsets here count labels, each serialized as two bytes. *)
Definition columns (rows : list (list nat)) start width :=
  flat_map (fun j => map (fun r => nth j r 0) rows) (seq start width).

Lemma read_column rows i row start width j :
  nth_error rows i = Some row -> j < width ->
  nth_error (columns rows start width) (j * length rows + i) =
  Some (nth (start + j) row 0).
Proof.
  intros R. assert (I : i < length rows).
  { apply nth_error_Some. rewrite R. discriminate. }
  revert start j. induction width as [|w IH]; intros start j J; [lia|].
  unfold columns. cbn [seq flat_map]. destruct j as [|j].
  - cbn [Nat.mul Nat.add]. rewrite nth_error_app1 by (rewrite length_map; lia).
    rewrite nth_error_map, R, Nat.add_0_r. reflexivity.
  - rewrite nth_error_app2, length_map by (rewrite length_map; nia).
    replace (S j * length rows + i - length rows) with (j * length rows + i) by nia.
    replace (start + S j) with (S start + j) by lia.
    apply IH. lia.
Qed.

Theorem label_exact rows i row width j :
  nth_error rows i = Some row -> length row = width -> j < width ->
  nth_error (columns rows 0 width) (j * length rows + i) = nth_error row j.
Proof.
  intros R L J. rewrite (@read_column rows i row 0 width j R J).
  symmetry. apply nth_error_nth'. lia.
Qed.

(** A boundary has one slot per input auxiliary. Replacement port zero
    is the principal. Each endpoint must be present exactly once. *)
Definition required (boundary : nat) (arities : list nat) e :=
  match e with
  | External k => k < boundary
  | LocalPort i p => exists a, nth_error arities i = Some a /\ p <= a
  end.

Definition wired boundary arities (wires : list (endpoint * endpoint)) :=
  let ends := flat_map (fun w => fst w :: snd w :: nil) wires in
  NoDup ends /\ forall e, In e ends <-> required boundary arities e.

Theorem relabel (arity : nat -> nat) a b c d first row wires :
  a + b = c + d ->
  Forall2 (fun x y => arity x = arity y) first row ->
  wired (a + b) (map arity first) wires <->
  wired (c + d) (map arity row) wires.
Proof.
  intros E H. assert (A : map arity first = map arity row).
  { induction H; cbn; congruence. }
  rewrite E, A. reflexivity.
Qed.

Print Assumptions byte_exact.
Print Assumptions boundary_order.
Print Assumptions wiring.
Print Assumptions index_exact.
Print Assumptions label_exact.
Print Assumptions relabel.
