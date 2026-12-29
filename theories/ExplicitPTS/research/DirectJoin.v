From Stdlib Require Import Arith.PeanoNat Lia.
Set Implicit Arguments.

(** A binary traversal returns a value to a socket. A routed packet
    also carries a wire. Its first bit selects polarity (false on the
    left), its second bit records one of the parent's routing bits. *)
Section Direct.
Context {A B W : Type}.
Variable visit : A -> B.
Variable merge : B -> B -> B.

Inductive tree :=
| leaf (x : A)
| fork (l r : tree).

Fixpoint fold (t : tree) : B :=
  match t with
  | leaf x => visit x
  | fork l r => merge (fold l) (fold r)
  end.

Inductive route :=
| root
| via (positive code : bool) (wire : W).

Record packet := pack { path : route; payload : B }.

(** Ordinary results and positive packets can meet a left packet.
    Only the two child packets are available to the join. The first
    carried wire selects the outgoing socket, the second is forwarded.
    The local contact between the children has no external name. *)
Definition meet (l r : packet) : option (W * packet) :=
  match path l, path r with
  | via false false k, root =>
      Some (k, pack root (merge (payload l) (payload r)))
  | via false a k, via true b u =>
      Some (k, pack (via a b u) (merge (payload l) (payload r)))
  | _, _ => None
  end.

Definition split (q : route) (k : W) :=
  match q with
  | root => (via false false k, root)
  | via a b u => (via false a k, via true b u)
  end.

(** [local] names each fresh contact abstractly. Both children
    deliver to that contact. No decision depends on its name. *)
Variable local : tree -> W.
Fixpoint run (t : tree) (q : route) (k : W) : option (W * packet) :=
  match t with
  | leaf x => Some (k, pack q (visit x))
  | fork l r =>
      let '(a,b) := split q k in
      match run l a (local t), run r b (local t) with
      | Some (_,x), Some (_,y) => meet x y
      | _, _ => None
      end
  end.

Theorem delivery t q k : run t q k = Some (k,pack q (fold t)).
Proof.
  revert q k. induction t as [x | l IL r IR]; intros q k.
  - reflexivity.
  - destruct q as [|[] [] u]; cbn [run split]; rewrite IL, IR; reflexivity.
Qed.

(** Work and completion time inside one traversal. Both children
    begin after the fork. The staged join first consumes the left
    reply, then the right. The direct join needs just their contact.
    Leaf costs include local processing and may depend on the input. *)
Variable leaf_work leaf_time : A -> nat.
Fixpoint forks (t : tree) : nat :=
  match t with leaf _ => 0 | fork l r => S (forks l + forks r) end.
Fixpoint work (direct : bool) (t : tree) : nat :=
  match t with
  | leaf x => leaf_work x
  | fork l r => S (work direct l + work direct r + (if direct then 1 else 2))
  end.
Fixpoint rounds (direct : bool) (t : tree) : nat :=
  match t with
  | leaf x => leaf_time x
  | fork l r =>
      let a := rounds direct l in
      let b := rounds direct r in
      S (S (Nat.max (if direct then a else S a) b))
  end.

Fixpoint visits (t : tree) : nat :=
  match t with leaf x => leaf_work x | fork l r => visits l + visits r end.
Fixpoint longest (t : tree) : nat :=
  match t with
  | leaf x => leaf_time x
  | fork l r => 2 + Nat.max (longest l) (longest r)
  end.

(** One descent and one contact per fork. The time along each path
    includes those two steps and the cost of the leaf at its end. *)
Theorem direct_cost t :
  work true t = visits t + 2 * forks t /\ rounds true t = longest t.
Proof.
  induction t as [x | l [Wl Dl] r [Wr Dr]].
  - cbn [work rounds visits forks longest]. lia.
  - cbn [work rounds visits forks longest]. rewrite Wl, Wr, Dl, Dr. lia.
Qed.

Theorem savings t : work true t + forks t = work false t.
Proof. induction t; cbn [work forks]; lia. Qed.

Theorem no_extra_rounds t : rounds true t <= rounds false t.
Proof. induction t; cbn [rounds]; lia. Qed.
End Direct.
Print Assumptions delivery.
Print Assumptions direct_cost.
Print Assumptions savings.
Print Assumptions no_extra_rounds.
