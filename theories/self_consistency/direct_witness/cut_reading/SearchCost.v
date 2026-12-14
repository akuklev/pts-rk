(** Bounds on unsuccessful stages of the actual public reader. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWindow Require Import Window Ladder Observer Search.
Import ListNotations.

Fixpoint count width len := match len with
| 0 => 1
| S k => 1 + (S width) * count width k
end.

Lemma blocks (xs:list nat) (vs:list (list nat)) :
  length (flat_map (fun x => map (cons x) vs) xs) = length xs * length vs.
Proof. induction xs; simpl; auto; rewrite length_app, length_map, IHxs; reflexivity. Qed.

Theorem candidates width len : length (vectors width len) = count width len.
Proof.
  induction len; [reflexivity|].
  change (S (length (flat_map (fun x => map (cons x) (vectors width len)) (seq 0 (S width)))) = S ((S width) * count width len)).
  rewrite blocks, length_seq, IHlen; reflexivity.
Qed.

Lemma entries width len L : In L (vectors width len) -> Forall (fun n => n <= width) L.
Proof.
  revert L; induction len; intros L [<-|inside]; try constructor; try contradiction.
  apply in_flat_map in inside as [x [range member]].
  apply in_map_iff in member as [tail [<- rest]]; constructor.
  - apply in_seq in range; lia.
  - apply IHlen, rest.
Qed.

Theorem below_input a f p w fuel : fuel < Nat.max p w ->
  found (verify a f p w) fuel = None.
Proof.
  intro short; unfold found; destruct (find _ _) as [L|] eqn:result; [|reflexivity].
  apply find_some in result as [inside ok]; apply entries in inside.
  destruct L as [|r [|s tail]]; try discriminate.
  inversion inside; subst; match goal with H : Forall _ (s :: tail) |- _ => inversion H; subst end.
  unfold verify in ok; repeat rewrite Bool.andb_true_iff in ok.
  assert (p <= r) by (apply Nat.leb_le; tauto).
  assert (w <= s) by (apply Nat.leb_le; tauto). lia.
Qed.

(** Even existence in Prop of a correct finite range for each singleton
    query would decide standard arithmetic truth propositionally. *)
Theorem singletons_decide
    (cover : forall a v, exists levels, Ladder.correct levels (a,v)) a v :
    E.holds v a \/ ~ E.holds v a.
Proof.
  destruct (cover a v) as [levels exact]; change (eval levels v a = true <-> E.holds v a) in exact.
  destruct (eval levels v a); [left; now apply exact|right; intros h; apply exact in h; discriminate].
Qed.
Print Assumptions candidates.
Print Assumptions below_input.
Print Assumptions singletons_decide.

(** Enumerate the excess over the two mandatory input bounds. This gives
    the existing checker its original window, including all its tests. *)
Definition start_at p w (offsets : list nat) :=
  match offsets with
  | r :: s :: tail => (p+r) :: (w+s) :: tail
  | _ => []
  end.

Lemma covers_success a f p w L : verify a f p w L = true ->
  exists offsets, start_at p w offsets = L.
Proof.
  destruct L as [|r [|s tail]]; try discriminate. intro ok.
  unfold verify in ok; repeat rewrite Bool.andb_true_iff in ok.
  assert (p <= r) by (apply Nat.leb_le; tauto).
  assert (w <= s) by (apply Nat.leb_le; tauto).
  exists ((r-p)::(s-w)::tail); cbn [start_at]; f_equal; [lia|f_equal; lia].
Qed.

Definition search_from_inputs a f p w (possible : exists L, verify a f p w L = true) :
  {L | verify a f p w L = true}.
Proof.
  assert (reachable : exists offsets, verify a f p w (start_at p w offsets) = true).
  { destruct possible as [L ok], (covers_success _ _ _ _ _ ok) as [offsets same].
    now exists offsets; rewrite same. }
  destruct (choose _ reachable) as [offsets ok]. now exists (start_at p w offsets).
Defined.
Print Assumptions search_from_inputs.
