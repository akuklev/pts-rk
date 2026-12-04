(** Original bounded tuple codes, constructed internally from an empty
    element and closure under the original ordered pair. The deduction is
    parametric in the theory: no Choice or other set axiom is invoked. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialNodes
  DenotationCoding.

Module MaterialTuples.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module DC := DenotationCoding.DenotationCoding.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialNodes.MaterialNodes (couple_rename).
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).

Definition emptyMemberF {n} (H : Fin n) :=
  ex (conj (member v0 (fsucc H)) (Z.emptyF v0)).
Definition boundedPairF {n} (H x y : Fin n) :=
  ex (conj (member v0 (fsucc H))
    (Z.ordered_pairF v0 (fsucc x) (fsucc y))).
Definition pairClosedF {n} (H : Fin n) :=
  all (impl (member v0 (fsucc H))
    (all (impl (member v0 (fsucc (fsucc H)))
      (boundedPairF (fsucc (fsucc H)) v1 v0)))).
Lemma bounded_pair_rename {n m} (H x y : Fin n) (h : Fin n -> Fin m) :
  rename h (boundedPairF H x y) = boundedPairF (h H) (h x) (h y).
Proof. unfold boundedPairF; cbn [rename]; rewrite couple_rename; reflexivity. Qed.
Lemma pair_closed_rename {n m} (H : Fin n) (h : Fin n -> Fin m) :
  rename h (pairClosedF H) = pairClosedF (h H).
Proof. unfold pairClosedF; cbn [rename]; rewrite bounded_pair_rename; reflexivity. Qed.

Lemma pair_closed_apply T n C (H x y : Fin n) :
  derives T n C (pairClosedF H) -> derives T n C (member x H) ->
  derives T n C (member y H) -> derives T n C (boundedPairF H x y).
Proof.
  intros HC HX HY.
  pose proof (d_specialize _ _ _ _ x HC) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite bounded_pair_rename in HS.
  pose proof (d_specialize _ _ _ _ y (d_apply _ _ _ _ _ HS HX)) as HT.
  unfold instantiate in HT; cbn [rename] in HT; rewrite bounded_pair_rename in HT.
  exact (d_apply _ _ _ _ _ HT HY).
Qed.

Definition tupleF {k n} xs (f : Fin k -> Fin n) H j :=
  embed_bounded (DC.tuple_formula xs f H j).
Lemma tuple_cons {k n} x xs (f : Fin k -> Fin n) H j :
  tupleF (x :: xs) f H j = ex (conj (member v0 (fsucc H))
    (conj (Z.ordered_pairF (fsucc j) (fsucc (f x)) v0)
      (tupleF xs (fun i => fsucc (f i)) (fsucc H) v0))).
Proof. reflexivity. Qed.
Lemma tuple_rename k (xs : list (Fin k)) : forall n m (f : Fin k -> Fin n)
    H j (h : Fin n -> Fin m),
  rename h (tupleF xs f H j) =
    tupleF xs (fun i => h (f i)) (h H) (h j).
Proof.
  induction xs as [|x xs IH]; intros n m f H j h; [reflexivity |].
  rewrite !tuple_cons; cbn [rename]; rewrite couple_rename, IH; reflexivity.
Qed.
Fixpoint tupleInputsF {k n} (xs : list (Fin k)) (f : Fin k -> Fin n) H :=
  match xs with
  | nil => equal H H
  | x :: xs => conj (member (f x) H) (tupleInputsF xs f H)
  end.
Lemma tuple_inputs_rename k (xs : list (Fin k)) : forall n m (f : Fin k -> Fin n)
    H (h : Fin n -> Fin m),
  rename h (tupleInputsF xs f H) =
    tupleInputsF xs (fun i => h (f i)) (h H).
Proof.
  induction xs; intros; cbn [tupleInputsF rename]; [reflexivity |rewrite IHxs; reflexivity].
Qed.
Definition boundedTupleF {k n} xs (f : Fin k -> Fin n) H :=
  ex (conj (member v0 (fsucc H)) (tupleF xs (fun i => fsucc (f i)) (fsucc H) v0)).
Lemma bounded_tuple_rename k (xs : list (Fin k)) n m (f : Fin k -> Fin n)
    H (h : Fin n -> Fin m) :
  rename h (boundedTupleF xs f H) =
    boundedTupleF xs (fun i => h (f i)) (h H).
Proof. unfold boundedTupleF; cbn [rename]; rewrite tuple_rename; reflexivity. Qed.

Theorem bounded_tuple_exists T k (xs : list (Fin k)) : forall n (f : Fin k -> Fin n) H,
  derives T n nil (impl (emptyMemberF H) (impl (pairClosedF H)
    (impl (tupleInputsF xs f H) (boundedTupleF xs f H)))).
Proof.
  induction xs as [|x xs IH]; intros n f H; do 3 apply d_impl.
  - mget.
  - eapply d_exists_elim.
    + eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, IH |mget] |mget] |mget].
    + cbn [List.map]; unfold shift; rewrite bounded_tuple_rename,
        pair_closed_rename, tuple_inputs_rename.
      lazymatch goal with |- derives ?Th ?s ?C _ =>
        assert (HP : derives Th s C (boundedPairF (fsucc H) (fsucc (f x)) v0))
      end.
      { eapply pair_closed_apply; mget. }
      eapply d_exists_elim; [exact HP |].
      cbn [List.map]; unfold shift; cbn [rename]; rewrite !tuple_rename,
        bounded_tuple_rename, pair_closed_rename, tuple_inputs_rename.
      unfold boundedTupleF; apply (d_exists _ _ _ _ v0).
      unfold instantiate; cbn [rename]; rewrite tuple_rename.
      apply d_and; [mhead |].
      rewrite tuple_cons; apply (d_exists _ _ _ _ v1).
      unfold instantiate; cbn [rename]; rewrite couple_rename, tuple_rename.
      apply d_and; [mget |apply d_and; mget].
Qed.

(** Empty theory: the displayed closure assumptions alone suffice. *)
Corollary bounded_tuple_exists_without_axioms k (xs : list (Fin k)) n
    (f : Fin k -> Fin n) H :
  derives (fun _ _ => False) n nil (impl (emptyMemberF H)
    (impl (pairClosedF H) (impl (tupleInputsF xs f H) (boundedTupleF xs f H)))).
Proof. apply bounded_tuple_exists. Qed.

Print Assumptions bounded_tuple_exists.
Print Assumptions bounded_tuple_exists_without_axioms.
End MaterialTuples.
