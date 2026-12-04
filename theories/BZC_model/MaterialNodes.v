(** Material laws for the EXISTING bounded triple code. These construct
    original first-order deductions, without native Ens agreement. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs BoundedWeakening.

Module MaterialNodes.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module BW := BoundedWeakening.BoundedWeakening.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Definition up3 {n} (i : Fin n) := fsucc (fsucc (fsucc i)).
Local Definition up6 {n} (i : Fin n) := up3 (up3 i).

Definition nodeF {n} (j a b c : Fin n) := embed_bounded (BW.nodeF j a b c).
Definition nodeMemberF {n} (R a b c : Fin n) := embed_bounded (BW.node_memberF R a b c).

Lemma couple_rename {n m} (e x y : Fin n) (h : Fin n -> Fin m) :
  rename h (Z.ordered_pairF e x y) = Z.ordered_pairF (h e) (h x) (h y).
Proof. unfold Z.ordered_pairF, Bounded.coupleF; cbn [embed_bounded rename]; reflexivity. Qed.
Lemma node_rename {n m} (j a b c : Fin n) (h : Fin n -> Fin m) :
  rename h (nodeF j a b c) = nodeF (h j) (h a) (h b) (h c).
Proof.
  unfold nodeF, BW.nodeF; cbn [embed_bounded rename]; reflexivity.
Qed.
Lemma node_member_rename {n m} (R a b c : Fin n) (h : Fin n -> Fin m) :
  rename h (nodeMemberF R a b c) = nodeMemberF (h R) (h a) (h b) (h c).
Proof.
  unfold nodeMemberF, BW.node_memberF; cbn [embed_bounded rename]; reflexivity.
Qed.

Theorem node_injective n (j j' a a' b b' c c' : Fin n) :
  derives Z.BZC n nil (impl (nodeF j a b c) (impl (nodeF j' a' b' c')
    (impl (equal j j') (conj (equal a a') (conj (equal b b') (equal c c')))))).
Proof.
  apply d_impl, d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HN : derives T s C (nodeF j a b c)) by mget
  end.
  eapply d_exists_elim; [exact HN |].
  do 2 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite !node_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HN' : derives T s C (nodeF (up3 j') (up3 a') (up3 b') (up3 c'))) by mget
  end.
  eapply d_exists_elim; [exact HN' |].
  do 2 (eapply d_exists_elim; [mhead |]).
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HO : derives T s C
      (conj (equal (up6 a) (up6 a')) (equal v3 v0)))
  end.
  { eapply d_apply.
    - eapply d_apply.
      + eapply d_apply; [apply closed_in_context, ordered_pair_injective |mget].
      + mget.
    - mget. }
  apply d_and; [mproject HO |].
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, ordered_pair_injective |mget].
    + mget.
  - mproject HO.
Qed.

Theorem node_from_pairs n (j a b c t : Fin n) :
  derives Z.BZC n nil (impl (Z.ordered_pairF j a t)
    (impl (Z.ordered_pairF t b c) (nodeF j a b c))).
Proof.
  apply d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HP : derives T s C (Z.ordered_pairF j a t)) by mget
  end.
  eapply d_exists_elim; [exact HP |].
  do 3 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite !node_rename.
  unfold nodeF, BW.nodeF; cbn [embed_bounded].
  apply (d_exists _ _ _ _ v2); cbn [instantiate rename]; apply d_and; [mget |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate rename]; apply d_and; [mget |].
  apply (d_exists _ _ _ _ (fsucc (up3 t))); cbn [instantiate rename]; apply d_and.
  - eapply singleton_member; mget.
  - apply d_and; mget.
Qed.

Theorem node_exists n (a b c : Fin n) :
  derives Z.BZC n nil (ex (nodeF v0 (fsucc a) (fsucc b) (fsucc c))).
Proof.
  eapply d_exists_elim; [apply (ordered_pair_exists n b c) |].
  eapply d_exists_elim; [apply closed_in_context, (ordered_pair_exists _ (fsucc a) v0) |].
  apply exists_shift_intro.
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, node_from_pairs |mget].
  - mget.
Qed.

Print Assumptions node_injective.
Print Assumptions node_from_pairs.
Print Assumptions node_exists.
End MaterialNodes.
