(** The ORIGINAL three-union application bound, internally in material BZC.
    No native value_bound/application_value_bound theorem is used. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialCartesian.

Module MaterialValueBounds.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialCartesian.MaterialCartesian.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Definition up4 {n} (i : Fin n) := fsucc (fsucc (fsucc (fsucc i))).

Definition triple_unionF {n} (g U V W : Fin n) :=
  conj (Z.unionF U g) (conj (Z.unionF V U) (Z.unionF W V)).
Definition value_boundF {n} (g W : Fin n) :=
  ex (ex (triple_unionF (fsucc (fsucc g)) v1 v0 (fsucc (fsucc W)))).

Lemma components_value_bound n G (e s P E t x y g U V W : Fin n) :
  derives Z.BZC n G (triple_unionF g U V W) ->
  derives Z.BZC n G (componentsF e s P E t x y) ->
  derives Z.BZC n G (member e g) -> derives Z.BZC n G (member y W).
Proof.
  intros HB HC HE; eapply union_intro with (a := t).
  - mproject HB.
  - eapply union_intro with (a := P).
    + mproject HB.
    + eapply union_intro with (a := e).
      * mproject HB.
      * exact HE.
      * eapply pair_right; mproject HC.
    + eapply pair_right; mproject HC.
  - eapply singleton_member; mproject HC.
Qed.

Theorem ordered_pair_value_bound n (e x y g U V W : Fin n) :
  derives Z.BZC n nil (impl (triple_unionF g U V W)
    (impl (member e g) (impl (Z.ordered_pairF e x y) (member y W)))).
Proof.
  apply d_impl, d_impl, d_impl.
  assert (HO : derives Z.BZC n
    (Z.ordered_pairF e x y :: member e g :: triple_unionF g U V W :: nil)
    (Z.ordered_pairF e x y)) by mget.
  eapply d_exists_elim; [exact HO |].
  do 3 (eapply d_exists_elim; [mhead |]).
  eapply components_value_bound with (e := up4 e) (s := v3) (P := v2)
    (E := v1) (t := v0) (x := up4 x).
  - mget.
  - mcomponents_at 0.
  - mget.
Qed.

Theorem application_value_bound n (g U V W x y : Fin n) :
  derives Z.BZC n nil (impl (triple_unionF g U V W)
    (impl (Z.applicationF g x y) (member y W))).
Proof.
  apply d_impl, d_impl.
  assert (HA : derives Z.BZC n
    (Z.applicationF g x y :: triple_unionF g U V W :: nil) (Z.applicationF g x y)) by mget.
  eapply d_exists_elim; [exact HA |].
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, ordered_pair_value_bound |mget].
    + mget.
  - mget.
Qed.

Theorem value_bound_exists n (g : Fin n) :
  derives Z.BZC n nil (ex (value_boundF (fsucc g) v0)).
Proof.
  eapply d_exists_elim; [apply union_exists |].
  eapply d_exists_elim; [apply closed_in_context, (union_exists _ v0) |].
  eapply d_exists_elim; [apply closed_in_context, (union_exists _ v0) |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename].
  apply (d_exists _ _ _ _ v2); cbn [instantiate rename].
  apply (d_exists _ _ _ _ v1); cbn [instantiate rename].
  apply d_and; [mget |apply d_and; mget].
Qed.

Theorem bounded_application_value n (g W x y : Fin n) :
  derives Z.BZC n nil (impl (value_boundF g W)
    (impl (Z.applicationF g x y) (member y W))).
Proof.
  apply d_impl, d_impl.
  assert (HB : derives Z.BZC n
    (Z.applicationF g x y :: value_boundF g W :: nil) (value_boundF g W)) by mget.
  eapply d_exists_elim; [exact HB |].
  eapply d_exists_elim; [mhead |].
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, application_value_bound |mget].
  - mget.
Qed.

Print Assumptions ordered_pair_value_bound.
Print Assumptions application_value_bound.
Print Assumptions value_bound_exists.
Print Assumptions bounded_application_value.
End MaterialValueBounds.
