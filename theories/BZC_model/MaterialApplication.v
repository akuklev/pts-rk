(** Internal bridge from ORIGINAL graph application to the existing
    union-valued applyValueF. No native application correctness is used. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedApplication
  BoundedFormulas.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialGraphs.

Module MaterialApplication.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialGraphs.MaterialGraphs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).

Definition value_uniqueF {n} (g x v : Fin n) :=
  all (impl (Z.applicationF (fsucc g) (fsucc x) v0) (equal v0 (fsucc v))).

Lemma value_unique_apply n G (g x v y : Fin n) :
  derives Z.BZC n G (value_uniqueF g x v) ->
  derives Z.BZC n G (Z.applicationF g x y) -> derives Z.BZC n G (equal y v).
Proof.
  intros HU HA; exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ y HU) HA).
Qed.

Lemma apply_value_cover n G (W g x y z : Fin n) :
  derives Z.BZC n G (embed_bounded (applyValueF W g x y)) ->
  derives Z.BZC n G (member z y) ->
  derives Z.BZC n G (ex (conj (member v0 (fsucc W))
    (conj (Z.applicationF (fsucc g) (fsucc x) v0) (member (fsucc z) v0)))).
Proof.
  intros HV HZ; exact (d_apply _ _ _ _ _
    (d_specialize _ _ _ _ z (d_and_left _ _ _ _ _ HV)) HZ).
Qed.
Lemma apply_value_contains n G (W g x y v z : Fin n) :
  derives Z.BZC n G (embed_bounded (applyValueF W g x y)) ->
  derives Z.BZC n G (member v W) -> derives Z.BZC n G (Z.applicationF g x v) ->
  derives Z.BZC n G (member z v) -> derives Z.BZC n G (member z y).
Proof.
  intros HV HB HA HZ.
  pose proof (d_apply _ _ _ _ _
    (d_apply _ _ _ _ _ (d_specialize _ _ _ _ v (d_and_right _ _ _ _ _ HV)) HB) HA) as HS.
  exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ z HS) HZ).
Qed.

Theorem application_value n (W g x v y : Fin n) :
  derives Z.BZC n nil (impl (Z.applicationF g x v)
    (impl (member v W) (impl (value_uniqueF g x v)
      (iffF (embed_bounded (applyValueF W g x y)) (equal y v))))).
Proof.
  apply d_impl, d_impl, d_impl, d_and; apply d_impl.
  - apply set_extensionality, d_all, d_and; apply d_impl.
    + lazymatch goal with |- derives ?T ?s ?G _ =>
        assert (HC : derives T s G (ex (conj (member v0 (fsucc (fsucc W)))
          (conj (Z.applicationF (fsucc (fsucc g)) (fsucc (fsucc x)) v0)
            (member v1 v0))))) by (eapply apply_value_cover; mget)
      end.
      eapply d_exists_elim; [exact HC |].
      eapply member_transport with (A := v0).
      * eapply value_unique_apply; mget.
      * mget.
    + eapply apply_value_contains; mget.
  - apply d_and.
    + apply d_all, d_impl.
      apply (d_exists _ _ _ _ (fsucc v)); cbn [instantiate rename]; apply d_and; [mget |].
      apply d_and; [mget |].
      eapply member_transport; mget.
    + apply d_all, d_impl, d_impl, d_all, d_impl.
      eapply member_transport with (A := fsucc (fsucc v)).
      * apply equality_symmetric; mget.
      * eapply member_transport with (A := v1).
        -- eapply value_unique_apply; mget.
        -- mget.
Qed.

Theorem graph_point_unique k n p (f : Fin k -> Fin n) (g X Y x v : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (impl (relation_uniqueF p f X Y) (impl (Z.applicationF g x v) (value_uniqueF g x v)))).
Proof.
  apply d_impl, d_impl, d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite graph_rename, unique_rename.
  lazymatch goal with |- derives ?T ?s ?G _ =>
    assert (HP : derives T s G (conj (member (fsucc x) (fsucc X))
      (conj (member v0 (fsucc Y))
        (relationF p (fun i => fsucc (f i)) (fsucc x) v0)))) by
      (eapply graph_application_elim; mget);
    assert (HQ : derives T s G (conj (member (fsucc x) (fsucc X))
      (conj (member (fsucc v) (fsucc Y))
        (relationF p (fun i => fsucc (f i)) (fsucc x) (fsucc v))))) by
      (eapply graph_application_elim; mget)
  end.
  eapply relation_unique_apply; first [mget |mproject HP |mproject HQ].
Qed.

Theorem graph_application_value k n p (f : Fin k -> Fin n) (g X Y x v y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (impl (relation_uniqueF p f X Y) (impl (Z.applicationF g x v)
      (iffF (embed_bounded (applyValueF Y g x y)) (equal y v))))).
Proof.
  apply d_impl, d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?G _ =>
    assert (HP : derives T s G (conj (member x X)
      (conj (member v Y) (relationF p f x v)))) by
      (eapply graph_application_elim; mget)
  end.
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, application_value |mget].
    + mproject HP.
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, graph_point_unique |mget].
      * mget.
    + mget.
Qed.

Print Assumptions value_unique_apply.
Print Assumptions apply_value_cover.
Print Assumptions apply_value_contains.
Print Assumptions application_value.
Print Assumptions graph_point_unique.
Print Assumptions graph_application_value.
End MaterialApplication.
