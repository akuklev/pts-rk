(** Internal selector/application-value bridge at the ORIGINAL three-union
    bound, and its bounded-fiber selection specialization. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport BoundedApplication.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialApplication
  MaterialValueBounds MaterialBoundedSelection.

Module MaterialSelectionValue.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module S := MaterialBoundedSelection.MaterialBoundedSelection.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialApplication.MaterialApplication MaterialValueBounds.MaterialValueBounds.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).

Theorem choice_point_unique n (N c K v : Fin n) :
  derives Z.BZC n nil (impl (Z.choiceFunctionF N c)
    (impl (Z.applicationF c K v) (value_uniqueF c K v))).
Proof.
  apply d_impl, d_impl, d_all, d_impl.
  eapply S.choice_unique; mget.
Qed.

Lemma choice_value_from_application n G (N c W K y : Fin n) :
  derives Z.BZC n G (value_boundF c W) ->
  derives Z.BZC n G (Z.choiceFunctionF N c) ->
  derives Z.BZC n G (Z.applicationF c K y) ->
  derives Z.BZC n G (embed_bounded (applyValueF W c K y)).
Proof.
  intros HB HC HA; eapply d_apply; [|apply d_reflexivity].
  eapply d_and_right, d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, application_value |exact HA].
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, bounded_application_value |exact HB].
      * exact HA.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, choice_point_unique |exact HC].
    + exact HA.
Qed.

Theorem choice_apply_value n (N c W K y : Fin n) :
  derives Z.BZC n nil (impl (value_boundF c W)
    (impl (Z.choiceFunctionF N c) (impl (member K N)
      (iffF (Z.applicationF c K y) (embed_bounded (applyValueF W c K y)))))).
Proof.
  apply d_impl, d_impl, d_impl, d_and; apply d_impl.
  - eapply choice_value_from_application; mget.
  - lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HE : derives T s G (ex (Z.applicationF (fsucc c) (fsucc K) v0))) by
        (eapply S.choice_total; mget)
    end.
    eapply d_exists_elim; [exact HE |].
    lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (EY : derives T s G (equal (fsucc y) v0)) by
        (eapply d_apply;
          [eapply d_and_left, d_apply;
            [eapply d_apply;
              [eapply d_apply; [apply closed_in_context, application_value |mget]
                |eapply d_apply;
                  [eapply d_apply; [apply closed_in_context, bounded_application_value |mget] |mget]]
              |eapply d_apply;
                [eapply d_apply; [apply closed_in_context, choice_point_unique |mget] |mget]]
            |mget])
    end.
    pose proof (d_equality Z.BZC _ _ (Z.applicationF (fsucc (fsucc c))
      (fsucc (fsucc K)) v0) v0 (fsucc y) (equality_symmetric _ _ _ _ _ EY)) as HT.
    eapply HT; mget.
Qed.

Definition value_selectedF {n} (p : Bounded.Formula (S n)) (Y Q c W y : Fin n) :=
  ex (conj (member v0 (fsucc Q))
    (conj (S.fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0)
      (embed_bounded (applyValueF (fsucc W) (fsucc c) v0 (fsucc y))))).

Lemma value_selected_rename {n m} p (Y Q c W y : Fin n) (f : Fin n -> Fin m) :
  rename f (value_selectedF p Y Q c W y) =
  value_selectedF (rename_formula (weak f) p) (f Y) (f Q) (f c) (f W) (f y).
Proof.
  unfold value_selectedF, S.fiberF, iffF; cbn [rename]; rewrite !embed_rename, !rename_comp.
  assert (E : rename (fun i : Fin (S n) => weak (weak f) (weak fsucc i))
      (embed_bounded p) =
    rename (fun i : Fin (S n) => weak fsucc (weak f i)) (embed_bounded p)).
  { apply rename_ext; intro i; dependent elimination i; reflexivity. }
  rewrite E; reflexivity.
Qed.
Lemma value_selected_intro n G p (Y Q c W K y : Fin n) :
  derives Z.BZC n G (member K Q) -> derives Z.BZC n G (S.fiberF p Y K) ->
  derives Z.BZC n G (embed_bounded (applyValueF W c K y)) ->
  derives Z.BZC n G (value_selectedF p Y Q c W y).
Proof.
  intros HK HF HA; apply (d_exists _ _ _ _ K).
  unfold instantiate, value_selectedF, S.fiberF, iffF;
    cbn [rename]; rewrite !embed_rename, !rename_comp.
  assert (E : rename (fun i : Fin (S n) =>
      weak (fin_match K (fun i => i)) (weak fsucc i)) (embed_bounded p) = embed_bounded p).
  { transitivity (rename (fun i => i) (embed_bounded p));
      [apply rename_ext; intro i; dependent elimination i; reflexivity |apply rename_id]. }
  rewrite E; apply d_and; [exact HK |apply d_and; assumption].
Qed.

Theorem value_selected_equivalent n p (Y Q N c W y : Fin n) :
  derives Z.BZC n nil (impl (value_boundF c W)
    (impl (S.nonempty_subsetsF N Q) (impl (Z.choiceFunctionF N c)
      (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded p)))
        (iffF (value_selectedF p Y Q c W y) (S.selectedF p Y Q c y)))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl, d_and; apply d_impl.
  - lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HS : derives T s G (value_selectedF p Y Q c W y)) by mget
    end.
    eapply d_exists_elim; [exact HS |]; rewrite S.selected_shift.
    eapply S.selected_intro with (K := v0); [mget |mget |].
    eapply d_apply.
    + eapply d_and_right, d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, choice_apply_value |mget].
        -- mget.
      * eapply S.nonempty_subset_member; [mget |mget |].
        eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, S.fiber_inhabited |mget].
        -- rewrite embed_rename; cbn [List.map shift rename]; mget.
    + mget.
  - lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HS : derives T s G (S.selectedF p Y Q c y)) by mget
    end.
    eapply d_exists_elim; [exact HS |]; unfold shift; rewrite value_selected_rename.
    eapply value_selected_intro with (K := v0); [mget |mget |].
    eapply choice_value_from_application; mget.
Qed.

Print Assumptions choice_point_unique.
Print Assumptions choice_apply_value.
Print Assumptions value_selected_equivalent.
End MaterialSelectionValue.
