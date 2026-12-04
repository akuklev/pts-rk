(** Material BZC laws for the LITERAL original selection certificate.
    The source relation is an arbitrary bounded formula, not a supplied
    semantic table. The graph uses the original annotated pair encoding. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport BoundedApplication BoundedFormulaSelection.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialGraphs
  MaterialBoundedSelection MaterialSelectionValue MaterialValueBounds.

Module MaterialSelectedGraphs.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module G := MaterialGraphs.MaterialGraphs.
Module S := MaterialBoundedSelection.MaterialBoundedSelection.
Module V := MaterialSelectionValue.MaterialSelectionValue.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialValueBounds.MaterialValueBounds.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).

Definition candidate {k n} (p : Bounded.Formula (S (S k)))
    (f : Fin k -> Fin n) (x : Fin n) : Bounded.Formula (S n) :=
  rename_formula (fin_match v0 (fin_match (fsucc x) (fun i => fsucc (f i)))) p.

Lemma candidate_rename {k n m} p (f : Fin k -> Fin n) x (h : Fin n -> Fin m) :
  rename_formula (weak h) (candidate p f x) =
  candidate p (fun i => h (f i)) (h x).
Proof.
  unfold candidate; rewrite bounded_rename_comp; apply bounded_rename_ext;
    intro i; dependent elimination i as [fzero |fsucc j]; [reflexivity |].
  dependent elimination j; reflexivity.
Qed.
Lemma candidate_atom {k n} p (f : Fin k -> Fin n) x y :
  S.atomF (candidate p f x) y = G.relationF p f x y.
Proof.
  unfold S.atomF, candidate, G.relationF, instantiate;
    rewrite embed_rename, rename_comp; apply rename_ext;
    intro i; dependent elimination i as [fzero |fsucc j]; [reflexivity |].
  dependent elimination j; reflexivity.
Qed.
Lemma candidate_body {k n} p (f : Fin k -> Fin n) x :
  embed_bounded (candidate p f x) =
  G.relationF p (fun i => fsucc (f i)) (fsucc x) v0.
Proof. unfold candidate, G.relationF; rewrite embed_rename; reflexivity. Qed.

(** These are the four ORIGINAL certificate parameters: codomain, its
    powerset, subset selector and the selector's three-union value bound. *)
Definition parameters {k n} (f : Fin k -> Fin n) (Y Q c W : Fin n) :=
  fin_match Y (fin_match Q (fin_match c (fin_match W f))).
Definition certificateF {k n} p (f : Fin k -> Fin n) (Y Q c W x y : Fin n) :=
  G.relationF (selection_certificate p) (parameters f Y Q c W) x y.

Lemma certificate_rename {k n m} p (f : Fin k -> Fin n) Y Q c W x y
    (h : Fin n -> Fin m) :
  rename h (certificateF p f Y Q c W x y) =
  certificateF p (fun i => h (f i)) (h Y) (h Q) (h c) (h W) (h x) (h y).
Proof.
  unfold certificateF, G.relationF; rewrite rename_comp; apply rename_ext; intro i.
  do 6 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]).
  reflexivity.
Qed.

Lemma certificate_parameters {k n m} p (f : Fin k -> Fin n) Y Q c W
    (h : Fin n -> Fin m) (x y : Fin m) :
  G.relationF (selection_certificate p) (fun i => h (parameters f Y Q c W i)) x y =
  certificateF p (fun i => h (f i)) (h Y) (h Q) (h c) (h W) x y.
Proof.
  unfold certificateF, G.relationF; apply rename_ext; intro i.
  do 6 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]).
  reflexivity.
Qed.

Definition bounded_value_selectedF {n} (p : Bounded.Formula (S n))
    (Y Q c W y : Fin n) :=
  Bounded.ex Q
    (Bounded.conj
      (Bounded.all v0 (Bounded.conj (Bounded.member v0 (fsucc (fsucc Y)))
        (rename_formula (weak (@fsucc n)) p)))
      (Bounded.conj
        (Bounded.all (fsucc Y) (Bounded.impl (rename_formula (weak (@fsucc n)) p)
          (Bounded.member v0 v1)))
        (applyValueF (fsucc W) (fsucc c) v0 (fsucc y)))).

Lemma certificate_expands {k n} p (f : Fin k -> Fin n) Y Q c W x y :
  certificateF p f Y Q c W x y =
  embed_bounded (bounded_value_selectedF (candidate p f x) Y Q c W y).
Proof.
  unfold certificateF, G.relationF, selection_certificate,
    bounded_value_selectedF.
  cbn [embed_bounded rename]; rewrite !embed_rename, !rename_comp.
  assert (E : rename
      (fun i => weak (weak (fin_match y (fin_match x (parameters f Y Q c W))))
        (selection_lift i)) (embed_bounded p) =
    rename (fun i => weak fsucc
      (fin_match v0 (fin_match (fsucc x) (fun i => fsucc (f i))) i))
      (embed_bounded p)).
  { apply rename_ext; intro i; dependent elimination i as [fzero |fsucc j];
      [reflexivity |]; dependent elimination j; reflexivity. }
  rewrite E; unfold candidate; rewrite embed_rename, rename_comp; reflexivity.
Qed.

Theorem bounded_value_selected_equivalent n p (Y Q c W y : Fin n) :
  derives Z.BZC n nil (iffF
    (embed_bounded (bounded_value_selectedF p Y Q c W y))
    (V.value_selectedF p Y Q c W y)).
Proof.
  apply d_and; apply d_impl.
  - lazymatch goal with |- derives ?T ?s ?C _ =>
      assert (HE : derives T s C
        (embed_bounded (bounded_value_selectedF p Y Q c W y))) by mget
    end.
    eapply d_exists_elim; [exact HE |]; unfold shift; rewrite V.value_selected_rename.
    eapply V.value_selected_intro with (K := v0); [mget | |mget].
    eapply d_apply; [eapply d_and_left; apply closed_in_context, S.bounded_fiber_equivalent |].
    apply d_and; mget.
  - lazymatch goal with |- derives ?T ?s ?C _ =>
      assert (HE : derives T s C (V.value_selectedF p Y Q c W y)) by mget
    end.
    eapply d_exists_elim; [exact HE |].
    apply exists_shift_intro; cbn [bounded_value_selectedF embed_bounded instantiate rename].
    apply d_and; [mget |].
    lazymatch goal with |- derives ?T ?s ?C _ =>
      assert (HF : derives T s C (embed_bounded
        (S.bounded_fiberF (rename_formula (weak (@fsucc n)) p) (fsucc Y) v0))) by
        (eapply d_apply;
          [eapply d_and_right; apply closed_in_context, S.bounded_fiber_equivalent |mget])
    end.
    apply d_and; [exact (d_and_left _ _ _ _ _ HF) |].
    apply d_and; [exact (d_and_right _ _ _ _ _ HF) |mget].
Qed.

Theorem certificate_selected n k p (f : Fin k -> Fin n) (Y Q N c W x y : Fin n) :
  derives Z.BZC n nil (impl (value_boundF c W)
    (impl (S.nonempty_subsetsF N Q) (impl (Z.choiceFunctionF N c)
      (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded (candidate p f x))))
        (iffF (certificateF p f Y Q c W x y)
          (S.selectedF (candidate p f x) Y Q c y)))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl, d_and; apply d_impl.
  - eapply d_apply.
    + eapply d_and_left, d_apply.
      * eapply d_apply.
        -- eapply d_apply.
           ++ eapply d_apply; [apply closed_in_context, V.value_selected_equivalent |mget].
           ++ mget.
        -- mget.
      * mget.
    + eapply d_apply.
      * eapply d_and_left; apply closed_in_context, bounded_value_selected_equivalent.
      * rewrite <- certificate_expands; mget.
  - rewrite certificate_expands; eapply d_apply.
    + eapply d_and_right; apply closed_in_context, bounded_value_selected_equivalent.
    + eapply d_apply.
      * eapply d_and_right, d_apply.
        -- eapply d_apply.
           ++ eapply d_apply.
              ** eapply d_apply; [apply closed_in_context, V.value_selected_equivalent |mget].
              ** mget.
           ++ mget.
        -- mget.
      * mget.
Qed.

Definition selectorF {n} (Y Q N c W : Fin n) :=
  conj (Z.powerF Q Y) (conj (S.nonempty_subsetsF N Q)
    (conj (Z.choiceFunctionF N c) (value_boundF c W))).

Lemma certificate_to_selected k n C p (f : Fin k -> Fin n) Y Q N c W x y :
  derives Z.BZC n C (selectorF Y Q N c W) ->
  derives Z.BZC n C
    (ex (conj (member v0 (fsucc Y)) (embed_bounded (candidate p f x)))) ->
  derives Z.BZC n C (certificateF p f Y Q c W x y) ->
  derives Z.BZC n C (S.selectedF (candidate p f x) Y Q c y).
Proof.
  intros HS HE HP; eapply d_apply.
  - eapply d_and_left, d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, certificate_selected |mproject HS].
        -- mproject HS.
      * mproject HS.
    + exact HE.
  - exact HP.
Qed.
Lemma selected_to_certificate k n C p (f : Fin k -> Fin n) Y Q N c W x y :
  derives Z.BZC n C (selectorF Y Q N c W) ->
  derives Z.BZC n C
    (ex (conj (member v0 (fsucc Y)) (embed_bounded (candidate p f x)))) ->
  derives Z.BZC n C (S.selectedF (candidate p f x) Y Q c y) ->
  derives Z.BZC n C (certificateF p f Y Q c W x y).
Proof.
  intros HS HE HP; eapply d_apply.
  - eapply d_and_right, d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, certificate_selected |mproject HS].
        -- mproject HS.
      * mproject HS.
    + exact HE.
  - exact HP.
Qed.

Theorem certificate_inhabited k n p (f : Fin k -> Fin n) (Y Q N c W x : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (ex (conj (member v0 (fsucc Y)) (embed_bounded (candidate p f x))))
      (ex (conj (member v0 (fsucc Y))
        (certificateF p (fun i => fsucc (f i))
          (fsucc Y) (fsucc Q) (fsucc c) (fsucc W) (fsucc x) v0))))).
Proof.
  apply d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HE : derives T s C (S.selected_existsF (candidate p f x) Y Q c)) by
      (eapply d_apply;
        [eapply d_apply;
          [eapply d_apply;
            [eapply d_apply; [apply closed_in_context, S.selected_total |mget] |mget] |mget] |mget])
  end.
  eapply d_exists_elim; [exact HE |].
  apply exists_shift_intro.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    change (derives T s C (conj (member v0 (fsucc Y))
      (certificateF p (fun i => fsucc (f i))
        (fsucc Y) (fsucc Q) (fsucc c) (fsucc W) (fsucc x) v0)))
  end.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HV : derives T s C
      (conj (member v0 (fsucc Y))
        (S.atomF (candidate p (fun i => fsucc (f i)) (fsucc x)) v0))) by
      (eapply d_apply;
        [eapply d_apply; [apply closed_in_context, S.selected_value |mget] |];
        rewrite <- candidate_rename; mget)
  end.
  apply d_and; [mproject HV |].
  eapply selected_to_certificate with (N := fsucc N).
  - mget.
  - rewrite <- candidate_rename, embed_rename; cbn [List.map shift rename]; mget.
  - rewrite <- candidate_rename; mget.
Qed.

Theorem certificate_total k n p (f : Fin k -> Fin n) (X Y Q N c W : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (G.relation_totalF (selection_certificate p) (parameters f Y Q c W) X Y))).
Proof.
  apply d_impl, d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite G.total_rename.
  rewrite (certificate_parameters p f Y Q c W (fun i => fsucc (fsucc i))).
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, certificate_inhabited |mget].
  - rewrite candidate_body; eapply G.relation_total_apply; mget.
Qed.

Theorem certificate_unique k n p (f : Fin k -> Fin n) (X Y Q N c W : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (G.relation_uniqueF (selection_certificate p) (parameters f Y Q c W) X Y))).
Proof.
  apply d_impl, d_impl, d_all, d_all, d_all,
    d_impl, d_impl, d_impl, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite !G.total_rename.
  rewrite !(certificate_parameters p f Y Q c W (fun i => fsucc (fsucc (fsucc i)))).
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HE : derives T s C (ex (conj
      (member v0 (fsucc (fsucc (fsucc (fsucc Y)))))
      (embed_bounded (candidate p (fun i => fsucc (fsucc (fsucc (f i))))
        (fsucc (fsucc v0))))))) by
      (rewrite candidate_body; eapply G.relation_total_apply; mget)
  end.
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply; [apply closed_in_context, S.selected_unique |mget].
    + eapply certificate_to_selected; [mget |exact HE |mget].
  - eapply certificate_to_selected; [mget |exact HE |mget].
Qed.

Theorem selected_function_exists k n p (f : Fin k -> Fin n) (X Y Q N c W : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (ex (conj
        (G.graphF (selection_certificate p)
          (fun i => fsucc (parameters f Y Q c W i)) v0 (fsucc X) (fsucc Y))
        (G.functionF v0 (fsucc X) (fsucc Y)))))).
Proof.
  apply d_impl, d_impl; eapply d_apply.
  - eapply d_apply; [apply closed_in_context, G.functional_graph_exists |].
    eapply d_apply;
      [eapply d_apply; [apply closed_in_context, certificate_total |mget] |mget].
  - eapply d_apply;
      [eapply d_apply; [apply closed_in_context, certificate_unique |mget] |mget].
Qed.

Lemma certificate_value k n C p (f : Fin k -> Fin n) Y Q N c W x y :
  derives Z.BZC n C (selectorF Y Q N c W) ->
  derives Z.BZC n C
    (ex (conj (member v0 (fsucc Y)) (embed_bounded (candidate p f x)))) ->
  derives Z.BZC n C (certificateF p f Y Q c W x y) ->
  derives Z.BZC n C (conj (member y Y) (G.relationF p f x y)).
Proof.
  intros HS HE HP; rewrite <- candidate_atom.
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, S.selected_value |mproject HS].
  - eapply certificate_to_selected; eassumption.
Qed.

Theorem selected_graph_value k n p (f : Fin k -> Fin n) (g X Y Q N c W x y : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (impl (G.graphF (selection_certificate p) (parameters f Y Q c W) g X Y)
        (impl (Z.applicationF g x y)
          (conj (member y Y) (G.relationF p f x y)))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HE : derives T s C (conj (member x X)
      (conj (member y Y) (certificateF p f Y Q c W x y)))) by
      (eapply G.graph_application_elim; mget)
  end.
  eapply certificate_value.
  - mget.
  - rewrite candidate_body; eapply G.relation_total_apply; [mget |mproject HE].
  - mproject HE.
Qed.

Definition chosenF {k n} p (f : Fin k -> Fin n) (g X Y : Fin n) :=
  conj (G.functionF g X Y)
    (all (all (impl (Z.applicationF (fsucc (fsucc g)) v1 v0)
      (G.relationF p (fun i => fsucc (fsucc (f i))) v1 v0)))).

Lemma chosen_rename {k n m} p (f : Fin k -> Fin n) g X Y (h : Fin n -> Fin m) :
  rename h (chosenF p f g X Y) = chosenF p (fun i => h (f i)) (h g) (h X) (h Y).
Proof.
  unfold chosenF; cbn [rename]; rewrite G.relation_rename; reflexivity.
Qed.
Lemma chosen_exists_rename {k n m} p (f : Fin k -> Fin n) X Y (h : Fin n -> Fin m) :
  rename h (ex (chosenF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))) =
  ex (chosenF p (fun i => fsucc (h (f i))) v0 (fsucc (h X)) (fsucc (h Y))).
Proof. cbn [rename]; rewrite chosen_rename; reflexivity. Qed.

Lemma graph_parameter_ext k n p (f f' : Fin k -> Fin n) g X Y :
  (forall i, f i = f' i) -> G.graphF p f g X Y = G.graphF p f' g X Y.
Proof.
  intro E; unfold G.graphF, G.relation_edgeF, G.relationF.
  assert (ER : rename (fin_match v0 (fin_match v1
      (fun i => fsucc (fsucc (fsucc (f i)))))) (embed_bounded p) =
    rename (fin_match v0 (fin_match v1
      (fun i => fsucc (fsucc (fsucc (f' i)))))) (embed_bounded p)).
  { apply rename_ext; intro i.
    dependent elimination i as [fzero |fsucc j]; [reflexivity |].
    dependent elimination j as [fzero |fsucc j]; [reflexivity |];
      cbn; rewrite E; reflexivity. }
  rewrite ER; reflexivity.
Qed.

Lemma selected_graph_parameters {k n m} p (f : Fin k -> Fin n) Y Q c W
    (h : Fin n -> Fin m) (g X Y' : Fin m) :
  G.graphF (selection_certificate p) (fun i => h (parameters f Y Q c W i)) g X Y' =
  G.graphF (selection_certificate p)
    (parameters (fun i => h (f i)) (h Y) (h Q) (h c) (h W)) g X Y'.
Proof.
  apply graph_parameter_ext; intro i.
  do 4 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]).
  reflexivity.
Qed.

Theorem selected_graph_laws k n p (f : Fin k -> Fin n) (g X Y Q N c W : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (impl (G.graphF (selection_certificate p) (parameters f Y Q c W) g X Y)
        (chosenF p f g X Y)))).
Proof.
  apply d_impl, d_impl, d_impl, d_and.
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, G.graph_function_laws |mget].
      * eapply d_apply;
          [eapply d_apply; [apply closed_in_context, certificate_total |mget] |mget].
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, certificate_unique |mget] |mget].
  - apply d_all, d_all, d_impl.
    cbn [List.map]; unfold shift; rewrite !G.total_rename, !G.graph_rename.
    rewrite (selected_graph_parameters p f Y Q c W (fun i => fsucc (fsucc i))).
    eapply d_and_right, d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, selected_graph_value |mget].
        -- mget.
      * mget.
    + mget.
Qed.

Theorem selected_choice_exists k n p (f : Fin k -> Fin n) (X Y Q N c W : Fin n) :
  derives Z.BZC n nil (impl (selectorF Y Q N c W)
    (impl (G.relation_totalF p f X Y)
      (ex (chosenF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))))).
Proof.
  apply d_impl, d_impl.
  eapply d_exists_elim.
  - apply closed_in_context, (G.graph_exists _ _ (selection_certificate p)
      (parameters f Y Q c W) X Y).
  - cbn [List.map]; unfold shift;
      rewrite chosen_exists_rename, G.total_rename, selected_graph_parameters.
    apply (d_exists _ _ _ _ v0); unfold instantiate; rewrite chosen_rename.
    eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, selected_graph_laws |mget].
      * mget.
    + mget.
Qed.

(** No selector, graph, uniqueness, hierarchy or denotation table is assumed
    here. Only totality of the arbitrary bounded SOURCE relation is an
    object-language premise. Power Set, bounded Separation, material Choice
    and the preceding ORIGINAL three-union/pair proofs construct the result. *)
Theorem bounded_formula_choice k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives Z.BZC n nil (impl (G.relation_totalF p f X Y)
    (ex (chosenF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y)))).
Proof.
  apply d_impl.
  eapply d_exists_elim; [apply closed_in_context, (S.bounded_subset_selector_exists n Y) |].
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [apply closed_in_context, (value_bound_exists _ v0) |].
  cbn [List.map]; unfold shift; rewrite !chosen_exists_rename, !G.total_rename.
  eapply d_apply.
  - eapply d_apply.
    + apply closed_in_context, (selected_choice_exists _ _ p
        (fun i => fsucc (fsucc (fsucc (fsucc (f i)))))
        (fsucc (fsucc (fsucc (fsucc X))))
        (fsucc (fsucc (fsucc (fsucc Y))))
        (fsucc (fsucc (fsucc v0))) (fsucc (fsucc v0)) v1 v0).
    + unfold selectorF; apply d_and; [mget |].
      apply d_and; [mget |apply d_and; mget].
  - mget.
Qed.

Print Assumptions bounded_value_selected_equivalent.
Print Assumptions certificate_selected.
Print Assumptions certificate_inhabited.
Print Assumptions certificate_total.
Print Assumptions certificate_unique.
Print Assumptions selected_function_exists.
Print Assumptions selected_graph_value.
Print Assumptions selected_graph_laws.
Print Assumptions selected_choice_exists.
Print Assumptions bounded_formula_choice.
End MaterialSelectedGraphs.
