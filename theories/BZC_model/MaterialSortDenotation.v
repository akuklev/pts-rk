(** Internal totality of the ORIGINAL sort-denotation certificate. Its
    numeral graph and singleton-closure laws remain explicit global-data
    obligations; no native agreement, denotation totality or Choice is used. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedProducts.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialNodes
  MaterialSemanticValidity MaterialValidityConstructors MaterialTuples
  MaterialDenotationConstructors MaterialValuationScoping.

Module MaterialSortDenotation.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Module C := MaterialDenotationConstructors.MaterialDenotationConstructors.
Module MT := MaterialTuples.MaterialTuples.
Import MaterialValuationScoping.MaterialValuationScoping (model_parameters).
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).

Definition singletonClosedF {n} (O : Fin n) :=
  all (impl (member v0 (fsucc O))
    (ex (conj (member v0 (fsucc (fsucc O))) (singletonF v0 v1)))).
Definition graphTotalF {n} (g X Y : Fin n) :=
  embed_bounded (BoundedProducts.totalF X Y g).
Definition graphUniqueF {n} (g X Y : Fin n) :=
  embed_bounded (BoundedProducts.uniqueF X Y g).
Definition sortF {n} (p : Fin 14 -> Fin n) t v :=
  embed_bounded (DR.sortF p t v).

Lemma singleton_closed_rename {n m} (O : Fin n) (h : Fin n -> Fin m) :
  rename h (singletonClosedF O) = singletonClosedF (h O).
Proof. reflexivity. Qed.
Lemma graph_total_rename {n m} (g X Y : Fin n) (h : Fin n -> Fin m) :
  rename h (graphTotalF g X Y) = graphTotalF (h g) (h X) (h Y).
Proof. reflexivity. Qed.
Lemma graph_unique_rename {n m} (g X Y : Fin n) (h : Fin n -> Fin m) :
  rename h (graphUniqueF g X Y) = graphUniqueF (h g) (h X) (h Y).
Proof. reflexivity. Qed.
Lemma sort_rename {n m} (p : Fin 14 -> Fin n) t v (h : Fin n -> Fin m) :
  rename h (sortF p t v) = sortF (fun i => h (p i)) (h t) (h v).
Proof.
  unfold sortF, DR.sortF; rewrite !embed_rename, rename_comp; reflexivity.
Qed.

Lemma singleton_closed_apply Th n D (O x : Fin n) :
  derives Th n D (singletonClosedF O) -> derives Th n D (member x O) ->
  derives Th n D (ex (conj (member v0 (fsucc O)) (singletonF v0 (fsucc x)))).
Proof.
  intros HC HX; exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ x HC) HX).
Qed.
Lemma graph_total_apply Th n D (g X Y x : Fin n) :
  derives Th n D (graphTotalF g X Y) -> derives Th n D (member x X) ->
  derives Th n D (ex (conj (member v0 (fsucc Y))
    (Z.applicationF (fsucc g) (fsucc x) v0))).
Proof.
  intros HG HX; exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ x HG) HX).
Qed.

Lemma sort_shape {n} (p : Fin 14 -> Fin n) t v :
  sortF p t v = ex (conj (member v0 (fsucc (p DR.DG.oslot)))
    (ex (conj (member v0 (DR.up 2 (p DR.DG.oslot)))
      (ex (conj (member v0 (DR.up 3 (p DR.DG.oslot)))
        (conj (Z.ordered_pairF (DR.up 3 t) (DR.up 3 (p DR.DG.zslot)) v2)
          (conj (Z.applicationF (DR.up 3 (p DR.DG.tripleslot)) v2 v1)
            (conj (singletonF v0 v1) (singletonF (DR.up 3 v) v0))))))))).
Proof. reflexivity. Qed.

Lemma sort_intro Th n D (p : Fin 14 -> Fin n) t v k b s :
  derives Th n D (member k (p DR.DG.oslot)) ->
  derives Th n D (member b (p DR.DG.oslot)) ->
  derives Th n D (member s (p DR.DG.oslot)) ->
  derives Th n D (Z.ordered_pairF t (p DR.DG.zslot) k) ->
  derives Th n D (Z.applicationF (p DR.DG.tripleslot) k b) ->
  derives Th n D (singletonF s b) -> derives Th n D (singletonF v s) ->
  derives Th n D (sortF p t v).
Proof.
  intros Hk Hb Hs Ht Hg HS HV; rewrite sort_shape.
  apply (d_exists _ _ _ _ k); cbn [instantiate rename];
    apply d_and; [exact Hk |].
  apply (d_exists _ _ _ _ b); cbn [instantiate rename];
    apply d_and; [exact Hb |].
  apply (d_exists _ _ _ _ s); cbn [instantiate rename];
    apply d_and; [exact Hs |].
  apply d_and; [exact Ht |apply d_and; [exact Hg |apply d_and; assumption]].
Qed.

(** A deduction in any theory, in particular the empty set-axiom theory.
    The two successors are constructed, not chosen from denotation fibers. *)
Theorem sort_certificate_total Th n (p : Fin 14 -> Fin n) t k :
  derives Th n nil (impl (singletonClosedF (p DR.DG.oslot))
    (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (member k (p DR.DG.oslot))
        (impl (Z.ordered_pairF t (p DR.DG.zslot) k)
          (ex (conj (member v0 (fsucc (p DR.DG.oslot)))
            (sortF (fun i => fsucc (p i)) (fsucc t) v0))))))).
Proof.
  do 4 apply d_impl.
  eapply d_exists_elim; [eapply graph_total_apply; [mnth 2 |mnth 1] |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite sort_rename,
    singleton_closed_rename, graph_total_rename, couple_rename.
  eapply d_exists_elim.
  - eapply singleton_closed_apply; [mnth 4 |mhead].
  - cbn [List.map]; unfold shift; cbn [rename]; rewrite sort_rename,
      singleton_closed_rename, graph_total_rename, couple_rename.
    eapply d_exists_elim.
    + eapply singleton_closed_apply; [mnth 5 |mhead].
    + cbn [List.map]; unfold shift; cbn [rename]; rewrite sort_rename.
      apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite sort_rename.
      apply d_and; [mhead |].
      eapply sort_intro with (k := DR.up 3 k) (b := v2) (s := v1);
        [mnth 4 |mnth 2 |mnth 1 |mnth 3 |mnth 2 |mnth 1 |mhead].
Qed.

Corollary sort_certificate_total_without_axioms n (p : Fin 14 -> Fin n) t k :
  derives (fun _ _ => False) n nil (impl (singletonClosedF (p DR.DG.oslot))
    (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (member k (p DR.DG.oslot))
        (impl (Z.ordered_pairF t (p DR.DG.zslot) k)
          (ex (conj (member v0 (fsucc (p DR.DG.oslot)))
            (sortF (fun i => fsucc (p i)) (fsucc t) v0))))))).
Proof. apply sort_certificate_total. Qed.

Print Assumptions sort_intro.
Print Assumptions sort_certificate_total_without_axioms.

Lemma application_input_transport Th n D (g x x' y : Fin n) :
  derives Th n D (equal x x') -> derives Th n D (Z.applicationF g x y) ->
  derives Th n D (Z.applicationF g x' y).
Proof.
  intros E H; exact (d_equality _ _ _
    (Z.applicationF (fsucc g) v0 (fsucc y)) x x' E H).
Qed.
Lemma singleton_argument_transport Th n D (s x y : Fin n) :
  derives Th n D (equal x y) -> derives Th n D (singletonF s x) ->
  derives Th n D (singletonF s y).
Proof.
  intros E H; exact (d_equality _ _ _ (singletonF (fsucc s) v0) x y E H).
Qed.
Lemma graph_unique_apply Th n D (g X Y x y z : Fin n) :
  derives Th n D (graphUniqueF g X Y) -> derives Th n D (member x X) ->
  derives Th n D (member y Y) -> derives Th n D (member z Y) ->
  derives Th n D (Z.applicationF g x y) -> derives Th n D (Z.applicationF g x z) ->
  derives Th n D (equal y z).
Proof.
  intros HU HX HY HZ HA HB.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ x HU) HX) as H1.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ y H1) HY) as H2.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ z H2) HZ) as H3.
  exact (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ H3 HA) HB).
Qed.

(** Uniqueness uses original pair injectivity and Extensionality, not Choice.
    This is uniqueness of the leaf certificate, not arbitrary denotation. *)
Theorem sort_certificate_unique n (p : Fin 14 -> Fin n) t v w :
  derives Z.BZC n nil
    (impl (graphUniqueF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (sortF p t v) (impl (sortF p t w) (equal v w)))).
Proof.
  do 3 apply d_impl.
  eapply d_exists_elim; [rewrite sort_shape; mnth 1 |].
  do 2 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite sort_rename, graph_unique_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HS : derives Th s D (sortF (fun i => DR.up 3 (p i))
      (DR.up 3 t) (DR.up 3 w))) by mnth 3
  end.
  rewrite sort_shape in HS.
  eapply d_exists_elim; [exact HS |].
  do 2 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite ?graph_unique_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (EK : derives Th s D (equal (DR.up 3 v2) v2))
  end.
  { eapply d_and_right.
    eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (ordered_pair_injective _
        (DR.up 6 t) (DR.up 6 t) (DR.up 6 (p DR.DG.zslot))
        (DR.up 6 (p DR.DG.zslot)) (DR.up 3 v2) v2)
      |mnth 3] |mhead] |apply d_reflexivity]. }
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (EB : derives Th s D (equal (DR.up 3 v1) v1))
  end.
  { eapply graph_unique_apply with (x := v2).
    + mnth 8.
    + mnth 2.
    + mnth 4.
    + mnth 1.
    + eapply application_input_transport; [exact EK |mnth 3].
    + mhead. }
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (ES : derives Th s D (equal (DR.up 3 v0) v0))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (singleton_unique _ (DR.up 3 v0) v0 v1) |] |mhead].
    eapply singleton_argument_transport; [exact EB |mnth 3]. }
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (singleton_unique _ (DR.up 6 v) (DR.up 6 w) v0) |] |mhead].
  eapply singleton_argument_transport; [exact ES |mnth 3].
Qed.

(** No supplied value, leaf witness or judgment node remains. The actual
    numeral-graph and hierarchy laws are explicit, still to be instantiated
    by the internal global-data construction. *)
Theorem typed_sort_denotation_exists n (p : Fin 14 -> Fin n) a G r t T k :
  derives Z.BZC n nil
    (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
      (impl (MT.emptyMemberF (p DR.DG.hslot))
        (impl (MT.pairClosedF (p DR.DG.hslot))
          (impl (Z.subsetF (p DR.DG.oslot) (p DR.DG.hslot))
            (impl (singletonClosedF (p DR.DG.oslot))
              (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
                (impl (C.TS.typingF (model_parameters p) a G t T)
                  (impl (validF p a G r) (impl (member k (p DR.DG.oslot))
                    (impl (Z.ordered_pairF t (p DR.DG.zslot) k)
                      (ex (conj (member v0 (fsucc (p DR.DG.oslot)))
                        (denotationF (fun i => fsucc (p i)) (fsucc a) (fsucc G)
                          (fsucc r) (fsucc t) v0))))))))))))).
Proof.
  do 10 apply d_impl.
  eapply d_exists_elim.
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (sort_certificate_total Z.BZC n p t k)
      |mnth 5] |mnth 4] |mnth 1] |mhead].
  - cbn [List.map]; unfold shift; cbn [rename]; rewrite denotation_rename,
      C.typing_model_rename, valid_rename.
    apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite denotation_rename.
    apply d_and; [mhead |].
    eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (C.typed_valid_leaf_from_closure _
          (fun i => fsucc (p i)) (fsucc a) (fsucc G) (fsucc r)
          (fsucc t) (fsucc T) v0)
        |mnth 10] |mnth 9] |mnth 8] |mnth 7] |mnth 4] |mnth 3] |] |].
    + eapply subset_member; [mnth 7 |mhead].
    + apply d_or_left; mhead.
Qed.

Print Assumptions sort_certificate_unique.
Print Assumptions typed_sort_denotation_exists.
End MaterialSortDenotation.
