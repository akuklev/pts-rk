(** Collect the ORIGINAL sort certificates as a bounded functional graph.
    Totality/uniqueness are derived, not premises of graph collection.
    The numeral graph laws remain explicit. No Choice is invoked. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialGraphs
  MaterialSemanticValidity MaterialSortDenotation.

Module MaterialSortGraph.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN.
Import MaterialSortDenotation.MaterialSortDenotation.
Module G := MaterialGraphs.MaterialGraphs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).

(** Domain = exactly the sort constructor codes lying in H. *)
Definition domainPredicate {n} (p : Fin 14 -> Fin n) : Bounded.Formula (S n) :=
  Bounded.ex (fsucc (p DR.DG.oslot))
    (Bounded.coupleF v1 (DR.up 2 (p DR.DG.zslot)) v0).
Definition tagF {n} (p : Fin 14 -> Fin n) t :=
  ex (conj (member v0 (fsucc (p DR.DG.oslot)))
    (Z.ordered_pairF (fsucc t) (fsucc (p DR.DG.zslot)) v0)).
Definition domainF {n} (p : Fin 14 -> Fin n) S :=
  all (iffF (member v0 (fsucc S))
    (conj (member v0 (fsucc (p DR.DG.hslot)))
      (tagF (fun i => fsucc (p i)) v0))).

Lemma tag_rename {n m} (p : Fin 14 -> Fin n) t (h : Fin n -> Fin m) :
  rename h (tagF p t) = tagF (fun i => h (p i)) (h t).
Proof. unfold tagF; cbn [rename]; rewrite couple_rename; reflexivity. Qed.
Lemma domain_rename {n m} (p : Fin 14 -> Fin n) S (h : Fin n -> Fin m) :
  rename h (domainF p S) = domainF (fun i => h (p i)) (h S).
Proof. unfold domainF; cbn [rename iffF]; rewrite tag_rename; reflexivity. Qed.
Lemma domain_predicate_embeds n (p : Fin 14 -> Fin n) :
  embed_bounded (domainPredicate p) = tagF (fun i => fsucc (p i)) v0.
Proof. reflexivity. Qed.

Theorem sort_domain_exists n (p : Fin 14 -> Fin n) :
  derives Z.BZC n nil (ex (domainF (fun i => fsucc (p i)) v0)).
Proof.
  pose proof (d_axiom Z.BZC n nil _
    (Z.bzc_zermelo n _ (Z.bz_separation n (p DR.DG.hslot) (domainPredicate p)))) as H.
  unfold bounded_separation in H; rewrite domain_predicate_embeds in H.
  unfold domainF; cbn [rename iffF] in H; rewrite tag_rename in H; exact H.
Qed.

Lemma domain_member n D (p : Fin 14 -> Fin n) S t :
  derives Z.BZC n D (domainF p S) -> derives Z.BZC n D (member t S) ->
  derives Z.BZC n D (conj (member t (p DR.DG.hslot)) (tagF p t)).
Proof.
  intros HD HT; pose proof (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ t HD)) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite tag_rename in HS.
  exact (d_apply _ _ _ _ _ HS HT).
Qed.

Definition sortRelation : Bounded.Formula 16 := DR.sortF (DR.up 2) v1 v0.
Lemma sort_relation n (p : Fin 14 -> Fin n) t v :
  G.relationF sortRelation p t v = sortF p t v.
Proof.
  unfold G.relationF, sortRelation, sortF, DR.sortF.
  rewrite !embed_rename, rename_comp; reflexivity.
Qed.

Theorem sort_relation_total n (p : Fin 14 -> Fin n) S :
  derives Z.BZC n nil (impl (singletonClosedF (p DR.DG.oslot))
    (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (domainF p S) (G.relation_totalF sortRelation p S (p DR.DG.oslot))))).
Proof.
  do 3 apply d_impl; apply d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite domain_rename,
    singleton_closed_rename, graph_total_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HT : derives Th s D (tagF (fun i => fsucc (p i)) v0))
  end.
  { eapply d_and_right, domain_member; [mnth 1 |mhead]. }
  eapply d_exists_elim; [exact HT |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite !G.relation_rename,
    singleton_closed_rename, graph_total_rename, sort_relation.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (sort_certificate_total Z.BZC _
      (fun i => DR.up 2 (p i)) v1 v0)
    |mnth 4] |mnth 3] |mhead] |mhead].
Qed.

Theorem sort_relation_unique n (p : Fin 14 -> Fin n) S :
  derives Z.BZC n nil
    (impl (graphUniqueF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (G.relation_uniqueF sortRelation p S (p DR.DG.oslot))).
Proof.
  apply d_impl; do 3 apply d_all; do 5 apply d_impl.
  cbn [List.map]; unfold shift; rewrite graph_unique_rename, !sort_relation.
  eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (sort_certificate_unique _
      (fun i => DR.up 3 (p i)) v2 v1 v0) |mnth 5] |mnth 1] |mhead].
Qed.

Theorem sort_functional_graph_exists n (p : Fin 14 -> Fin n) S :
  derives Z.BZC n nil (impl (singletonClosedF (p DR.DG.oslot))
    (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (graphUniqueF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
        (impl (domainF p S)
          (ex (conj (G.graphF sortRelation (fun i => fsucc (p i))
            v0 (fsucc S) (fsucc (p DR.DG.oslot)))
            (G.functionF v0 (fsucc S) (fsucc (p DR.DG.oslot))))))))).
Proof.
  do 4 apply d_impl.
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, G.functional_graph_exists |] |].
  - eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, sort_relation_total |mnth 3] |mnth 2] |mhead].
  - eapply d_apply; [apply closed_in_context, sort_relation_unique |mnth 1].
Qed.

Theorem sort_graph_application n (p : Fin 14 -> Fin n) S g t v :
  derives Z.BZC n nil
    (impl (G.graphF sortRelation p g S (p DR.DG.oslot))
      (iffF (Z.applicationF g t v)
        (conj (member t S) (conj (member v (p DR.DG.oslot)) (sortF p t v))))).
Proof.
  rewrite <- sort_relation; apply G.graph_application.
Qed.

(** Neither the domain nor the value graph is a supplied table. Both sets
    are constructed by bounded Separation; graph uniqueness comes from
    the original certificate and numeral-function uniqueness. *)
Theorem sort_domain_and_graph_exist n (p : Fin 14 -> Fin n) :
  derives Z.BZC n nil (impl (singletonClosedF (p DR.DG.oslot))
    (impl (graphTotalF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
      (impl (graphUniqueF (p DR.DG.tripleslot) (p DR.DG.oslot) (p DR.DG.oslot))
        (ex (conj (domainF (fun i => fsucc (p i)) v0)
          (ex (conj (G.graphF sortRelation (fun i => DR.up 2 (p i))
            v0 v1 (DR.up 2 (p DR.DG.oslot)))
            (G.functionF v0 v1 (DR.up 2 (p DR.DG.oslot)))))))))).
Proof.
  do 3 apply d_impl.
  eapply d_exists_elim; [apply closed_in_context, (sort_domain_exists n p) |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite domain_rename,
    G.graph_rename, singleton_closed_rename, graph_total_rename, graph_unique_rename.
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename];
    rewrite domain_rename, G.graph_rename.
  apply d_and; [mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (sort_functional_graph_exists _
      (fun i => fsucc (p i)) v0)
    |mnth 3] |mnth 2] |mnth 1] |mhead].
Qed.

Print Assumptions sort_domain_exists.
Print Assumptions sort_relation_total.
Print Assumptions sort_relation_unique.
Print Assumptions sort_functional_graph_exists.
Print Assumptions sort_graph_application.
Print Assumptions sort_domain_and_graph_exist.
End MaterialSortGraph.
