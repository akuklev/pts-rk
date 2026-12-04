(** Bounded relation graphs in the ORIGINAL material BZC calculus.
    All predicates are syntactic bounded formulas; no Ens agreement theorem,
    native relation table, Replacement or hierarchy premise is used. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport BoundedProducts BoundedBijections.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialCartesian.

Module MaterialGraphs.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialCartesian.MaterialCartesian.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).

(** p has output, input, then parameters. f interprets only its parameter
    variables, allowing the same predicate under all material binders. *)
Definition relationF {k n} (p : Bounded.Formula (S (S k)))
    (f : Fin k -> Fin n) (x y : Fin n) : Formula n :=
  rename (fin_match y (fin_match x f)) (embed_bounded p).

Lemma relation_rename {k n m} p (f : Fin k -> Fin n) x y (h : Fin n -> Fin m) :
  rename h (relationF p f x y) = relationF p (fun i => h (f i)) (h x) (h y).
Proof.
  unfold relationF; rewrite rename_comp; apply rename_ext; intro i;
    dependent elimination i as [fzero |fsucc j]; [reflexivity |].
  dependent elimination j; reflexivity.
Qed.

Definition relation_edgeF {k n} p (f : Fin k -> Fin n) (X Y e : Fin n) :=
  ex (conj (member v0 (fsucc X))
    (ex (conj (member v0 (fsucc (fsucc Y)))
      (conj (Z.ordered_pairF (fsucc (fsucc e)) v1 v0)
        (relationF p (fun i => fsucc (fsucc (f i))) v1 v0))))).

Definition graph_predicate {k n} p (f : Fin k -> Fin n) (X Y : Fin n)
    : Bounded.Formula (S n) :=
  Bounded.ex (fsucc X) (Bounded.ex (fsucc (fsucc Y))
    (Bounded.conj (Bounded.coupleF v2 v1 v0)
      (rename_formula
        (fin_match v0 (fin_match v1 (fun i => fsucc (fsucc (fsucc (f i)))))) p))).

Definition graphF {k n} p (f : Fin k -> Fin n) (g X Y : Fin n) :=
  all (iffF (member v0 (fsucc g))
    (relation_edgeF p (fun i => fsucc (f i)) (fsucc X) (fsucc Y) v0)).

Definition separated_graphF {k n} p (f : Fin k -> Fin n) (g C X Y : Fin n) :=
  all (iffF (member v0 (fsucc g))
    (conj (member v0 (fsucc C))
      (relation_edgeF p (fun i => fsucc (f i)) (fsucc X) (fsucc Y) v0))).

Lemma edge_rename {k n m} p (f : Fin k -> Fin n) X Y e (h : Fin n -> Fin m) :
  rename h (relation_edgeF p f X Y e) =
    relation_edgeF p (fun i => h (f i)) (h X) (h Y) (h e).
Proof.
  unfold relation_edgeF; cbn [rename]; rewrite relation_rename; reflexivity.
Qed.
Lemma graph_rename {k n m} p (f : Fin k -> Fin n) g X Y (h : Fin n -> Fin m) :
  rename h (graphF p f g X Y) = graphF p (fun i => h (f i)) (h g) (h X) (h Y).
Proof. unfold graphF; cbn [rename iffF]; rewrite edge_rename; reflexivity. Qed.
Lemma separated_graph_rename {k n m} p (f : Fin k -> Fin n) g C X Y (h : Fin n -> Fin m) :
  rename h (separated_graphF p f g C X Y) =
    separated_graphF p (fun i => h (f i)) (h g) (h C) (h X) (h Y).
Proof. unfold separated_graphF; cbn [rename iffF]; rewrite edge_rename; reflexivity. Qed.

Lemma graph_exists_rename {k n m} p (f : Fin k -> Fin n) X Y (h : Fin n -> Fin m) :
  rename h (ex (graphF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))) =
    ex (graphF p (fun i => fsucc (h (f i))) v0 (fsucc (h X)) (fsucc (h Y))).
Proof. cbn [rename]; rewrite graph_rename; reflexivity. Qed.

Lemma graph_predicate_embeds {k n} p (f : Fin k -> Fin n) X Y :
  embed_bounded (graph_predicate p f X Y) =
    relation_edgeF p (fun i => fsucc (f i)) (fsucc X) (fsucc Y) v0.
Proof.
  unfold graph_predicate, relation_edgeF; cbn [embed_bounded];
    rewrite embed_rename; reflexivity.
Qed.

Theorem separated_graph_exists k n p (f : Fin k -> Fin n) (C X Y : Fin n) :
  derives Z.BZC n nil
    (ex (separated_graphF p (fun i => fsucc (f i))
      v0 (fsucc C) (fsucc X) (fsucc Y))).
Proof.
  pose proof (d_axiom Z.BZC n nil _
    (Z.bzc_zermelo n _ (Z.bz_separation n C (graph_predicate p f X Y)))) as H.
  unfold bounded_separation in H; rewrite graph_predicate_embeds in H.
  unfold separated_graphF; cbn [rename iffF] in H.
  rewrite edge_rename in H; exact H.
Qed.

Theorem edge_in_cartesian k n p (f : Fin k -> Fin n) (C X Y e : Fin n) :
  derives Z.BZC n nil (impl (cartesianF C X Y)
    (impl (relation_edgeF p f X Y e) (member e C))).
Proof.
  apply d_impl, d_impl.
  assert (HE : derives Z.BZC n
    (relation_edgeF p f X Y e :: cartesianF C X Y :: nil)
    (relation_edgeF p f X Y e)) by mget.
  eapply d_exists_elim; [exact HE |].
  eapply d_exists_elim; [mhead |].
  eapply cartesian_intro with (x := v1) (y := v0); mget.
Qed.

Theorem separated_graph_correct k n p (f : Fin k -> Fin n) (g C X Y : Fin n) :
  derives Z.BZC n nil (impl (cartesianF C X Y)
    (impl (separated_graphF p f g C X Y) (graphF p f g X Y))).
Proof.
  apply d_impl, d_impl, d_all, d_and; apply d_impl.
  all: cbn [List.map]; unfold shift; rewrite separated_graph_rename.
  - lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HS : derives T s G
        (separated_graphF p (fun i => fsucc (f i))
          (fsucc g) (fsucc C) (fsucc X) (fsucc Y))) by mget
    end.
    pose proof (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ v0 HS)) as HM.
    unfold instantiate in HM; cbn [rename iffF] in HM; rewrite edge_rename in HM.
    eapply d_and_right, d_apply; [exact HM |mget].
  - lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HS : derives T s G
        (separated_graphF p (fun i => fsucc (f i))
          (fsucc g) (fsucc C) (fsucc X) (fsucc Y))) by mget
    end.
    pose proof (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ v0 HS)) as HM.
    unfold instantiate in HM; cbn [rename iffF] in HM; rewrite edge_rename in HM.
    eapply d_apply; [exact HM |apply d_and; [|mget]].
    eapply d_apply; [|mget]; eapply d_apply;
      [apply closed_in_context, edge_in_cartesian |mget].
Qed.

Theorem graph_exists k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives Z.BZC n nil
    (ex (graphF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))).
Proof.
  eapply d_exists_elim; [apply cartesian_exists |].
  eapply d_exists_elim.
  - apply closed_in_context, (separated_graph_exists _ _ p
      (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y)).
  - unfold shift; rewrite !graph_exists_rename.
    apply (d_exists _ _ _ _ v0).
    unfold instantiate; rewrite graph_rename.
    eapply d_apply; [|mget]; eapply d_apply;
      [apply closed_in_context, separated_graph_correct |mget].
Qed.

Lemma relation_input_transport k n G p (f : Fin k -> Fin n) (x x' y : Fin n) :
  derives Z.BZC n G (equal x x') -> derives Z.BZC n G (relationF p f x y) ->
  derives Z.BZC n G (relationF p f x' y).
Proof.
  intros E H; pose proof (d_equality Z.BZC n G
    (relationF p (fun i => fsucc (f i)) v0 (fsucc y)) x x' E) as HT.
  unfold instantiate in HT; rewrite !relation_rename in HT; exact (HT H).
Qed.
Lemma relation_output_transport k n G p (f : Fin k -> Fin n) (x y y' : Fin n) :
  derives Z.BZC n G (equal y y') -> derives Z.BZC n G (relationF p f x y) ->
  derives Z.BZC n G (relationF p f x y').
Proof.
  intros E H; pose proof (d_equality Z.BZC n G
    (relationF p (fun i => fsucc (f i)) (fsucc x) v0) y y' E) as HT.
  unfold instantiate in HT; rewrite !relation_rename in HT; exact (HT H).
Qed.

Lemma graph_member k n G p (f : Fin k -> Fin n) (g X Y e : Fin n) :
  derives Z.BZC n G (graphF p f g X Y) -> derives Z.BZC n G (member e g) ->
  derives Z.BZC n G (relation_edgeF p f X Y e).
Proof.
  intros HG HE; pose proof (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ e HG)) as HT.
  unfold instantiate in HT; cbn [rename iffF] in HT; rewrite edge_rename in HT.
  exact (d_apply _ _ _ _ _ HT HE).
Qed.
Lemma graph_intro k n G p (f : Fin k -> Fin n) (g X Y e x y : Fin n) :
  derives Z.BZC n G (graphF p f g X Y) ->
  derives Z.BZC n G (Z.ordered_pairF e x y) ->
  derives Z.BZC n G (member x X) -> derives Z.BZC n G (member y Y) ->
  derives Z.BZC n G (relationF p f x y) -> derives Z.BZC n G (member e g).
Proof.
  intros HG HO HX HY HP.
  pose proof (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ e HG)) as HT.
  unfold instantiate in HT; cbn [rename iffF] in HT; rewrite edge_rename in HT.
  eapply d_apply; [exact HT |].
  apply (d_exists _ _ _ _ x); unfold instantiate; cbn [rename].
  rewrite relation_rename; apply d_and; [exact HX |].
  apply (d_exists _ _ _ _ y); unfold instantiate; cbn [rename].
  rewrite relation_rename; apply d_and; [exact HY |apply d_and; assumption].
Qed.

Theorem graph_application k n p (f : Fin k -> Fin n) (g X Y x y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (iffF (Z.applicationF g x y)
      (conj (member x X) (conj (member y Y) (relationF p f x y))))).
Proof.
  apply d_impl, d_and; apply d_impl.
  - assert (HA : derives Z.BZC n
      (Z.applicationF g x y :: graphF p f g X Y :: nil) (Z.applicationF g x y)) by mget.
    eapply d_exists_elim; [exact HA |].
    cbn [List.map]; unfold shift; rewrite graph_rename.
    lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (HE : derives T s G
        (relation_edgeF p (fun i => fsucc (f i)) (fsucc X) (fsucc Y) v0)) by
        (eapply graph_member; mget)
    end.
    eapply d_exists_elim; [exact HE |].
    eapply d_exists_elim; [mhead |].
    lazymatch goal with |- derives ?T ?s ?G _ =>
      assert (EQ : derives T s G
        (conj (equal (fsucc (fsucc (fsucc x))) v1)
          (equal (fsucc (fsucc (fsucc y))) v0))) by
        (eapply d_apply;
          [eapply d_apply;
            [eapply d_apply;
              [apply closed_in_context, (ordered_pair_injective _ v2 v2
                (fsucc (fsucc (fsucc x))) v1 (fsucc (fsucc (fsucc y))) v0) |mget] |mget]
            |apply d_reflexivity])
    end.
    apply d_and.
    + eapply member_element_transport with (x := v1);
        [apply equality_symmetric; exact (d_and_left _ _ _ _ _ EQ) |mget].
    + apply d_and.
      * eapply member_element_transport with (x := v0);
          [apply equality_symmetric; exact (d_and_right _ _ _ _ _ EQ) |mget].
      * unfold shift; rewrite !relation_rename.
        eapply relation_input_transport with (x := v1);
          [apply equality_symmetric; exact (d_and_left _ _ _ _ _ EQ) |].
        eapply relation_output_transport with (y := v0);
          [apply equality_symmetric; exact (d_and_right _ _ _ _ _ EQ) |mget].
  - eapply d_exists_elim; [apply closed_in_context, (ordered_pair_exists n x y) |].
    cbn [List.map]; unfold shift; rewrite graph_rename.
    apply (d_exists _ _ _ _ v0); cbn [instantiate rename]; apply d_and; [|mget].
    eapply graph_intro with (x := fsucc x) (y := fsucc y);
      first [mget |rewrite <- (relation_rename p f x y (@fsucc n)); mget].
Qed.

Definition relation_totalF {k n} p (f : Fin k -> Fin n) (X Y : Fin n) :=
  all (impl (member v0 (fsucc X))
    (ex (conj (member v0 (fsucc (fsucc Y)))
      (relationF p (fun i => fsucc (fsucc (f i))) v1 v0)))).
Definition relation_uniqueF {k n} p (f : Fin k -> Fin n) (X Y : Fin n) :=
  all (all (all
    (impl (member v2 (fsucc (fsucc (fsucc X))))
      (impl (member v1 (fsucc (fsucc (fsucc Y))))
        (impl (member v0 (fsucc (fsucc (fsucc Y))))
          (impl (relationF p (fun i => fsucc (fsucc (fsucc (f i)))) v2 v1)
            (impl (relationF p (fun i => fsucc (fsucc (fsucc (f i)))) v2 v0)
              (equal v1 v0)))))))).

Lemma total_rename {k n m} p (f : Fin k -> Fin n) X Y (h : Fin n -> Fin m) :
  rename h (relation_totalF p f X Y) = relation_totalF p (fun i => h (f i)) (h X) (h Y).
Proof. unfold relation_totalF; cbn [rename]; rewrite relation_rename; reflexivity. Qed.
Lemma unique_rename {k n m} p (f : Fin k -> Fin n) X Y (h : Fin n -> Fin m) :
  rename h (relation_uniqueF p f X Y) = relation_uniqueF p (fun i => h (f i)) (h X) (h Y).
Proof. unfold relation_uniqueF; cbn [rename]; rewrite !relation_rename; reflexivity. Qed.

Lemma relation_total_apply k n G p (f : Fin k -> Fin n) (X Y x : Fin n) :
  derives Z.BZC n G (relation_totalF p f X Y) -> derives Z.BZC n G (member x X) ->
  derives Z.BZC n G (ex (conj (member v0 (fsucc Y))
    (relationF p (fun i => fsucc (f i)) (fsucc x) v0))).
Proof.
  intros HT HX; pose proof (d_specialize _ _ _ _ x HT) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite relation_rename in HS.
  exact (d_apply _ _ _ _ _ HS HX).
Qed.
Lemma relation_unique_apply k n G p (f : Fin k -> Fin n) (X Y x y z : Fin n) :
  derives Z.BZC n G (relation_uniqueF p f X Y) ->
  derives Z.BZC n G (member x X) -> derives Z.BZC n G (member y Y) ->
  derives Z.BZC n G (member z Y) -> derives Z.BZC n G (relationF p f x y) ->
  derives Z.BZC n G (relationF p f x z) -> derives Z.BZC n G (equal y z).
Proof.
  intros HU HX HY HZ HP HQ.
  pose proof (d_specialize _ _ _ _ z
    (d_specialize _ _ _ _ y (d_specialize _ _ _ _ x HU))) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite !relation_rename in HS.
  exact (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ (d_apply _ _ _ _ _
    (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ HS HX) HY) HZ) HP) HQ).
Qed.

Lemma graph_application_intro k n G p (f : Fin k -> Fin n) (g X Y x y : Fin n) :
  derives Z.BZC n G (graphF p f g X Y) ->
  derives Z.BZC n G (member x X) -> derives Z.BZC n G (member y Y) ->
  derives Z.BZC n G (relationF p f x y) -> derives Z.BZC n G (Z.applicationF g x y).
Proof.
  intros HG HX HY HP; eapply d_apply.
  - eapply d_and_right, d_apply; [apply closed_in_context, graph_application |exact HG].
  - apply d_and; [exact HX |apply d_and; assumption].
Qed.
Lemma graph_application_elim k n G p (f : Fin k -> Fin n) (g X Y x y : Fin n) :
  derives Z.BZC n G (graphF p f g X Y) -> derives Z.BZC n G (Z.applicationF g x y) ->
  derives Z.BZC n G (conj (member x X) (conj (member y Y) (relationF p f x y))).
Proof.
  intros HG HA; eapply d_apply; [|exact HA].
  eapply d_and_left, d_apply; [apply closed_in_context, graph_application |exact HG].
Qed.

Theorem graph_no_junk k n p (f : Fin k -> Fin n) (g X Y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (embed_bounded (BoundedBijections.graphF X Y g))).
Proof.
  apply d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite graph_rename.
  lazymatch goal with |- derives ?T ?s ?G _ =>
    assert (HE : derives T s G
      (relation_edgeF p (fun i => fsucc (f i)) (fsucc X) (fsucc Y) v0)) by
      (eapply graph_member; mget)
  end.
  eapply d_exists_elim; [exact HE |].
  eapply d_exists_elim; [mhead |].
  apply (d_exists _ _ _ _ v1); cbn [instantiate rename]; apply d_and; [mget |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate rename]; apply d_and; mget.
Qed.

Theorem graph_total k n p (f : Fin k -> Fin n) (g X Y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (impl (relation_totalF p f X Y) (embed_bounded (BoundedProducts.totalF X Y g)))).
Proof.
  apply d_impl, d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite graph_rename, total_rename.
  lazymatch goal with |- derives ?T ?s ?G _ =>
    assert (HE : derives T s G (ex (conj (member v0 (fsucc (fsucc Y)))
      (relationF p (fun i => fsucc (fsucc (f i))) v1 v0)))) by
      (eapply relation_total_apply; mget)
  end.
  eapply d_exists_elim; [exact HE |].
  cbn [List.map]; unfold shift; rewrite graph_rename.
  apply (d_exists _ _ _ _ v0); cbn [instantiate rename]; apply d_and; [mget |].
  eapply graph_application_intro; mget.
Qed.

Theorem graph_unique k n p (f : Fin k -> Fin n) (g X Y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (impl (relation_uniqueF p f X Y) (embed_bounded (BoundedProducts.uniqueF X Y g)))).
Proof.
  apply d_impl, d_impl, d_all, d_impl, d_all, d_impl, d_all, d_impl, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite !graph_rename, !unique_rename.
  lazymatch goal with |- derives ?T ?s ?G _ =>
    assert (HP : derives T s G (conj (member v2 (fsucc (fsucc (fsucc X))))
      (conj (member v1 (fsucc (fsucc (fsucc Y))))
        (relationF p (fun i => fsucc (fsucc (fsucc (f i)))) v2 v1)))) by
      (eapply graph_application_elim; mget);
    assert (HQ : derives T s G (conj (member v2 (fsucc (fsucc (fsucc X))))
      (conj (member v0 (fsucc (fsucc (fsucc Y))))
        (relationF p (fun i => fsucc (fsucc (fsucc (f i)))) v2 v0)))) by
      (eapply graph_application_elim; mget)
  end.
  eapply relation_unique_apply;
    first [mget |mproject HP |mproject HQ].
Qed.

Definition functionF {n} (g X Y : Fin n) :=
  conj (embed_bounded (BoundedBijections.graphF X Y g))
    (conj (embed_bounded (BoundedProducts.totalF X Y g))
      (embed_bounded (BoundedProducts.uniqueF X Y g))).

Theorem graph_function_laws k n p (f : Fin k -> Fin n) (g X Y : Fin n) :
  derives Z.BZC n nil (impl (graphF p f g X Y)
    (impl (relation_totalF p f X Y) (impl (relation_uniqueF p f X Y) (functionF g X Y)))).
Proof.
  apply d_impl, d_impl, d_impl, d_and.
  - eapply d_apply; [apply closed_in_context, graph_no_junk |mget].
  - apply d_and.
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, graph_total |mget] |mget].
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, graph_unique |mget] |mget].
Qed.

Lemma function_exists_rename {k n m} p (f : Fin k -> Fin n) X Y (h : Fin n -> Fin m) :
  rename h (ex (conj (graphF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))
    (functionF v0 (fsucc X) (fsucc Y)))) =
  ex (conj (graphF p (fun i => fsucc (h (f i))) v0 (fsucc (h X)) (fsucc (h Y)))
    (functionF v0 (fsucc (h X)) (fsucc (h Y)))).
Proof. cbn [rename]; rewrite graph_rename; reflexivity. Qed.

Theorem functional_graph_exists k n p (f : Fin k -> Fin n) (X Y : Fin n) :
  derives Z.BZC n nil (impl (relation_totalF p f X Y)
    (impl (relation_uniqueF p f X Y)
      (ex (conj (graphF p (fun i => fsucc (f i)) v0 (fsucc X) (fsucc Y))
        (functionF v0 (fsucc X) (fsucc Y)))))).
Proof.
  apply d_impl, d_impl.
  eapply d_exists_elim; [apply closed_in_context, graph_exists |].
  cbn [List.map]; unfold shift; rewrite function_exists_rename, total_rename, unique_rename.
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite graph_rename.
  apply d_and; [mget |].
  eapply d_apply;
    [eapply d_apply;
      [eapply d_apply; [apply closed_in_context, graph_function_laws |mget] |mget] |mget].
Qed.

Print Assumptions graph_predicate_embeds.
Print Assumptions separated_graph_exists.
Print Assumptions separated_graph_correct.
Print Assumptions graph_exists.
Print Assumptions graph_application.
Print Assumptions graph_no_junk.
Print Assumptions graph_total.
Print Assumptions graph_unique.
Print Assumptions graph_function_laws.
Print Assumptions functional_graph_exists.
End MaterialGraphs.
