(** Internal totality of the ORIGINAL bounded iteration certificate.
    The numerical domain is a constructed least singleton closure, not
    native nat induction. Uniqueness is a separate remaining obligation. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedIteration.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialGraphs
  MaterialSortDenotation MaterialNumeralDomain.

Module MaterialIterationTotality.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module ND := MaterialNumeralDomain.MaterialNumeralDomain.
Module SD := MaterialSortDenotation.MaterialSortDenotation.
Module G := MaterialGraphs.MaterialGraphs.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).

Definition iterationClosedF {n} (R O V P z b : Fin n) :=
  embed_bounded (BoundedIteration.iterationClosedF R O V P z b).
Definition valueF {n} (Q O V P z b i y : Fin n) :=
  embed_bounded (BoundedIteration.iterationValueF Q O V P z b i y).
Lemma iteration_closed_rename {n m} (R O V P z b : Fin n) (h : Fin n -> Fin m) :
  rename h (iterationClosedF R O V P z b) =
    iterationClosedF (h R) (h O) (h V) (h P) (h z) (h b).
Proof. reflexivity. Qed.
Lemma value_rename {n m} (Q O V P z b i y : Fin n) (h : Fin n -> Fin m) :
  rename h (valueF Q O V P z b i y) =
    valueF (h Q) (h O) (h V) (h P) (h z) (h b) (h i) (h y).
Proof. reflexivity. Qed.

Lemma value_apply Th n D (Q O V P z b i y R : Fin n) :
  derives Th n D (valueF Q O V P z b i y) ->
  derives Th n D (member R Q) -> derives Th n D (iterationClosedF R O V P z b) ->
  derives Th n D (Z.applicationF R i y).
Proof.
  intros HV HQ HC; exact (d_apply _ _ _ _ _
    (d_apply _ _ _ _ _ (d_specialize _ _ _ _ R HV) HQ) HC).
Qed.
Lemma iteration_closed_step Th n D (R O V P z b i x j y : Fin n) :
  derives Th n D (iterationClosedF R O V P z b) ->
  derives Th n D (member i O) -> derives Th n D (member x V) ->
  derives Th n D (member j O) -> derives Th n D (member y V) ->
  derives Th n D (Z.applicationF R i x) -> derives Th n D (singletonF j i) ->
  derives Th n D (Z.applicationF P x y) -> derives Th n D (Z.applicationF R j y).
Proof.
  intros HC HI HX HJ HY HR HS HP.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ i
    (d_and_right _ _ _ _ _ HC)) HI) as H1.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ x H1) HX) as H2.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ j H2) HJ) as H3.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ y H3) HY) as H4.
  exact (d_apply _ _ _ _ _ H4 (d_and _ _ _ _ _ HR (d_and _ _ _ _ _ HS HP))).
Qed.

Theorem iteration_value_zero Th n (Q O V P z b : Fin n) :
  derives Th n nil (valueF Q O V P z b z b).
Proof. apply d_all, d_impl, d_impl; eapply d_and_left; mhead. Qed.

Theorem iteration_value_successor Th n (Q O V P z b i x j y : Fin n) :
  derives Th n nil (impl (member i O) (impl (member x V)
    (impl (member j O) (impl (member y V) (impl (singletonF j i)
      (impl (Z.applicationF P x y) (impl (valueF Q O V P z b i x)
        (valueF Q O V P z b j y)))))))).
Proof.
  do 7 apply d_impl; apply d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite value_rename.
  eapply iteration_closed_step with (z := fsucc z) (b := fsucc b)
    (i := fsucc i) (x := fsucc x);
    [mhead |mnth 8 |mnth 7 |mnth 6 |mnth 5 | |mnth 4 |mnth 3].
  eapply value_apply; [mnth 2 |mnth 1 |mhead].
Qed.

Definition totalAtF {n} (Q O V P z b i : Fin n) :=
  conj (member i O) (ex (conj (member v0 (fsucc V))
    (valueF (fsucc Q) (fsucc O) (fsucc V) (fsucc P)
      (fsucc z) (fsucc b) (fsucc i) v0))).
Lemma total_at_rename {n m} (Q O V P z b i : Fin n) (h : Fin n -> Fin m) :
  rename h (totalAtF Q O V P z b i) =
    totalAtF (h Q) (h O) (h V) (h P) (h z) (h b) (h i).
Proof. reflexivity. Qed.

Theorem total_at_successor n (H QH Q O V P z b i j : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (SD.graphTotalF P V V) (impl (member j H) (impl (singletonF j i)
      (impl (totalAtF Q O V P z b i) (totalAtF Q O V P z b j))))))).
Proof.
  do 6 apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HJ : derives Th s D (member j O))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (ND.numeral_successor n H QH z O i j)
      |mnth 5] |mnth 4] |mhead] |mnth 2] |mnth 1]. }
  eapply cut; [exact HJ |].
  apply d_and; [mhead |].
  eapply d_exists_elim; [mnth 1 |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite value_rename, SD.graph_total_rename.
  eapply d_exists_elim; [eapply SD.graph_total_apply; [mnth 5 |mhead] |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite value_rename.
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite value_rename.
  apply d_and; [mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (iteration_value_successor Z.BZC _
        (up2 Q) (up2 O) (up2 V) (up2 P) (up2 z) (up2 b) (up2 i) v1 (up2 j) v0)
      |mnth 3] |mnth 1] |mnth 2] |mhead] |mnth 4] |mhead] |mnth 1].
Qed.

Print Assumptions iteration_value_zero.
Print Assumptions iteration_value_successor.
Print Assumptions total_at_successor.

(** Same parameter order as BoundedRecursion.recursion_parameters. *)
Definition parameters {n} (O V P z b Q : Fin n) : Fin 6 -> Fin n :=
  fin_match O (fin_match V (fin_match P (fin_match z (fin_match b
    (fin_match Q (fun i : Fin 0 => match i with end)))))).
Definition totalPredicate : Bounded.Formula 7 :=
  Bounded.conj (Bounded.member v0 v1)
    (Bounded.ex v2 (BoundedIteration.iterationValueF v7 v2 v3 v4 v5 v6 v1 v0)).
Lemma total_predicate n (Q O V P z b i : Fin n) :
  ND.unaryF totalPredicate (parameters O V P z b Q) i = totalAtF Q O V P z b i.
Proof. reflexivity. Qed.
Lemma value_relation n (Q O V P z b i y : Fin n) :
  G.relationF BoundedIteration.carrier_iteration_certificate
    (parameters O V P z b Q) i y = valueF Q O V P z b i y.
Proof. reflexivity. Qed.

Theorem total_predicate_closed n (H QH Q O V P z b : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (SD.graphTotalF P V V)
      (ND.predicateClosedF totalPredicate (parameters O V P z b Q) H)))).
Proof.
  do 3 apply d_impl; apply d_all, d_impl, d_impl, d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply;
      [apply closed_in_context, (total_at_successor _ (up2 H) (up2 QH)
        (up2 Q) (up2 O) (up2 V) (up2 P) (up2 z) (up2 b) v1 v0)
      |mnth 6] |mnth 5] |mnth 4] |mnth 1] |mhead] |mnth 2].
Qed.

Theorem iteration_total_at n (H QH Q O V P z b : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (member z H) (impl (member b V) (impl (SD.graphTotalF P V V)
      (ND.predicateOnF totalPredicate (parameters O V P z b Q) O)))))).
Proof.
  do 5 apply d_impl.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (ND.numeral_bounded_induction 6 n totalPredicate
      (parameters O V P z b Q) H QH z O)
    |mnth 4] |mnth 3] |mnth 2] |] |].
  - rewrite total_predicate; apply d_and.
    + eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (ND.numeral_zero n H QH z O)
        |mnth 4] |mnth 3] |mnth 2].
    + apply (d_exists _ _ _ _ b); unfold instantiate; cbn [rename]; rewrite value_rename.
      apply d_and; [mnth 1 |apply closed_in_context, iteration_value_zero].
  - eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, total_predicate_closed |mnth 4] |mnth 3] |mhead].
Qed.

(** No recursive-totality hypothesis: it is derived by bounded induction
    from totality of the supplied ONE-STEP function. Q will be the powerset
    of O x V in the actual recursion graph; totality alone needs no law on Q. *)
Theorem iteration_relation_total n (H QH Q O V P z b : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (member z H) (impl (member b V) (impl (SD.graphTotalF P V V)
      (G.relation_totalF BoundedIteration.carrier_iteration_certificate
        (parameters O V P z b Q) O V)))))).
Proof.
  do 5 apply d_impl.
  eapply cut.
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (iteration_total_at n H QH Q O V P z b)
      |mnth 4] |mnth 3] |mnth 2] |mnth 1] |mhead].
  - apply d_all, d_impl; cbn [List.map]; unfold shift.
    lazymatch goal with |- derives ?Th ?s ?D _ =>
      assert (HP : derives Th s D (ND.predicateOnF totalPredicate
        (parameters (fsucc O) (fsucc V) (fsucc P) (fsucc z) (fsucc b) (fsucc Q))
        (fsucc O))) by mnth 1
    end.
    pose proof (d_specialize _ _ _ _ v0 HP) as HI.
    eapply d_and_right, d_apply; [exact HI |mhead].
Qed.

Theorem iteration_graph_total n (H QH Q O V P z b g : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (member z H) (impl (member b V) (impl (SD.graphTotalF P V V)
      (impl (G.graphF BoundedIteration.carrier_iteration_certificate
        (parameters O V P z b Q) g O V) (SD.graphTotalF g O V))))))).
Proof.
  do 6 apply d_impl.
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, G.graph_total |mhead] |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (iteration_relation_total n H QH Q O V P z b)
    |mnth 5] |mnth 4] |mnth 3] |mnth 2] |mnth 1].
Qed.

Print Assumptions iteration_total_at.
Print Assumptions iteration_relation_total.
Print Assumptions iteration_graph_total.
End MaterialIterationTotality.
