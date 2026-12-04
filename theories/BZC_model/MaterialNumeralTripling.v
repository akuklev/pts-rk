(** Construct the ORIGINAL triple-successor and bounded-recursion graphs
    internally. Recursive totality is proved, not a supplied graph law.
    Recursive uniqueness and the ambient-envelope bridge remain separate. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedCodeArithmetic BoundedIteration.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialCartesian
  MaterialGraphs MaterialNumeralDomain MaterialIterationTotality MaterialSortDenotation.

Module MaterialNumeralTripling.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module G := MaterialGraphs.MaterialGraphs.
Module ND := MaterialNumeralDomain.MaterialNumeralDomain.
Module IT := MaterialIterationTotality.MaterialIterationTotality.
Module SD := MaterialSortDenotation.MaterialSortDenotation.
Module C := MaterialCartesian.MaterialCartesian.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).
Local Definition up3 {n} (i : Fin n) := fsucc (up2 i).
Local Definition up4 {n} (i : Fin n) := fsucc (up3 i).

Definition parameters {n} (O : Fin n) : Fin 1 -> Fin n :=
  fin_match O (fun i : Fin 0 => match i with end).
Definition tripleF {n} (O x y : Fin n) :=
  G.relationF BoundedCodeArithmetic.triple_successor_certificate (parameters O) x y.
Lemma triple_rename {n m} (O x y : Fin n) (h : Fin n -> Fin m) :
  rename h (tripleF O x y) = tripleF (h O) (h x) (h y).
Proof. reflexivity. Qed.
Lemma triple_shape {n} (O x y : Fin n) :
  tripleF O x y = ex (conj (member v0 (fsucc O))
    (conj (singletonF v0 (fsucc x))
      (ex (conj (member v0 (up2 O))
        (conj (singletonF v0 v1) (singletonF (up2 y) v0)))))).
Proof. reflexivity. Qed.

Theorem triple_total n (O x : Fin n) :
  derives Z.BZC n nil (impl (SD.singletonClosedF O) (impl (member x O)
    (ex (conj (member v0 (fsucc O)) (tripleF (fsucc O) (fsucc x) v0))))).
Proof.
  do 2 apply d_impl.
  eapply d_exists_elim; [eapply SD.singleton_closed_apply; [mnth 1 |mhead] |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite triple_rename, SD.singleton_closed_rename.
  eapply d_exists_elim; [eapply SD.singleton_closed_apply; [mnth 2 |mhead] |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite triple_rename, SD.singleton_closed_rename.
  eapply d_exists_elim; [eapply SD.singleton_closed_apply; [mnth 3 |mhead] |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite triple_rename.
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite triple_rename.
  apply d_and; [mhead |rewrite triple_shape].
  apply (d_exists _ _ _ _ v2); cbn [instantiate rename]; apply d_and; [mnth 2 |].
  apply d_and; [mnth 2 |].
  apply (d_exists _ _ _ _ v1); cbn [instantiate rename]; apply d_and; [mnth 1 |].
  apply d_and; [mnth 1 |mhead].
Qed.

Theorem triple_unique n (O x y w : Fin n) :
  derives Z.BZC n nil (impl (tripleF O x y) (impl (tripleF O x w) (equal y w))).
Proof.
  do 2 apply d_impl.
  eapply d_exists_elim; [rewrite triple_shape; mnth 1 |].
  eapply d_exists_elim; [mhead |].
  cbn [List.map]; unfold shift; rewrite triple_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HT : derives Th s D (tripleF (up2 O) (up2 x) (up2 w))) by mnth 2
  end.
  rewrite triple_shape in HT; eapply d_exists_elim; [exact HT |].
  eapply d_exists_elim; [mhead |].
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (E1 : derives Th s D (equal v3 v1))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (singleton_unique _ v3 v1 (up4 x)) |mnth 3] |mnth 1]. }
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (E2 : derives Th s D (equal v2 v0))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (singleton_unique _ v2 v0 v1) |] |mhead].
    eapply SD.singleton_argument_transport; [exact E1 |mnth 2]. }
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (singleton_unique _ (up4 y) (up4 w) v0) |] |mhead].
  eapply SD.singleton_argument_transport; [exact E2 |mnth 2].
Qed.

Theorem triple_function_exists n (O : Fin n) :
  derives Z.BZC n nil (impl (SD.singletonClosedF O)
    (ex (conj (G.graphF BoundedCodeArithmetic.triple_successor_certificate
      (parameters (fsucc O)) v0 (fsucc O) (fsucc O))
      (G.functionF v0 (fsucc O) (fsucc O))))).
Proof.
  apply d_impl.
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (G.functional_graph_exists 1 n
      BoundedCodeArithmetic.triple_successor_certificate (parameters O) O O) |] |].
  - apply d_all, d_impl.
    eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (triple_total _ (fsucc O) v0) |mnth 1] |mhead].
  - do 3 apply d_all; do 5 apply d_impl.
    eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (triple_unique _ (up3 O) v2 v1 v0) |mnth 1] |mhead].
Qed.

(** With an empty seed these are precisely the operations defining the
    original numeral_tripling_graph. Existence uses only a supplied bounded
    singleton domain, not GCH, Choice, Replacement, or recursive totality. *)
Definition triplingDataF {n} (O z P C Q g : Fin n) :=
  conj (G.graphF BoundedCodeArithmetic.triple_successor_certificate (parameters O) P O O)
    (conj (G.functionF P O O) (conj (C.cartesianF C O O)
      (conj (Z.powerF Q C)
        (conj (G.graphF BoundedIteration.carrier_iteration_certificate
          (IT.parameters O O P z z Q) g O O) (SD.graphTotalF g O O))))).
Lemma tripling_data_rename {n m} (O z P C Q g : Fin n) (h : Fin n -> Fin m) :
  rename h (triplingDataF O z P C Q g) =
    triplingDataF (h O) (h z) (h P) (h C) (h Q) (h g).
Proof. reflexivity. Qed.
Definition triplingExistsF {n} (O z : Fin n) :=
  ex (ex (ex (ex (triplingDataF (up4 O) (up4 z) v3 v2 v1 v0)))).
Lemma tripling_exists_rename {n m} (O z : Fin n) (h : Fin n -> Fin m) :
  rename h (triplingExistsF O z) = triplingExistsF (h O) (h z).
Proof. reflexivity. Qed.

Theorem tripling_data_exists n (H QH z O : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF QH H) (impl (ND.numeralsF H QH z O)
    (impl (member z H) (impl (SD.singletonClosedF H)
      (ex (ex (ex (ex (triplingDataF (up4 O) (up4 z) v3 v2 v1 v0))))))))).
Proof.
  do 4 apply d_impl.
  eapply d_exists_elim.
  - eapply d_apply; [apply closed_in_context, (triple_function_exists n O) |].
    eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (ND.numeral_singleton_closed n H QH z O)
      |mnth 3] |mnth 2] |mhead].
  - eapply d_exists_elim; [apply closed_in_context, (C.cartesian_exists _ (fsucc O) (fsucc O)) |].
    eapply d_exists_elim; [apply closed_in_context, (C.power_exists _ v0) |].
    eapply d_exists_elim.
    + apply closed_in_context, (G.graph_exists 6 _ BoundedIteration.carrier_iteration_certificate
        (IT.parameters (up3 O) (up3 O) v2 (up3 z) (up3 z) v0) (up3 O) (up3 O)).
    + cbn [List.map]; unfold shift; cbn [rename]; rewrite tripling_data_rename.
      apply (d_exists _ _ _ _ v3); unfold instantiate; cbn [rename]; rewrite tripling_data_rename.
      apply (d_exists _ _ _ _ v2); unfold instantiate; cbn [rename]; rewrite tripling_data_rename.
      apply (d_exists _ _ _ _ v1); unfold instantiate; cbn [rename]; rewrite tripling_data_rename.
      apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite tripling_data_rename.
      repeat apply d_and; try mget.
      eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [eapply d_apply;
          [apply closed_in_context, (IT.iteration_graph_total _ (up4 H) (up4 QH)
            v1 (up4 O) (up4 O) v3 (up4 z) (up4 z) v0)
          |mnth 7] |mnth 6] |mnth 5] |] |mnth 3] |mhead].
      eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (ND.numeral_zero _ (up4 H) (up4 QH) (up4 z) (up4 O))
        |mnth 7] |mnth 6] |mnth 5].
Qed.

Theorem bounded_tripling_exists n (H z : Fin n) :
  derives Z.BZC n nil (impl (member z H) (impl (SD.singletonClosedF H)
    (ex (conj (Z.powerF v0 (fsucc H))
      (ex (conj (ND.numeralsF (up2 H) v1 (up2 z) v0)
        (triplingExistsF v0 (up2 z)))))))).
Proof.
  do 2 apply d_impl.
  eapply d_exists_elim; [apply closed_in_context, (C.power_exists n H) |].
  eapply d_exists_elim; [apply closed_in_context,
    (ND.numeral_domain_exists _ (fsucc H) v0 (fsucc z)) |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite ND.numerals_rename, tripling_exists_rename.
  apply (d_exists _ _ _ _ v1); unfold instantiate; cbn [rename];
    rewrite ND.numerals_rename, tripling_exists_rename.
  apply d_and; [mnth 1 |].
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename];
    rewrite ND.numerals_rename, tripling_exists_rename.
  apply d_and; [mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (tripling_data_exists _ (up2 H) v1 (up2 z) v0)
    |mnth 1] |mhead] |mnth 3] |mnth 2].
Qed.

Print Assumptions triple_total.
Print Assumptions triple_unique.
Print Assumptions triple_function_exists.
Print Assumptions tripling_data_exists.
Print Assumptions bounded_tripling_exists.
End MaterialNumeralTripling.
