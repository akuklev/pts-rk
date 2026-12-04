(** Actual bounded sort/variable branches of original denotation. The
    formulas reject wrong syntax tags and preserve the original values.
    No native syntax projection or unexplained lookup table is a parameter.
    Binder/application branches and the complete least closure remain separate. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes HierarchyBounds SuppliedHierarchy BoundedFormulas
  BoundedFormulaTransport BoundedCodeArithmetic GlobalOperations Denotation
  DenotationInversion.
From PTSrkBZCModel Require Import BoundedSyntax DenotationCoding.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationLeaves.
Module BS := BoundedSyntax.BoundedSyntax.
Module DC := DenotationCoding.DenotationCoding.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (fsucc (fsucc fzero)).
Local Abbreviation v3 := (fsucc (fsucc (fsucc fzero))).
Local Abbreviation v4 := (fsucc (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation v5 := (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation v6 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Local Abbreviation v7 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))).
Local Abbreviation v8 := (fsucc v7).
Local Abbreviation v9 := (fsucc v8).

Local Opaque BS.lookup_certificate BS.tail_graph numeral_tripling_graph.
Local Opaque semantic_product semantic_lambda semantic_application.

(** Environment: term code, value, zero tag, tripling graph, omega. *)
Definition sort_certificate : Formula 5 :=
  ex v4 (ex (fsucc v4) (ex (fsucc (fsucc v4))
    (conj (coupleF v3 v5 v2)
      (conj (applicationF v6 v2 v1)
        (conj (singletonF v0 v1) (singletonF v4 v0)))))).
Definition sort_env (t value : Ens) := fin_match t (fin_match value
  (fin_match (numeral 0) (fin_match numeral_tripling_graph
    (fin_match omega_codes (fun i : Fin 0 => match i with end))))).

Theorem sort_leaf_correct {n} (t : Term nat n) value :
  holds sort_certificate (sort_env (DC.term_code t) value) <->
  exists k, t = 𝓤 k /\ EQ value (repr (sort k)).
Proof.
  unfold sort_certificate; cbn [holds].
  setoid_rewrite couple_correct; setoid_rewrite application_correct;
    setoid_rewrite singleton_correct; cbn [sort_env fin_match]. split.
  - intros [index [Hi [p [Hp [q [Hq HC]]]]]].
    destruct HC as [Et [HT [Eq Ev]]].
    destruct (BS.sort_tag_inversion t index Et) as [k [Ek Ei]].
    exists k; split; [exact Ek |].
    assert (HT' : application numeral_tripling_graph (numeral k) p).
    { eapply application_arguments; [apply EQ_refl |exact Ei |apply EQ_refl |exact HT]. }
    apply numeral_tripling_application in HT'.
    change (EQ value (Sing (Sing (numeral (3*k))))).
    eapply EQ_tran; [exact Ev |apply Sing_sound].
    eapply EQ_tran; [exact Eq |apply Sing_sound; exact HT'].
  - intros [k [-> Ev]]. exists (numeral k); split; [apply numeral_in_omega |].
    exists (numeral (3*k)); split; [apply numeral_in_omega |].
    exists (numeral (S (3*k))); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |]. split; [apply numeral_tripling_application, EQ_refl |].
    split; [apply EQ_refl |exact Ev].
Qed.

(** Environment: term code, variable tag, value, valuation, H, tail graph,
    omega, Power(omega x H), zero. The variable index is quantified. *)
Definition variable_slots : Fin 8 -> Fin 10 :=
  fin_match v3 (fin_match v0 (fin_match v4 (fin_match v5 (fin_match v6
    (fin_match v7 (fin_match v8 (fin_match v9 (fun i : Fin 0 => match i with end)))))))).
Definition variable_certificate : Formula 9 :=
  ex v6 (conj (coupleF v1 v2 v0)
    (rename_formula variable_slots BS.lookup_certificate)).
Definition variable_env (H t rho value : Ens) :=
  fin_match t (fin_match (numeral 2) (fin_match value (fin_match rho
    (fin_match H (fin_match (BS.tail_graph H) (fin_match omega_codes
      (fin_match (Power (Prod omega_codes H)) (fin_match (numeral 0)
        (fun i : Fin 0 => match i with end))))))))).

Lemma variable_slots_correct H t rho value index :
  holds (rename_formula variable_slots BS.lookup_certificate)
    (fin_match index (variable_env H t rho value)) <->
  holds BS.lookup_certificate (BS.lookup_env H rho index value).
Proof.
  rewrite holds_rename; apply holds_extensional; intro i.
  repeat (dependent elimination i as [fzero | fsucc i]; [apply EQ_refl |]).
  dependent elimination i.
Qed.

Lemma lookup_index_transport H rho index index' value : EQ index index' ->
  (holds BS.lookup_certificate (BS.lookup_env H rho index value) <->
    holds BS.lookup_certificate (BS.lookup_env H rho index' value)).
Proof.
  intro E; apply holds_extensional; intro i.
  dependent elimination i as [fzero | fsucc i]; [apply EQ_refl |].
  dependent elimination i; [exact E |apply EQ_refl].
Qed.

Section VariableCase.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem variable_leaf_correct {n} (t : Term nat n) (rho : Fin n -> Ens) value :
  (forall i, IN (rho i) H) ->
  (holds variable_certificate (variable_env H (DC.term_code t) (DC.valuation_code rho) value) <->
    exists i, t = var i /\ EQ value (rho i)).
Proof.
  intro HB; unfold variable_certificate; cbn [holds].
  setoid_rewrite couple_correct; setoid_rewrite variable_slots_correct;
    cbn [variable_env fin_match]. split.
  - intros [index [Hi [Et HL]]].
    destruct (BS.variable_tag_inversion t index Et) as [i [Et' Ei]].
    exists i; split; [exact Et' |].
    apply (proj1 (BS.valuation_lookup_formula_correct W H HW HO HH rho i value HB)).
    exact (proj1 (lookup_index_transport H (DC.valuation_code rho) index
      (numeral (DC.fin_index i)) value Ei) HL).
  - intros [i [-> Ev]]. exists (numeral (DC.fin_index i)); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |].
    apply (proj2 (BS.valuation_lookup_formula_correct W H HW HO HH rho i value HB)); exact Ev.
Qed.

Theorem variable_leaf_sound s {n} (G : Ctx nat n) rho t value :
  (forall i, IN (rho i) H) ->
  holds variable_certificate (variable_env H (DC.term_code t) (DC.valuation_code rho) value) ->
  Denotation.denotes H s n G rho t value.
Proof.
  intros HB HC; apply (variable_leaf_correct t rho value HB) in HC as [i [-> E]].
  eapply denotes_equal; [apply denotes_var |apply EQ_sym; exact E].
Qed.

Theorem variable_leaf_agreement s {n} (G : Ctx nat n) rho i value :
  (forall j, IN (rho j) H) ->
  (holds variable_certificate (variable_env H (DC.term_code (var i)) (DC.valuation_code rho) value) <->
    Denotation.denotes H s n G rho (var i) value).
Proof.
  intro HB; split; [apply variable_leaf_sound; exact HB |].
  intro D; apply (variable_leaf_correct (var i) rho value HB).
  exists i; split; [reflexivity |exact (denotes_variable_value H s n G rho i value D)].
Qed.
End VariableCase.

Theorem sort_leaf_sound H s {n} (G : Ctx nat n) rho t value :
  holds sort_certificate (sort_env (DC.term_code t) value) ->
  Denotation.denotes H s n G rho t value.
Proof.
  intro HC; apply sort_leaf_correct in HC as [k [-> E]].
  eapply denotes_equal; [apply denotes_sort |apply EQ_sym; exact E].
Qed.

Lemma original_sort_value H s n (G : Ctx nat n) rho k value :
  Denotation.denotes H s n G rho (𝓤 k) value -> EQ value (repr (sort k)).
Proof.
  intro D; depind D.
  - apply EQ_refl.
  - eapply EQ_tran; [apply EQ_sym; eassumption |exact IHD].
Qed.

Theorem sort_leaf_agreement H s {n} (G : Ctx nat n) rho k value :
  holds sort_certificate (sort_env (@DC.term_code n (𝓤 k)) value) <->
  Denotation.denotes H s n G rho (𝓤 k) value.
Proof.
  split; [apply sort_leaf_sound |]. intro D; apply sort_leaf_correct.
  exists k; split; [reflexivity |exact (original_sort_value H s n G rho k value D)].
Qed.

Print Assumptions sort_leaf_correct.
Print Assumptions variable_leaf_correct.
Print Assumptions sort_leaf_sound.
Print Assumptions variable_leaf_sound.
Print Assumptions sort_leaf_agreement.
Print Assumptions variable_leaf_agreement.
End BoundedDenotationLeaves.
