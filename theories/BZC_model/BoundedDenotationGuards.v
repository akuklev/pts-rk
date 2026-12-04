(** Complete bounded semantic guards used by the denotation operator.
    Ranks and selected coding witnesses are quantified inside the formulas;
    only the already certified actual model data are parameters. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy CodeHierarchyBounds HierarchyBounds
  SuppliedHierarchy CardinalClassification CountableDichotomy GlobalCodeChoice
  GlobalOperations BoundedFormulas BoundedFormulaTransport BoundedApplication
  BoundedCodeArithmetic BoundedUniverses BoundedDecoder BoundedDecodedSelection.
From PTSrkBZCModel Require Import BoundedSemanticOperations BoundedDenotationRanks
  BoundedDenotationLeaves BoundedSyntax BoundedClosure BoundedWeakening
  BoundedTypingRules BoundedWellFormed BoundedDenotationFamily.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationGuards.
Module BO := BoundedSemanticOperations.BoundedSemanticOperations.
Module DR := BoundedDenotationRanks.BoundedDenotationRanks.
Module DL := BoundedDenotationLeaves.BoundedDenotationLeaves.
Module BS := BoundedSyntax.BoundedSyntax.
Module TR := BoundedTypingRules.BoundedTypingRules.
Module WF := BoundedWellFormed.BoundedWellFormed.
Module BF := BoundedDenotationFamily.BoundedDenotationFamily.
Module BC := BoundedClosure.BoundedClosure.
Module BW := BoundedWeakening.BoundedWeakening.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Abbreviation v8 := (fsucc v7).
Local Abbreviation v9 := (fsucc v8).
Local Abbreviation v10 := (fsucc v9).
Local Abbreviation v11 := (fsucc v10).
Local Abbreviation v12 := (fsucc v11).
Local Abbreviation v13 := (fsucc v12).

(** The fourteen data slots are fixed throughout every branch. *)
Definition hslot : Fin 14 := v0.
Definition oslot : Fin 14 := v1.
Definition poslot : Fin 14 := v2.
Definition phslot : Fin 14 := v3.
Definition zslot : Fin 14 := v4.
Definition twoslot : Fin 14 := v5.
Definition dslot : Fin 14 := v6.
Definition uslot : Fin 14 := v7.
Definition fslot : Fin 14 := v8.
Definition sslot : Fin 14 := v9.
Definition xslot : Fin 14 := v10.
Definition tripleslot : Fin 14 := v11.
Definition tailslot : Fin 14 := v12.
Definition lookupslot : Fin 14 := v13.
Definition parameters H s : Fin 14 -> Ens :=
  fin_match H (fin_match omega_codes (fin_match (Power omega_codes)
    (fin_match (Power H) (fin_match Vide (fin_match (numeral 2)
      (fin_match (bounded_decoder H) (fin_match bounded_universe_graph
        (fin_match (global_graph_bound H) (fin_match (decoded_witness_graph H s)
          (fin_match (Prod omega_codes (global_graph_bound H))
            (fin_match numeral_tripling_graph (fin_match (BS.tail_graph H)
              (fin_match (Power (Prod omega_codes H))
                (fun i : Fin 0 => match i with end)))))))))))))).
Definition model_parameters {q} H s (r : Fin q -> Ens) (p : Fin 14 -> Fin q) :=
  forall i, r (p i) = parameters H s i.

Definition uniformF {q} (p : Fin 14 -> Fin q) a b A :=
  rename_formula (fin_match A (fin_match b (fin_match a (fin_match (p hslot)
    (fin_match (p dslot) (fin_match (p uslot) (fin_match (p oslot)
      (fin_match (p poslot) (fin_match (p fslot)
        (fun i : Fin 0 => match i with end)))))))))) DR.uniform_family_formula.
Definition bundleF {q} (p : Fin 14 -> Fin q) A b c f :=
  rename_formula (fin_match (p hslot) (fin_match (p dslot) (fin_match A
    (fin_match b (fin_match (p fslot) (fin_match (p phslot) (fin_match (p sslot)
      (fin_match (p xslot) (fin_match c (fin_match f
        (fun i : Fin 0 => match i with end))))))))))) BO.bundle_certificate.
Definition productF {q} (p : Fin 14 -> Fin q) a b A v :=
  conj (uniformF p a b A)
    (ex (p fslot) (bundleF (fun i => fsucc (p i)) (fsucc A) (fsucc b) (fsucc v) v0)).
Definition lambda_valueF {q} (p : Fin 14 -> Fin q) A b body v :=
  rename_formula (fin_match (p hslot) (fin_match (p dslot) (fin_match A
    (fin_match b (fin_match (p fslot) (fin_match (p phslot) (fin_match (p sslot)
      (fin_match (p xslot) (fin_match body (fin_match v
        (fun i : Fin 0 => match i with end))))))))))) BO.lambda_certificate.
Definition lambdaF {q} (p : Fin 14 -> Fin q) a b A body v :=
  conj (uniformF p a b A) (conj (member body (p fslot))
    (conj (DR.family_valuesF (p hslot) A body (p hslot))
      (lambda_valueF p A b body v))).
Definition application_valueF {q} (p : Fin 14 -> Fin q) A b f x v :=
  rename_formula (fin_match (p hslot) (fin_match (p dslot) (fin_match A
    (fin_match b (fin_match (p fslot) (fin_match (p phslot) (fin_match (p sslot)
      (fin_match (p xslot) (fin_match f (fin_match x (fin_match v
        (fun i : Fin 0 => match i with end)))))))))))) BO.application_certificate.
Definition applicationF {q} (p : Fin 14 -> Fin q) a b A f x v :=
  conj (uniformF p a b A) (application_valueF p A b f x v).

Definition bounded_family H a b A := IN b (global_graph_bound H) /\
  exists m n, IN a (U m) /\ EQ A (decode a) /\
    forall x, IN x (decode a) -> IN (apply_set b x) (U n).

Lemma uniform_instance {q} H s (r : Fin q -> Ens) p a b A :
  model_parameters H s r p ->
  (holds (uniformF p a b A) r <->
    holds DR.uniform_family_formula (DR.uniform_env H (r a) (r b) (r A))).
Proof.
  intro EP; unfold uniformF; rewrite holds_rename; apply holds_extensional; intro i.
  do 9 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; apply EQ_refl |]); dependent elimination i.
Qed.
Lemma bundle_instance {q} H s (r : Fin q -> Ens) p a b A c f :
  model_parameters H s r p -> EQ (r A) (decode a) ->
  (holds (bundleF p A b c f) r <->
    holds BO.bundle_certificate (BO.bundle_env H s a (r b) (r c) (r f))).
Proof.
  intros EP EA; unfold bundleF; rewrite holds_rename; apply holds_extensional; intro i.
  do 10 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; first [exact EA |apply EQ_refl] |]);
    dependent elimination i.
Qed.
Lemma lambda_value_instance {q} H s (r : Fin q -> Ens) p a b A body v :
  model_parameters H s r p -> EQ (r A) (decode a) ->
  (holds (lambda_valueF p A b body v) r <->
    holds BO.lambda_certificate (BO.bundle_env H s a (r b) (r body) (r v))).
Proof.
  intros EP EA; unfold lambda_valueF; rewrite holds_rename; apply holds_extensional; intro i.
  do 10 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; first [exact EA |apply EQ_refl] |]);
    dependent elimination i.
Qed.
Lemma application_value_instance {q} H s (r : Fin q -> Ens) p a b A f x v :
  model_parameters H s r p -> EQ (r A) (decode a) ->
  (holds (application_valueF p A b f x v) r <->
    holds BO.application_certificate (BO.operation_env H s a (r b) (r f) (r x) (r v))).
Proof.
  intros EP EA; unfold application_valueF; rewrite holds_rename; apply holds_extensional; intro i.
  do 11 (dependent elimination i as [fzero |fsucc i];
    [cbn [fin_match eq_rect]; try rewrite EP; first [exact EA |apply EQ_refl] |]);
    dependent elimination i.
Qed.

Section Correctness.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem uniform_formula_correct {q} (r : Fin q -> Ens) p a b A :
  model_parameters H s r p ->
  (holds (uniformF p a b A) r <-> bounded_family H (r a) (r b) (r A)).
Proof.
  intro EP; rewrite (uniform_instance H s r p a b A EP).
  exact (DR.uniform_family_formula_correct W H HW HO HH (r a) (r b) (r A)).
Qed.

Hypothesis HS : selects_global_witnesses H s.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.

Theorem product_formula_correct {q} (r : Fin q -> Ens) p a b A v :
  model_parameters H s r p ->
  (holds (productF p a b A v) r <->
    bounded_family H (r a) (r b) (r A) /\
    EQ (r v) (semantic_product H s (r a) (apply_set (r b)))).
Proof.
  intro EP; unfold productF; cbn [holds]; rewrite (uniform_formula_correct r p a b A EP).
  assert (EPar : forall f, model_parameters H s (fin_match f r) (fun i => fsucc (p i))).
  { intros f i; exact (EP i). }
  assert (EF : r (p fslot) = global_graph_bound H) by exact (EP fslot).
  rewrite EF; split.
  - intros [HF [f [Hf HB]]]; split; [exact HF |].
    destruct HF as [Hb [m [n [Ha [EA HBnd]]]]].
    apply (proj1 (bundle_instance H s (fin_match f r) (fun i => fsucc (p i))
      (r a) (fsucc b) (fsucc A) (fsucc v) v0 (EPar f) EA)) in HB.
    exact (proj1 (proj1 (BO.semantic_bundle_formula_correct W H s HW HO HH HS
      classical_logic comparison gap choice m n (r a) (r b) (r v) f Ha Hb HBnd) HB)).
  - intros [HF Ev]; split; [exact HF |]; destruct HF as [Hb [m [n [Ha [EA HBnd]]]]].
    assert (HP : IN (semantic_function_set (r a) (apply_set (r b))) (decoded_code_sources H)).
    { exact (decoded_product_source W H classical_logic comparison gap choice m n
        (r a) (apply_set (r b)) HW HO HH Ha HBnd). }
    exists (semantic_bijection H s (r a) (apply_set (r b))); split.
    + exact (proj1 (proj2 (BO.selected_pair W H s HW HO HH HS _ HP))).
    + apply (proj2 (bundle_instance H s _ _ (r a) (fsucc b) (fsucc A) (fsucc v) v0
        (EPar _) EA)).
      apply (proj2 (BO.semantic_bundle_formula_correct W H s HW HO HH HS classical_logic
        comparison gap choice m n (r a) (r b) (r v) _ Ha Hb HBnd)); split; [exact Ev |apply EQ_refl].
Qed.

Theorem lambda_formula_correct {q} (r : Fin q -> Ens) p a b A body v :
  model_parameters H s r p ->
  (holds (lambdaF p a b A body v) r <->
    bounded_family H (r a) (r b) (r A) /\ IN (r body) (global_graph_bound H) /\
    (forall x, IN x (r A) -> IN (apply_set (r body) x) H) /\
    EQ (r v) (semantic_lambda H s (r a) (apply_set (r b)) (apply_set (r body)))).
Proof.
  intro EP; unfold lambdaF; cbn [holds]; rewrite (uniform_formula_correct r p a b A EP).
  assert (EH : r (p hslot) = H) by exact (EP hslot).
  assert (EF : r (p fslot) = global_graph_bound H) by exact (EP fslot).
  rewrite EF.
  assert (EV : IN (r body) (global_graph_bound H) ->
    (holds (DR.family_valuesF (p hslot) A body (p hslot)) r <->
      forall x, IN x (r A) -> IN (apply_set (r body) x) H)).
  { intro Hb; pose proof (DR.family_values_formula_correct r (p hslot) A body (p hslot)) as E.
    rewrite EH in E; apply E; exact Hb. }
  split.
  - intros [HF [Hb [HV HC]]]; split; [exact HF |]; split; [exact Hb |].
    pose proof (proj1 (EV Hb) HV) as HV'; split; [exact HV' |].
    destruct HF as [HB [m [n [Ha [EA HBnd]]]]].
    apply (proj1 (lambda_value_instance H s r p (r a) b A body v EP EA)) in HC.
    assert (HBdy : forall x, IN x (decode (r a)) -> IN (apply_set (r body) x) H).
    { intros x Hx; apply HV'; eapply IN_sound_right; [apply EQ_sym; exact EA |exact Hx]. }
    exact (proj1 (BO.semantic_lambda_formula_correct W H s HW HO HH HS classical_logic
      comparison gap choice m n (r a) (r b) (r body) (r v) Ha HB HBnd Hb HBdy) HC).
  - intros [HF [Hb [HV HE]]]; split; [exact HF |]; split; [exact Hb |].
    split; [apply (proj2 (EV Hb)); exact HV |].
    destruct HF as [HB [m [n [Ha [EA HBnd]]]]].
    apply (proj2 (lambda_value_instance H s r p (r a) b A body v EP EA)).
    assert (HBdy : forall x, IN x (decode (r a)) -> IN (apply_set (r body) x) H).
    { intros x Hx; apply HV; eapply IN_sound_right; [apply EQ_sym; exact EA |exact Hx]. }
    exact (proj2 (BO.semantic_lambda_formula_correct W H s HW HO HH HS classical_logic
      comparison gap choice m n (r a) (r b) (r body) (r v) Ha HB HBnd Hb HBdy) HE).
Qed.

Theorem application_formula_correct {q} (r : Fin q -> Ens) p a b A f x v :
  model_parameters H s r p ->
  (holds (applicationF p a b A f x v) r <->
    bounded_family H (r a) (r b) (r A) /\
    EQ (r v) (semantic_application H s (r a) (apply_set (r b)) (r f) (r x))).
Proof.
  intro EP; unfold applicationF; cbn [holds]; rewrite (uniform_formula_correct r p a b A EP).
  split.
  - intros [HF HC]; split; [exact HF |]; destruct HF as [Hb [m [n [Ha [EA HBnd]]]]].
    apply (proj1 (application_value_instance H s r p (r a) b A f x v EP EA)) in HC.
    exact (proj1 (BO.semantic_application_formula_correct W H s HW HO HH HS classical_logic
      comparison gap choice m n (r a) (r b) (r f) (r x) (r v) Ha Hb HBnd) HC).
  - intros [HF HE]; split; [exact HF |]; destruct HF as [Hb [m [n [Ha [EA HBnd]]]]].
    apply (proj2 (application_value_instance H s r p (r a) b A f x v EP EA)).
    exact (proj2 (BO.semantic_application_formula_correct W H s HW HO HH HS classical_logic
      comparison gap choice m n (r a) (r b) (r f) (r x) (r v) Ha Hb HBnd) HE).
Qed.
End Correctness.

Print Assumptions uniform_formula_correct.
Print Assumptions product_formula_correct.
Print Assumptions lambda_formula_correct.
Print Assumptions application_formula_correct.
End BoundedDenotationGuards.
