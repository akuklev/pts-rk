(** Formula-defined selection of actual denotation families. Both the
    candidate fibers and the selected set graph use bounded formulas.
    Agreement with original denotation is native Ens, not material soundness. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy CodeHierarchyBounds HierarchyBounds
  SuppliedHierarchy BoundedModelData CardinalClassification CountableDichotomy
  GlobalCodeChoice GlobalOperations Denotation InterpretedContexts RuleRealization
  ModelSoundness BoundedFormulas BoundedFormulaTransport BoundedChoice
  BoundedFormulaSelection.
From PTSrkBZCModel Require Import GraphDenotation DenotationCoding
  BoundedDenotationRules BoundedDenotation BoundedDenotationInterface.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationChoice.
Module DI := BoundedDenotationInterface.BoundedDenotationInterface.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Module BD := BoundedDenotation.BoundedDenotation.
Module GD := GraphDenotation.GraphDenotation.
Module DC := DenotationCoding.DenotationCoding.
Import DR.DG.
Local Abbreviation up := BoundedDenotationRules.BoundedDenotationRules.up.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).

(** Free fields: output y, binder value x, child term, parent valuation,
    child context, child scope, then the fourteen actual model parameters.
    The extended valuation is constructed INSIDE the formula. *)
Definition family_formula : Formula 20 := ex (up 6 hslot)
  (conj (coupleF v0 v2 v4)
    (DI.denotationF (fun i => up 7 i) v6 v5 v0 v3 v1)).
Definition family_parameters H s n G rho t : Fin 18 -> Ens :=
  fin_match t (fin_match rho (fin_match G (fin_match n (parameters H s)))).
Definition family_env H s n G rho t x y :=
  fin_match y (fin_match x (family_parameters H s n G rho t)).

Section FormulaCorrectness.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem family_formula_graph n G rho t x y :
  IN n H -> IN G H -> IN rho H -> IN t H -> IN x H -> IN y H ->
  (holds family_formula (family_env H s n G rho t x y) <->
    IN (BF.node n G (Couple x rho) t y) (DR.relation H s)).
Proof.
  intros Hn HG Hr Ht Hx Hy; unfold family_formula; cbn [holds].
  setoid_rewrite couple_correct; cbv [family_env family_parameters up hslot fin_match eq_rect].
  assert (ED : forall r, IN r H ->
    holds (DI.denotationF (fun i => up 7 i) v6 v5 v0 v3 v1)
      (fin_match r (family_env H s n G rho t x y)) <->
    IN (BF.node n G r t y) (DR.relation H s)).
  { intros r Hr'; exact (DI.denotation_formula_correct W H HW HO HH s
      (fin_match r (family_env H s n G rho t x y)) (fun i => up 7 i)
      v6 v5 v0 v3 v1 (fun i => eq_refl) Hn HG Hr' Ht Hy). }
  split.
  - intros (r & Hr' & Er & HD).
    apply (proj1 (ED r Hr')) in HD; eapply IN_sound_left;
      [apply BF.node_valuation_extensional; exact Er |exact HD].
  - intro HD; exists (Couple x rho); split; [apply (DC.pair_bound W H HW HH); assumption |].
    split; [apply EQ_refl |].
    apply (proj2 (ED (Couple x rho) (DC.pair_bound W H HW HH x rho Hx Hr))); exact HD.
Qed.
End FormulaCorrectness.

Section NativeChoice.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.
Hypothesis HS : selects_global_witnesses H s.

Theorem original_family_formula_correct n (G : Ctx nat (S n)) (rho : Fin n -> Ens) t T x y :
  @wf nat RankSorts (S n) G -> @typ nat RankSorts (S n) G t T ->
  valid_valuation H s G (fin_match x rho) -> IN y H ->
  (formula_relation family_formula
    (family_parameters H s (numeral (S n)) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t)) x y <->
    Denotation.denotes H s (S n) G (fin_match x rho) t y).
Proof.
  intros WG HT HV Hy.
  pose proof (GD.original_valuation_bound W H s HW HO HH classical_logic comparison gap choice HS
    (S n) G (fin_match x rho) WG HV) as Hr.
  unfold formula_relation; change (holds family_formula
    (family_env H s (numeral (S n)) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) x y) <->
    Denotation.denotes H s (S n) G (fin_match x rho) t y).
  rewrite (family_formula_graph W H s HW HO HH _ _ _ _ _ _
    (DC.numeral_bound W H HO HH (S n)) (DC.context_code_bound W H HW HO HH G)
    (DC.valuation_code_bound W H HW HO HH rho (fun i => Hr (fsucc i)))
    (DC.term_code_bound W H HW HO HH t) (Hr fzero) Hy).
  exact (BD.original_relation_correct W H s HW HO HH classical_logic comparison gap choice HS
    (S n) G (fin_match x rho) t T y WG HT HV).
Qed.

(** This is the actual bounded selection graph, not graph of an arbitrary
    metatheoretically chosen function. A subset selector is the only choice
    parameter; its candidate predicate is the explicit family_formula. *)
Definition denotation_selection H' s' n G rho t X Y c :=
  formula_selection_graph family_formula (family_parameters H' s' n G rho t) X Y c.

Theorem selected_denotation_family n (G : Ctx nat (S n)) (rho : Fin n -> Ens) t T X Y c :
  @wf nat RankSorts (S n) G -> @typ nat RankSorts (S n) G t T ->
  (forall x, IN x X -> valid_valuation H s G (fin_match x rho)) -> INC Y H ->
  subset_choice Y c ->
  (forall x, IN x X -> exists y, IN y Y /\ Denotation.denotes H s (S n) G (fin_match x rho) t y) ->
  let g := denotation_selection H s (numeral (S n)) (DC.context_code G)
    (DC.valuation_code rho) (DC.term_code t) X Y c in
  IN g (dependent_product X (fun _ => Y)) /\
    forall x, IN x X -> Denotation.denotes H s (S n) G (fin_match x rho) t (apply_set g x).
Proof.
  intros WG HT HV HY HC HP; cbn zeta; unfold denotation_selection.
  set (r := family_parameters H s (numeral (S n)) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t)).
  assert (HF : forall x, IN x X -> exists y, IN y Y /\ formula_relation family_formula r x y).
  { intros x Hx; destruct (HP x Hx) as [y [Hy DD]]; exists y; split; [exact Hy |].
    apply (original_family_formula_correct n G rho t T x y WG HT (HV x Hx) (HY y Hy)); exact DD. }
  pose proof (formula_selection_graph_typed family_formula r X Y c HC HF) as HG.
  split; [exact HG |]; intros x Hx.
  apply (original_family_formula_correct n G rho t T x _ WG HT (HV x Hx)
    (HY _ (apply_set_typed X (fun _ => Y) _ x HG Hx))).
  pose proof (selected_formula_member family_formula r Y c x HC (HF x Hx)) as [_ HX].
  apply (proj2 (formula_relation_extensional family_formula r x x _ _ (EQ_refl x)
    (formula_selection_graph_value family_formula r X Y c x HC HF Hx))); exact HX.
Qed.

Theorem bounded_denotation_family_choice n (G : Ctx nat (S n)) (rho : Fin n -> Ens) t T X Y :
  @wf nat RankSorts (S n) G -> @typ nat RankSorts (S n) G t T ->
  (forall x, IN x X -> valid_valuation H s G (fin_match x rho)) -> INC Y H ->
  (forall x, IN x X -> exists y, IN y Y /\ Denotation.denotes H s (S n) G (fin_match x rho) t y) ->
  exists c, subset_choice Y c /\
    let g := denotation_selection H s (numeral (S n)) (DC.context_code G)
      (DC.valuation_code rho) (DC.term_code t) X Y c in
    IN g (dependent_product X (fun _ => Y)) /\
      forall x, IN x X -> Denotation.denotes H s (S n) G (fin_match x rho) t (apply_set g x).
Proof.
  intros WG HT HV HY HP; destruct (subset_choice_from_family_choice choice Y) as [c HC].
  exists c; split; [exact HC |]; apply (selected_denotation_family n G rho t T X Y c); assumption.
Qed.

Theorem product_realization_from_formula_choice n (G : Ctx nat n) rho A B a m k :
  @wf nat RankSorts (S n) (G & A) -> @typ nat RankSorts (S n) (G & A) B (𝓤 k) ->
  valid_valuation H s G rho -> Denotation.denotes H s n G rho A a -> IN a (U m) ->
  (forall x, IN x (decode a) -> exists b, IN b (U k) /\
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) B b) ->
  realizes H s G rho (Π A B) (𝓤 (Nat.max (S m) k)).
Proof.
  intros WG TB HV DA Ha HB.
  assert (HV' : forall x, IN x (decode a) -> valid_valuation H s (G & A) (fin_match x rho)).
  { intros x Hx; eapply valid_valuation_extend; eassumption. }
  assert (HY : INC (U k) H).
  { intros y Hy; apply (omega_subset_envelope W H HO HH), (universe_subset_omega k); exact Hy. }
  destruct (bounded_denotation_family_choice n (G & A) rho B (𝓤 k) (decode a) (U k) WG TB HV' HY HB)
    as (c & _ & Hg & DB).
  eapply (product_realization W H s HW HO HH classical_logic comparison gap choice HS);
    [exact DA |exact DB | |exact Ha |].
  - intros x y E; apply decoding_extensional, apply_set_extensional; [apply EQ_refl |exact E].
  - intros x Hx; exact (apply_set_typed (decode a) (fun _ => U k) _ x Hg Hx).
Qed.

(** Both the type family and body graph use formula-defined selection.
    Membership of any selected body in the selected type follows from the
    already proved native membership theorem, not a new compatibility axiom.
    Translating that theorem internally in material BZC remains necessary. *)
Theorem lambda_realization_from_formula_choice n (G : Ctx nat n) rho A B t a m k :
  @wf nat RankSorts (S n) (G & A) -> @typ nat RankSorts (S n) (G & A) B (𝓤 k) ->
  @typ nat RankSorts (S n) (G & A) t B ->
  valid_valuation H s G rho -> Denotation.denotes H s n G rho A a -> IN a (U m) ->
  (forall x, IN x (decode a) -> exists b, IN b (U k) /\
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) B b) ->
  (forall x, IN x (decode a) -> exists v,
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) t v) ->
  realizes H s G rho (lam A t) (Π A B).
Proof.
  intros WG TB Tt HV DA Ha HB Hbody.
  assert (HV' : forall x, IN x (decode a) -> valid_valuation H s (G & A) (fin_match x rho)).
  { intros x Hx; eapply valid_valuation_extend; eassumption. }
  assert (HY : INC (U k) H).
  { intros y Hy; apply (omega_subset_envelope W H HO HH), (universe_subset_omega k); exact Hy. }
  assert (Hbody' : forall x, IN x (decode a) -> exists v, IN v H /\
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) t v).
  { intros x Hx; destruct (Hbody x Hx) as [v Dv]; exists v; split; [|exact Dv].
    exact (GD.original_value_bound W H s HW HO HH classical_logic comparison gap choice HS
      (S n) (G & A) (fin_match x rho) t B v WG Tt (HV' x Hx) Dv). }
  destruct (bounded_denotation_family_choice n (G & A) rho B (𝓤 k) (decode a) (U k) WG TB HV' HY HB)
    as (c & _ & Hg & DB).
  destruct (bounded_denotation_family_choice n (G & A) rho t B (decode a) H WG Tt HV'
    (fun _ Hx => Hx) Hbody') as (d & _ & Hf & Dt).
  eapply (lambda_realization W H s HW HO HH classical_logic comparison gap choice HS);
    [exact Tt |exact DA |exact DB |exact Dt | | |exact Ha | |].
  - intros x y E; apply decoding_extensional, apply_set_extensional; [apply EQ_refl |exact E].
  - intros x y E; apply apply_set_extensional; [apply EQ_refl |exact E].
  - intros x Hx; exact (apply_set_typed (decode a) (fun _ => U k) _ x Hg Hx).
  - intros x Hx; exact (ModelSoundness.original_membership_sound W H s HW HO HH
      classical_logic comparison gap choice HS (S n) (G & A) (fin_match x rho) t B _ _
      WG Tt (HV' x Hx) (Dt x Hx) (DB x Hx)).
Qed.
End NativeChoice.

Print Assumptions family_formula_graph.
Print Assumptions original_family_formula_correct.
Print Assumptions selected_denotation_family.
Print Assumptions bounded_denotation_family_choice.
Print Assumptions product_realization_from_formula_choice.
Print Assumptions lambda_realization_from_formula_choice.
End BoundedDenotationChoice.
