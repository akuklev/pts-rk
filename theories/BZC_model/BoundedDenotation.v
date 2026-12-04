(** Same-value agreement of the bounded positive least relation with
    ORIGINAL denotation on typed valid inputs. This is a native Ens
    metatheorem, not a derivation of material BZC model soundness. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Inversions Preservation DefEq.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy CodeHierarchyBounds HierarchyBounds
  SuppliedHierarchy BoundedModelData CardinalClassification CountableDichotomy
  GlobalCodeChoice GlobalOperations ProductWitnesses Denotation InterpretedContexts
  ModelSoundness BoundedFormulas.
From PTSrkBZCModel Require Import GraphDenotation DenotationCoding
  BoundedDenotationRules BoundedDenotationSoundness.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotation.
Module DS := BoundedDenotationSoundness.BoundedDenotationSoundness.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Import DR.DG.
Module DC := DenotationCoding.DenotationCoding.
Module GD := GraphDenotation.GraphDenotation.
Module SC := DR.SC.
Module BT := DR.BT.

Section Agreement.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.
Hypothesis HS : selects_global_witnesses H s.

Lemma code_bound k a : IN a (U k) -> IN a H.
Proof. intro Ha; apply (omega_subset_envelope W H HO HH), (universe_subset_omega k); exact Ha. Qed.
Lemma scopes_native n (G : Ctx nat n) (rho : Fin n -> Ens) (t : Term nat n) :
  (forall i, IN (rho i) H) ->
  DR.scoped_inputs H (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t).
Proof.
  intro Hr; split.
  - apply (SC.original_context_formula_correct W H HW HO HH); exists G; apply EQ_refl.
  - split.
    + apply (SC.original_valuation_formula_correct W H HW HO HH); exists rho; split; [exact Hr |apply EQ_refl].
    + apply (SC.original_term_formula_correct W H HW HO HH); exists t; apply EQ_refl.
Qed.

Lemma relation_intro n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) -> IN v H ->
  DR.step_cases H s (DR.relation H s) (numeral n) (DC.context_code G)
    (DC.valuation_code rho) (DC.term_code t) v ->
  IN (DC.judgment_code G rho t v) (DR.relation H s).
Proof.
  intros Hr Hv HC; apply (DR.relation_unfold W H s HW HO HH HS classical_logic comparison gap choice).
  split; [exact (DC.judgment_code_bound W H HW HO HH G rho t v Hr Hv) |].
  exists (numeral n); split; [apply numeral_in_omega |].
  exists (DC.context_code G); split; [exact (DC.context_code_bound W H HW HO HH G) |].
  exists (DC.valuation_code rho); split; [exact (DC.valuation_code_bound W H HW HO HH rho Hr) |].
  exists (DC.term_code t); split; [exact (DC.term_code_bound W H HW HO HH t) |].
  exists v; split; [exact Hv |]; split; [apply EQ_refl |exact HC].
Qed.

Lemma family_complete R n (G : Ctx nat n) rho A B a b :
  (forall x, IN x (decode a) -> IN (apply_set b x) H) ->
  (forall x, IN x (decode a) ->
    IN (DC.judgment_code (G & A) (fin_match x rho) B (apply_set b x)) R) ->
  DR.family H R (decode a) b (numeral (S n)) (DC.context_code (G & A))
    (DC.valuation_code rho) (DC.term_code B).
Proof.
  intros Hb HR x Hx; exists (apply_set b x); split; [apply Hb; exact Hx |].
  split; [apply EQ_refl |exact (HR x Hx)].
Qed.

Lemma product_step_complete R n (G : Ctx nat n) rho A B a b m k v :
  IN a (U m) -> IN b (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set b x) (U k)) ->
  EQ v (semantic_product H s a (apply_set b)) ->
  IN (DC.judgment_code G rho A a) R ->
  (forall x, IN x (decode a) ->
    IN (DC.judgment_code (G & A) (fin_match x rho) B (apply_set b x)) R) ->
  DR.product_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho)
    (DC.term_code (Π A B)) v.
Proof.
  intros Ha Hb Hfamily Ev RA RB.
  exists (DC.term_code A); split; [exact (DC.term_code_bound W H HW HO HH A) |].
  exists (DC.term_code B); split; [exact (DC.term_code_bound W H HW HO HH B) |].
  exists a; split; [exact (code_bound m a Ha) |].
  exists (decode a); split; [exact (envelope_decode W H m a HO HH Ha) |].
  exists b; split; [exact Hb |].
  exists (numeral (S n)); split; [apply numeral_in_omega |].
  exists (DC.context_code (G & A)); split; [exact (DC.context_code_bound W H HW HO HH (G & A)) |].
  split.
  - split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |].
    split; [split; [exact Hb |exists m, k; auto using EQ_refl] |exact Ev].
  - split; [exact RA |apply family_complete; [intros x Hx; apply (code_bound k), Hfamily; exact Hx |exact RB]].
Qed.

Lemma lambda_step_complete R n (G : Ctx nat n) rho A B t a b g m k v :
  @typ nat RankSorts (S n) (G & A) t B ->
  IN a (U m) -> IN b (global_graph_bound H) -> IN g (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set b x) (U k)) ->
  (forall x, IN x (decode a) -> IN (apply_set g x) H) ->
  EQ v (semantic_lambda H s a (apply_set b) (apply_set g)) ->
  IN (DC.judgment_code G rho A a) R ->
  (forall x, IN x (decode a) ->
    IN (DC.judgment_code (G & A) (fin_match x rho) B (apply_set b x)) R) ->
  (forall x, IN x (decode a) ->
    IN (DC.judgment_code (G & A) (fin_match x rho) t (apply_set g x)) R) ->
  DR.lambda_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho)
    (DC.term_code (lam A t)) v.
Proof.
  intros Tt Ha Hb Hg Hfamily Hbody Ev RA RB Rt.
  exists (DC.term_code A); split; [exact (DC.term_code_bound W H HW HO HH A) |].
  exists (DC.term_code t); split; [exact (DC.term_code_bound W H HW HO HH t) |].
  exists (DC.term_code B); split; [exact (DC.term_code_bound W H HW HO HH B) |].
  exists a; split; [exact (code_bound m a Ha) |].
  exists (decode a); split; [exact (envelope_decode W H m a HO HH Ha) |].
  exists b; split; [exact Hb |]; exists g; split; [exact Hg |].
  exists (numeral (S n)); split; [apply numeral_in_omega |].
  exists (DC.context_code (G & A)); split; [exact (DC.context_code_bound W H HW HO HH (G & A)) |].
  split.
  - split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |]; split.
    + apply (BT.original_typing_formula_correct W H HW HO HH); exact Tt.
    + split; [split; [exact Hb |exists m, k; auto using EQ_refl] |].
      split; [exact Hg |]; split; assumption.
  - split; [exact RA |]; split; apply family_complete.
    + intros x Hx; apply (code_bound k), Hfamily; exact Hx.
    + exact RB.
    + exact Hbody.
    + exact Rt.
Qed.

Lemma application_step_complete R n (G : Ctx nat n) rho A B t u a b f x m k v :
  @typ nat RankSorts n G t (Π A B) ->
  IN a (U m) -> IN b (global_graph_bound H) -> IN f H -> IN x H ->
  (forall y, IN y (decode a) -> IN (apply_set b y) (U k)) ->
  EQ v (semantic_application H s a (apply_set b) f x) ->
  IN (DC.judgment_code G rho A a) R ->
  (forall y, IN y (decode a) ->
    IN (DC.judgment_code (G & A) (fin_match y rho) B (apply_set b y)) R) ->
  IN (DC.judgment_code G rho t f) R -> IN (DC.judgment_code G rho u x) R ->
  DR.application_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho)
    (DC.term_code (app t u)) v.
Proof.
  intros Tt Ha Hb Hf Hx Hfamily Ev RA RB Rt Ru.
  exists (DC.term_code t); split; [exact (DC.term_code_bound W H HW HO HH t) |].
  exists (DC.term_code u); split; [exact (DC.term_code_bound W H HW HO HH u) |].
  exists (DC.term_code A); split; [exact (DC.term_code_bound W H HW HO HH A) |].
  exists (DC.term_code B); split; [exact (DC.term_code_bound W H HW HO HH B) |].
  exists (DC.term_code (Π A B)); split; [exact (DC.term_code_bound W H HW HO HH (Π A B)) |].
  exists a; split; [exact (code_bound m a Ha) |].
  exists (decode a); split; [exact (envelope_decode W H m a HO HH Ha) |].
  exists b; split; [exact Hb |]; exists f; split; [exact Hf |]; exists x; split; [exact Hx |].
  exists (numeral (S n)); split; [apply numeral_in_omega |].
  exists (DC.context_code (G & A)); split; [exact (DC.context_code_bound W H HW HO HH (G & A)) |].
  split.
  - split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |]; split.
    + apply (BT.original_typing_formula_correct W H HW HO HH); exact Tt.
    + split; [split; [exact Hb |exists m, k; auto using EQ_refl] |exact Ev].
  - split; [exact RA |]; split.
    + apply family_complete; [intros y Hy; apply (code_bound k), Hfamily; exact Hy |exact RB].
    + split; assumption.
Qed.

Lemma graph_value_bound n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  GD.denotes H s n G rho t v -> IN v H.
Proof.
  intros HG HT HV DD; exact (GD.original_value_bound W H s HW HO HH classical_logic
    comparison gap choice HS n G rho t T v HG HT HV (GD.forget H s n G rho t v DD)).
Qed.

Theorem graph_relation_complete n G rho t v :
  GD.denotes H s n G rho t v ->
  forall T, @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
    IN (DC.judgment_code G rho t v) (DR.relation H s).
Proof.
  intro DD; induction DD as
    [n G rho i |n G rho i |
     n G rho A B a b Hb DA IHDA DB IHDB |
     n G rho A B t a b body Tt Hb Hbody DA IHDA DB IHDB Dt IHDt |
     n G rho A B t u a b f x Tt Hb DA IHDA DB IHDB Df IHDf Du IHDu |
     n G rho t v v' DD IHDD Ev]; intros T HG HT HV;
    pose proof (GD.original_valuation_bound W H s HW HO HH classical_logic comparison gap choice
      HS n G rho HG HV) as Hr.
  - apply relation_intro; [exact Hr |apply (code_bound 0), sort_in_every_universe |].
    split; [apply scopes_native; exact Hr |]; left; apply DL.sort_leaf_correct.
    exists i; split; [reflexivity |apply EQ_refl].
  - apply relation_intro; [exact Hr |apply Hr |].
    split; [apply scopes_native; exact Hr |]; right; left.
    apply (DL.variable_leaf_correct W H HW HO HH); [exact Hr |].
    exists i; split; [reflexivity |apply EQ_refl].
  - destruct (Π_inversion RankSorts A T B HT) as (m & k & l & R & TA & TB & ET).
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    assert (VA : forall x, IN x (decode a) -> valid_valuation H s (G & A) (fin_match x rho)).
    { intros x Hx; eapply valid_valuation_extend; [exact HV |exact (GD.forget H s n G rho A a DA) |exact Hx]. }
    assert (Ha : IN a (U m)).
    { exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        n G rho A m a HG TA HV (GD.forget H s n G rho A a DA)). }
    assert (HF : forall x, IN x (decode a) -> IN (apply_set b x) (U k)).
    { intros x Hx; exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        (S n) (G & A) (fin_match x rho) B k (apply_set b x) HGA TB (VA x Hx)
        (GD.forget H s (S n) (G & A) (fin_match x rho) B (apply_set b x) (DB x Hx))). }
    apply relation_intro; [exact Hr | |].
    + apply (code_bound (product_code_rank m k)).
      exact (proj1 (semantic_product_typed W H s HW HO HH classical_logic comparison gap choice HS
        m k a (apply_set b) Ha HF)).
    + split; [apply scopes_native; exact Hr |]; right; right; left.
      apply (product_step_complete _ n G rho A B a b m k); [exact Ha |exact Hb |exact HF |apply EQ_refl | |].
      * apply IHDA with (T := 𝓤 m); assumption.
      * intros x Hx; apply IHDB with (T := 𝓤 k); try assumption; apply VA; exact Hx.
  - destruct (λ_inversion RankSorts A T t HT) as (m & B0 & TA & Tt0 & ET).
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    destruct (type_is_correct t B Tt HGA) as [k TB].
    assert (VA : forall x, IN x (decode a) -> valid_valuation H s (G & A) (fin_match x rho)).
    { intros x Hx; eapply valid_valuation_extend; [exact HV |exact (GD.forget H s n G rho A a DA) |exact Hx]. }
    assert (Ha : IN a (U m)).
    { exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        n G rho A m a HG TA HV (GD.forget H s n G rho A a DA)). }
    assert (HF : forall x, IN x (decode a) -> IN (apply_set b x) (U k)).
    { intros x Hx; exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        (S n) (G & A) (fin_match x rho) B k (apply_set b x) HGA TB (VA x Hx)
        (GD.forget H s (S n) (G & A) (fin_match x rho) B (apply_set b x) (DB x Hx))). }
    assert (HB : forall x, IN x (decode a) -> IN (apply_set body x) H).
    { intros x Hx; exact (graph_value_bound (S n) (G & A) (fin_match x rho) t B (apply_set body x)
        HGA Tt (VA x Hx) (Dt x Hx)). }
    apply relation_intro; [exact Hr | |].
    + eapply graph_value_bound; [exact HG |exact HT |exact HV |].
      eapply GD.graph_lambda with (B := B); eassumption.
    + split; [apply scopes_native; exact Hr |]; right; right; right; left.
      apply (lambda_step_complete _ n G rho A B t a b body m k);
        [exact Tt |exact Ha |exact Hb |exact Hbody |exact HF |exact HB |apply EQ_refl | | |].
      * apply IHDA with (T := 𝓤 m); assumption.
      * intros x Hx; apply IHDB with (T := 𝓤 k); try assumption; apply VA; exact Hx.
      * intros x Hx; apply IHDt with (T := B); try assumption; apply VA; exact Hx.
  - destruct (type_is_correct t (Π A B) Tt HG) as [q TP].
    destruct (Π_inversion RankSorts A (𝓤 q) B TP) as (m & k & l & R & TA & TB & EP).
    destruct (app_inversion RankSorts t u T HT) as (A0 & B0 & Tt0 & Tu0 & ET).
    assert (EA : A0 =ᵝ A).
    { exact (proj1 (equiv_Π_inversion A0 A B0 B (uniqueness_of_typing G t _ _ Tt0 Tt))). }
    assert (Tu : @typ nat RankSorts n G u A) by (eapply typ_conv; eassumption).
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    assert (VA : forall y, IN y (decode a) -> valid_valuation H s (G & A) (fin_match y rho)).
    { intros y Hy; eapply valid_valuation_extend; [exact HV |exact (GD.forget H s n G rho A a DA) |exact Hy]. }
    assert (Ha : IN a (U m)).
    { exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        n G rho A m a HG TA HV (GD.forget H s n G rho A a DA)). }
    assert (HF : forall y, IN y (decode a) -> IN (apply_set b y) (U k)).
    { intros y Hy; exact (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
        (S n) (G & A) (fin_match y rho) B k (apply_set b y) HGA TB (VA y Hy)
        (GD.forget H s (S n) (G & A) (fin_match y rho) B (apply_set b y) (DB y Hy))). }
    apply relation_intro; [exact Hr | |].
    + eapply graph_value_bound; [exact HG |exact HT |exact HV |].
      eapply GD.graph_application with (A := A) (B := B); eassumption.
    + split; [apply scopes_native; exact Hr |]; right; right; right; right.
      apply (application_step_complete _ n G rho A B t u a b f x m k);
        [exact Tt |exact Ha |exact Hb | | |exact HF |apply EQ_refl | | | |].
      * exact (graph_value_bound n G rho t (Π A B) f HG Tt HV Df).
      * exact (graph_value_bound n G rho u A x HG Tu HV Du).
      * apply IHDA with (T := 𝓤 m); assumption.
      * intros y Hy; apply IHDB with (T := 𝓤 k); try assumption; apply VA; exact Hy.
      * apply IHDf with (T := Π A B); assumption.
      * apply IHDu with (T := A); assumption.
  - eapply IN_sound_left; [apply DS.node_congruent;
      [apply EQ_refl |apply EQ_refl |apply EQ_refl |apply EQ_refl |exact Ev] |].
    apply IHDD with (T := T); assumption.
Qed.

Theorem relation_complete n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  Denotation.denotes H s n G rho t v -> IN (DC.judgment_code G rho t v) (DR.relation H s).
Proof.
  intros HG HT HV DD; apply (graph_relation_complete n G rho t v) with (T := T);
    [|exact HG |exact HT |exact HV].
  exact (GD.original_graph_denotation W H s HW HO HH classical_logic comparison gap choice HS
    n G rho t v DD T HG HT HV).
Qed.

Theorem original_relation_correct n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  (IN (DC.judgment_code G rho t v) (DR.relation H s) <-> Denotation.denotes H s n G rho t v).
Proof.
  intros HG HT HV; split.
  - apply (DS.relation_sound W H s HW HO HH HS classical_logic comparison gap choice).
    exact (GD.original_valuation_bound W H s HW HO HH classical_logic comparison gap choice HS n G rho HG HV).
  - exact (relation_complete n G rho t T v HG HT HV).
Qed.

Theorem original_denotation_formula_correct n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  (holds DR.judgment_formula (DR.judgment_env H s (DC.judgment_code G rho t v)) <->
    Denotation.denotes H s n G rho t v).
Proof.
  intros HG HT HV; rewrite DR.judgment_formula_correct.
  exact (original_relation_correct n G rho t T v HG HT HV).
Qed.

(** Native original soundness, now with bounded-formula denotation witnesses.
    This uses the already proved ambient soundness theorem; it is expressly
    NOT an internal material BZC soundness deduction. *)
Theorem bounded_original_typing_sound n (G : Ctx nat n) t T rho :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  exists v a, holds DR.judgment_formula (DR.judgment_env H s (DC.judgment_code G rho t v)) /\
    holds DR.judgment_formula (DR.judgment_env H s (DC.judgment_code G rho T a)) /\ IN v (decode a).
Proof.
  intros HG HT HV.
  destruct (ModelSoundness.original_typing_sound W H s HW HO HH classical_logic comparison gap choice HS
    n G t T HG HT rho HV) as (v & a & Dt & DT & Hv).
  destruct (type_is_correct t T HT HG) as [k TK]; exists v, a; split.
  - apply (original_denotation_formula_correct n G rho t T v HG HT HV); exact Dt.
  - split; [apply (original_denotation_formula_correct n G rho T (𝓤 k) a HG TK HV); exact DT |exact Hv].
Qed.
End Agreement.

Print Assumptions graph_relation_complete.
Print Assumptions relation_complete.
Print Assumptions original_relation_correct.
Print Assumptions original_denotation_formula_correct.
Print Assumptions bounded_original_typing_sound.
End BoundedDenotation.
