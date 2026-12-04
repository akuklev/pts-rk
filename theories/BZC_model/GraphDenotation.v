(** Local set-graph witnesses for the ORIGINAL denotation. All family
    witnesses range over the single set Power (H x H). Forgetting graphs
    gives original denotation unconditionally; the converse is proved for
    every originally typed term in an original valid valuation, retaining
    its actual value. No new typing rule or semantic correctness hypothesis
    is introduced. First-order coding of syntax and this inductive relation
    is a further obligation; native graph construction here is used only
    for the Ens agreement proof. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Inversions Preservation DefEq.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy HierarchyBounds SuppliedHierarchy
  CardinalClassification CountableDichotomy GlobalCodeChoice GlobalOperations
  Denotation InterpretedContexts ModelSoundness.
Import CodeUniverses.CodeUniverses.

Module GraphDenotation.

Definition locally_extensional A f :=
  forall x y, IN x A -> IN y A -> EQ x y -> EQ (f x) (f y).

Lemma local_graph_beta A f x :
  locally_extensional A f -> IN x A -> application (graph A f) x (f x).
Proof.
  intros Ef Hx; destruct (IN_EXType A x Hx) as [i E].
  unfold application, graph, IN; exists i.
  eapply EQ_tran; [apply Couple_sound_left; exact E |].
  apply Couple_sound_right, Ef; [exact Hx |apply index_member |exact E].
Qed.

Lemma local_graph_value A f x y :
  locally_extensional A f -> application (graph A f) x y ->
  IN x A /\ EQ y (f x).
Proof.
  intros Ef [i E].
  pose proof (Couple_inj_left _ _ _ _ E) as Ex.
  pose proof (Couple_inj_right _ _ _ _ E) as Ey.
  assert (Hx : IN x A).
  { eapply IN_sound_left; [apply EQ_sym; exact Ex |apply index_member]. }
  split; [exact Hx |]. eapply EQ_tran; [exact Ey |].
  apply EQ_sym, Ef; [exact Hx |apply index_member |exact Ex].
Qed.

Theorem local_graph_evaluation A f x : locally_extensional A f -> IN x A ->
  EQ (apply_set (graph A f) x) (f x).
Proof.
  intros Ef Hx; apply apply_set_value.
  - apply local_graph_beta; assumption.
  - intros y Hy; exact (proj2 (local_graph_value A f x y Ef Hy)).
Qed.

Lemma local_graph_bound H A f : INC A H ->
  (forall x, IN x A -> IN (f x) H) -> IN (graph A f) (global_graph_bound H).
Proof.
  intros HA Hf; apply INC_IN_Power; intros e [i E].
  eapply IN_sound_left; [apply EQ_sym; exact E |].
  apply Couple_IN_Prod; [apply HA |apply Hf]; apply index_member.
Qed.

Lemma applied_graph_extensional g : family_extensional (apply_set g).
Proof. intros x y E; apply apply_set_extensional; [apply EQ_refl |exact E]. Qed.
Lemma decoded_graph_extensional g : family_extensional (fun x => decode (apply_set g x)).
Proof. intros x y E; apply decoding_extensional, applied_graph_extensional; exact E. Qed.

Section Relation.
Variables H s : Ens.

Inductive denotes : forall n, Ctx nat n -> (Fin n -> Ens) -> Term nat n -> Ens -> Prop :=
| graph_sort n (G : Ctx nat n) rho i :
    denotes n G rho (𝓤 i) (repr (sort i))
| graph_var n (G : Ctx nat n) rho i :
    denotes n G rho (var i) (rho i)
| graph_product n (G : Ctx nat n) rho A B a b :
    IN b (global_graph_bound H) -> denotes n G rho A a ->
    (forall x, IN x (decode a) ->
      denotes (S n) (G & A) (fin_match x rho) B (apply_set b x)) ->
    denotes n G rho (Π A B) (semantic_product H s a (apply_set b))
| graph_lambda n (G : Ctx nat n) rho A B t a b body :
    @typ nat RankSorts (S n) (G & A) t B ->
    IN b (global_graph_bound H) -> IN body (global_graph_bound H) ->
    denotes n G rho A a ->
    (forall x, IN x (decode a) ->
      denotes (S n) (G & A) (fin_match x rho) B (apply_set b x)) ->
    (forall x, IN x (decode a) ->
      denotes (S n) (G & A) (fin_match x rho) t (apply_set body x)) ->
    denotes n G rho (lam A t) (semantic_lambda H s a (apply_set b) (apply_set body))
| graph_application n (G : Ctx nat n) rho A B t u a b f x :
    @typ nat RankSorts n G t (Π A B) -> IN b (global_graph_bound H) ->
    denotes n G rho A a ->
    (forall y, IN y (decode a) ->
      denotes (S n) (G & A) (fin_match y rho) B (apply_set b y)) ->
    denotes n G rho t f -> denotes n G rho u x ->
    denotes n G rho (app t u) (semantic_application H s a (apply_set b) f x)
| graph_equal n (G : Ctx nat n) rho t v v' :
    denotes n G rho t v -> EQ v v' -> denotes n G rho t v'.

Theorem forget n G rho t v : denotes n G rho t v -> Denotation.denotes H s n G rho t v.
Proof.
  intro D; induction D.
  - apply denotes_sort.
  - apply denotes_var.
  - apply denotes_product; auto using decoded_graph_extensional.
  - eapply denotes_lambda; eauto using decoded_graph_extensional, applied_graph_extensional.
  - eapply denotes_application; eauto using decoded_graph_extensional.
  - eapply denotes_equal; eassumption.
Qed.
End Relation.

Section Agreement.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.
Hypothesis selector : selects_global_witnesses H s.

Local Definition sound := ModelSoundness.original_typing_sound
  W H s HW HO HH classical_logic comparison gap choice selector.
Local Definition coherent := ModelSoundness.original_denotation_coherent
  W H s HW HO HH classical_logic comparison gap choice selector.
Local Definition membership := ModelSoundness.original_membership_sound
  W H s HW HO HH classical_logic comparison gap choice selector.
Local Definition ranked := ModelSoundness.original_rank_sound
  W H s HW HO HH classical_logic comparison gap choice selector.

Theorem original_value_bound n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T ->
  valid_valuation H s G rho -> Denotation.denotes H s n G rho t v -> IN v H.
Proof.
  intros HG HT HV Dt.
  destruct (type_is_correct t T HT HG) as [k TK].
  destruct (sound n G t T HG HT rho HV) as [w [a [Dw [DA Hw]]]].
  pose proof (ranked n G rho T k a HG TK HV DA) as Ha.
  apply (envelope_transitive W H HW HH (decode a) (envelope_decode W H k a HO HH Ha)).
  exact (membership n G rho t T v a HG HT HV Dt DA).
Qed.

Theorem original_valuation_bound n (G : Ctx nat n) rho :
  @wf nat RankSorts n G -> valid_valuation H s G rho -> forall i, IN (rho i) H.
Proof.
  intros HG HV i; eapply original_value_bound with (t := var i) (T := G !! i).
  - exact HG.
  - apply typ_var.
  - exact HV.
  - apply denotes_var.
Qed.

Lemma original_domain_bound n (G : Ctx nat n) rho A a m :
  @wf nat RankSorts n G -> @typ nat RankSorts n G A (𝓤 m) ->
  valid_valuation H s G rho -> Denotation.denotes H s n G rho A a -> INC (decode a) H.
Proof.
  intros HG TA HV DA.
  apply (envelope_transitive W H HW HH (decode a)).
  apply (envelope_decode W H m a HO HH), (ranked n G rho A m a HG TA HV DA).
Qed.

(** Coherence only on the actual semantic domain is sufficient. No global
    extensionality assumption on the original code-valued family is needed. *)
Theorem original_family_graph n (G : Ctx nat n) rho A t T a f m :
  @wf nat RankSorts n G -> @typ nat RankSorts n G A (𝓤 m) ->
  @typ nat RankSorts (S n) (G & A) t T -> valid_valuation H s G rho ->
  Denotation.denotes H s n G rho A a ->
  (forall x, IN x (decode a) ->
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) t (f x)) ->
  IN (graph (decode a) f) (global_graph_bound H) /\
  forall x, IN x (decode a) -> EQ (apply_set (graph (decode a) f) x) (f x).
Proof.
  intros HG TA Tt HV DA Df.
  assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
  assert (VA : forall x, IN x (decode a) -> valid_valuation H s (G & A) (fin_match x rho)).
  { intros x Hx; eapply valid_valuation_extend; eassumption. }
  assert (Ef : locally_extensional (decode a) f).
  { intros x y Hx Hy E.
    eapply (coherent (S n) (G & A) (fin_match y rho) t T (f x) (f y));
      [exact HGA |exact Tt |apply VA; exact Hy | |apply Df; exact Hy].
    eapply denotes_valuation_extensional; [apply Df; exact Hx |].
    intro i; dependent elimination i; cbn [fin_match]; [exact E |apply EQ_refl]. }
  split.
  - apply local_graph_bound.
    + exact (original_domain_bound n G rho A a m HG TA HV DA).
    + intros x Hx; eapply original_value_bound; [exact HGA |exact Tt |apply VA; exact Hx |apply Df; exact Hx].
  - intros x Hx; apply local_graph_evaluation; assumption.
Qed.

Theorem original_graph_denotation n G rho t v :
  Denotation.denotes H s n G rho t v ->
  forall T, @wf nat RankSorts n G -> @typ nat RankSorts n G t T ->
    valid_valuation H s G rho -> denotes H s n G rho t v.
Proof.
  intro DD; induction DD as
    [n G rho i |n G rho i |
     n G rho A B a b DA IHDA DB IHDB EB |
     n G rho A B t a b body Tt DA IHDA DB IHDB Dt IHDt EB Et |
     n G rho A B t u a b f x Tf DA IHDA DB IHDB EB Df IHDf Du IHDu |
     n G rho t v v' DD IHDD EV]; intros T HG HT HV.
  - apply graph_sort.
  - apply graph_var.
  - destruct (Π_inversion RankSorts A T B HT) as [m [k [l [R [TA [TB ET]]]]]].
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    destruct (original_family_graph n G rho A B (𝓤 k) a b m HG TA TB HV DA DB) as [GB VB].
    eapply graph_equal with (v := semantic_product H s a (apply_set (graph (decode a) b))).
    + apply graph_product; [exact GB |apply IHDA with (T := 𝓤 m); assumption |].
      intros x Hx; eapply graph_equal; [apply IHDB with (T := 𝓤 k); try assumption |apply EQ_sym, VB; exact Hx].
      eapply valid_valuation_extend; eassumption.
    + apply EQ_sym; exact (proj1 (semantic_product_congruence H s a a b (apply_set (graph (decode a) b))
        (EQ_refl _) EB (decoded_graph_extensional _) (fun x Hx => decoding_extensional carrier _ _ (EQ_sym _ _ (VB x Hx))))).
  - destruct (λ_inversion RankSorts A T t HT) as [m [B0 [TA [Tt0 ET]]]].
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    destruct (type_is_correct t B Tt HGA) as [k TB].
    destruct (original_family_graph n G rho A B (𝓤 k) a b m HG TA TB HV DA DB) as [GB VB].
    destruct (original_family_graph n G rho A t B a body m HG TA Tt HV DA Dt) as [Gt Vt].
    eapply graph_equal with (v := semantic_lambda H s a
      (apply_set (graph (decode a) b)) (apply_set (graph (decode a) body))).
    + eapply graph_lambda with (B := B); [exact Tt |exact GB |exact Gt |
        apply IHDA with (T := 𝓤 m); assumption | |].
      * intros x Hx; eapply graph_equal; [apply IHDB with (T := 𝓤 k); try assumption |apply EQ_sym, VB; exact Hx].
        eapply valid_valuation_extend; eassumption.
      * intros x Hx; eapply graph_equal; [apply IHDt with (T := B); try assumption |apply EQ_sym, Vt; exact Hx].
        eapply valid_valuation_extend; eassumption.
    + apply EQ_sym, semantic_lambda_congruence; [apply EQ_refl |exact EB |apply decoded_graph_extensional |
        |exact Et |apply applied_graph_extensional |].
      * intros x Hx; apply decoding_extensional, EQ_sym, VB; exact Hx.
      * intros x Hx; apply EQ_sym, Vt; exact Hx.
  - destruct (type_is_correct t (Π A B) Tf HG) as [q TP].
    destruct (Π_inversion RankSorts A (𝓤 q) B TP) as [m [k [l [R [TA [TB EP]]]]]].
    destruct (app_inversion RankSorts t u T HT) as [A0 [B0 [Tf0 [Tu0 ET]]]].
    assert (EA : A0 =ᵝ A).
    { exact (proj1 (equiv_Π_inversion A0 A B0 B (uniqueness_of_typing G t _ _ Tf0 Tf))). }
    assert (Tu : @typ nat RankSorts n G u A) by (eapply typ_conv; eassumption).
    assert (HGA : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    destruct (original_family_graph n G rho A B (𝓤 k) a b m HG TA TB HV DA DB) as [GB VB].
    eapply graph_equal with (v := semantic_application H s a (apply_set (graph (decode a) b)) f x).
    + eapply graph_application with (A := A) (B := B); [exact Tf |exact GB |
        apply IHDA with (T := 𝓤 m); assumption | |apply IHDf with (T := Π A B); assumption |
        apply IHDu with (T := A); assumption].
      intros y Hy; eapply graph_equal; [apply IHDB with (T := 𝓤 k); try assumption |apply EQ_sym, VB; exact Hy].
      eapply valid_valuation_extend; eassumption.
    + apply EQ_sym, semantic_application_congruence; [apply EQ_refl |exact EB |
        apply decoded_graph_extensional | |apply EQ_refl |apply EQ_refl].
      intros y Hy; apply decoding_extensional, EQ_sym, VB; exact Hy.
  - eapply graph_equal; [apply IHDD with (T := T); assumption |exact EV].
Qed.

Theorem original_graph_agreement n (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  (Denotation.denotes H s n G rho t v <-> denotes H s n G rho t v).
Proof.
  intros HG HT HV; split.
  - intro D; exact (original_graph_denotation n G rho t v D T HG HT HV).
  - apply forget.
Qed.

Theorem original_graph_realization n (G : Ctx nat n) rho t T :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  exists v a, denotes H s n G rho t v /\ denotes H s n G rho T a /\ IN v (decode a).
Proof.
  intros HG HT HV. destruct (sound n G t T HG HT rho HV) as [v [a [Dt [DT Hv]]]].
  destruct (type_is_correct t T HT HG) as [k TK].
  exists v, a; split; [exact (original_graph_denotation n G rho t v Dt T HG HT HV) |].
  split; [exact (original_graph_denotation n G rho T a DT (𝓤 k) HG TK HV) |exact Hv].
Qed.
End Agreement.

Print Assumptions local_graph_evaluation.
Print Assumptions forget.
Print Assumptions original_value_bound.
Print Assumptions original_valuation_bound.
Print Assumptions original_family_graph.
Print Assumptions original_graph_agreement.
Print Assumptions original_graph_realization.
End GraphDenotation.
