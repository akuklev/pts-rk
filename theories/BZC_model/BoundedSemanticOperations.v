(** Bounded guards for the original semantic operations. The selector and
    selected code/bijection are those of GlobalOperations, with same-value
    agreement proved below. These are constituents of the denotation rule
    operator, not a completed material BZC soundness theorem. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import SetFunctions SetApplication SetBijections
  SelectedCodes CodedFunctions CodeUniverses CountableCodes CardinalHierarchy
  HierarchyBounds SuppliedHierarchy CardinalClassification CountableDichotomy
  GlobalCodeChoice GlobalOperations BoundedFormulas BoundedFormulaTransport
  BoundedApplication BoundedDecoder BoundedCodeSelection BoundedDecodedSelection
  BoundedModelData.
From PTSrkBZCModel Require Import BoundedSemanticProduct.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedSemanticOperations.
Module BSP := BoundedSemanticProduct.BoundedSemanticProduct.

Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).
Local Definition up3 {n} (i : Fin n) := fsucc (fsucc (fsucc i)).

Definition selectedF {n} (S X P c f : Fin n) : Formula n :=
  ex X (conj (applicationF (fsucc S) (fsucc P) fzero)
    (coupleF fzero (fsucc c) (fsucc f))).
Lemma selected_formula_meaning {n} (r : Fin n -> Ens) S X P c f :
  holds (selectedF S X P c f) r <->
  exists e, IN e (r X) /\ application (r S) (r P) e /\ EQ e (Couple (r c) (r f)).
Proof.
  unfold selectedF; cbn [holds].
  setoid_rewrite application_correct; setoid_rewrite couple_correct; reflexivity.
Qed.

Definition bundleF {n} (H D A b F Q S X c f : Fin n) : Formula n :=
  ex Q (conj (BSP.productF (fsucc H) (fsucc D) (fsucc A) (fsucc b) (fsucc F) fzero)
    (selectedF (fsucc S) (fsucc X) fzero (fsucc c) (fsucc f))).

(** Recover the graph restricted to its actual domain, not the original
    unrestricted family graph. The Cartesian bound excludes junk edges. *)
Definition restrictionF {n} (H A body F g : Fin n) : Formula n :=
  conj (member g F) (all H (all (fsucc H)
    (conj
      (impl (applicationF (up2 g) (fsucc fzero) fzero)
        (conj (member (fsucc fzero) (up2 A))
          (applyValueF (up2 H) (up2 body) (fsucc fzero) fzero)))
      (impl (conj (member (fsucc fzero) (up2 A))
          (applyValueF (up2 H) (up2 body) (fsucc fzero) fzero))
        (applicationF (up2 g) (fsucc fzero) fzero))))).

Lemma applied_family_extensional b : family_extensional (apply_set b).
Proof. intros x y E; apply apply_set_extensional; [apply EQ_refl |exact E]. Qed.

Lemma graph_range_bound H b x y :
  IN b (global_graph_bound H) -> application b x y -> IN y H.
Proof.
  intros Hb Hxy; exact (proj2 (Couple_Prod_IN H H x y (IN_Power_INC _ _ Hb _ Hxy))).
Qed.

Lemma restricted_graph_bound H A body :
  INC A H -> (forall x, IN x A -> IN (apply_set body x) H) ->
  IN (graph A (apply_set body)) (global_graph_bound H).
Proof.
  intros HA HB; apply INC_IN_Power; intros e [i E].
  eapply IN_sound_left; [apply EQ_sym; exact E |].
  apply Couple_IN_Prod; [apply HA |apply HB]; apply index_member.
Qed.

Theorem restriction_formula_correct {n} (r : Fin n -> Ens) H A body F g :
  r F = global_graph_bound (r H) -> IN (r body) (global_graph_bound (r H)) ->
  INC (r A) (r H) -> (forall x, IN x (r A) -> IN (apply_set (r body) x) (r H)) ->
  (holds (restrictionF H A body F g) r <-> EQ (r g) (graph (r A) (apply_set (r body)))).
Proof.
  intros EF HB HA HT; unfold restrictionF; cbn [holds].
  assert (E : forall x y,
    holds (applyValueF (up2 H) (up2 body) (fsucc fzero) fzero)
      (fin_match y (fin_match x r)) <-> EQ y (apply_set (r body) x)).
  { intros x y; apply (apply_value_formula_correct (fin_match y (fin_match x r))
      (up2 H) (up2 body) (fsucc fzero) fzero).
    intros z Hz; exact (graph_range_bound _ _ _ _ HB Hz). }
  setoid_rewrite E; setoid_rewrite application_correct; cbn; rewrite EF; split.
  - intros [Hg HE]; apply INC_EQ.
    + intros e He.
      destruct (IN_Prod_EXType _ _ e (IN_Power_INC _ _ Hg e He)) as [x [y Ep]].
      assert (Hxy : application (r g) x y).
      { eapply IN_sound_left; [apply EQ_sym; exact Ep |exact He]. }
      destruct (Couple_Prod_IN _ _ x y (IN_Power_INC _ _ Hg _ Hxy)) as [Hx Hy].
      destruct (proj1 (HE x Hx y Hy) Hxy) as [HxA Ey].
      eapply IN_sound_left; [exact Ep |].
      apply (proj2 (graph_application_unique _ _ x y (applied_family_extensional _) HxA)); exact Ey.
    + intros e [i Ei]; eapply IN_sound_left; [apply EQ_sym; exact Ei |].
      apply (proj2 (HE (pi2 (r A) i) (HA _ (index_member _ i))
        (apply_set (r body) (pi2 (r A) i)) (HT _ (index_member _ i)))).
      split; [apply index_member |apply EQ_refl].
  - intro Eg; split.
    + eapply IN_sound_left; [apply EQ_sym; exact Eg |apply restricted_graph_bound; assumption].
    + intros x Hx y Hy; split.
      * intro Hxy; apply (graph_value _ _ x y (applied_family_extensional _)).
        eapply application_extensional; [exact Eg |exact Hxy].
      * intros [HxA Ey]; eapply application_extensional; [apply EQ_sym; exact Eg |].
        apply (proj2 (graph_application_unique _ _ x y (applied_family_extensional _) HxA)); exact Ey.
Qed.

Definition abstractionF {n} (H A body F f v : Fin n) : Formula n :=
  ex F (conj (restrictionF (fsucc H) (fsucc A) (fsucc body) (fsucc F) fzero)
    (applyValueF (fsucc H) (fsucc f) fzero (fsucc v))).

Theorem abstraction_formula_correct {n} (r : Fin n -> Ens) H A body F f v :
  r F = global_graph_bound (r H) -> IN (r body) (global_graph_bound (r H)) ->
  IN (r f) (global_graph_bound (r H)) -> INC (r A) (r H) ->
  (forall x, IN x (r A) -> IN (apply_set (r body) x) (r H)) ->
  (holds (abstractionF H A body F f v) r <->
    EQ (r v) (encode_function (r f) (r A) (apply_set (r body)))).
Proof.
  intros EF HB Hf HA HT; unfold abstractionF; cbn [holds].
  assert (ER : forall g,
    holds (restrictionF (fsucc H) (fsucc A) (fsucc body) (fsucc F) fzero) (fin_match g r) <->
    EQ g (graph (r A) (apply_set (r body)))).
  { intro g; apply (restriction_formula_correct (fin_match g r)
      (fsucc H) (fsucc A) (fsucc body) (fsucc F) fzero); assumption. }
  assert (EV : forall g,
    holds (applyValueF (fsucc H) (fsucc f) fzero (fsucc v)) (fin_match g r) <->
    EQ (r v) (apply_set (r f) g)).
  { intro g; apply (apply_value_formula_correct (fin_match g r) (fsucc H) (fsucc f) fzero (fsucc v)).
    intros z Hz; exact (graph_range_bound _ _ _ _ Hf Hz). }
  setoid_rewrite ER; setoid_rewrite EV; rewrite EF; split.
  - intros [g [Hg [Eg Ev]]]; eapply EQ_tran; [exact Ev |].
    apply apply_set_extensional; [apply EQ_refl |exact Eg].
  - intro Ev; exists (graph (r A) (apply_set (r body))); split.
    + apply restricted_graph_bound; assumption.
    + split; [apply EQ_refl |exact Ev].
Qed.

(** Unfold both union-of-fiber applications. This works even for empty,
    nonfunctional or out-of-domain inputs; no beta or typing premise is used. *)
Lemma inverse_application_membership P K f c x z :
  IN z (apply_set (apply_set (inverse P K f) c) x) <->
  IN c K /\ exists g, IN g P /\ application f g c /\
    exists y, application g x y /\ IN z y.
Proof.
  split.
  - intro Hz; destruct (Union_IN _ _ Hz) as [y [Hy Hzy]].
    apply value_fiber_spec in Hy.
    destruct (Union_IN _ _ Hy) as [g [Hg Hxy]].
    apply value_fiber_spec, inverse_application in Hg as [Hg [Hc Hfg]].
    split; [exact Hc |]. exists g; split; [exact Hg |].
    split; [exact Hfg |]. exists y; split; assumption.
  - intros [Hc [g [Hg [Hfg [y [Hxy Hzy]]]]]].
    apply (IN_Union (value_fiber (apply_set (inverse P K f) c) x) y z);
      [|exact Hzy]. apply value_fiber_spec.
    apply (IN_Union (value_fiber (inverse P K f) c) g (Couple x y));
      [|exact Hxy]. apply value_fiber_spec, inverse_application.
    split; [exact Hg |]. split; assumption.
Qed.

Definition codedValueF {n} (H P K f c x v : Fin n) : Formula n :=
  conj
    (all v (conj (member (fsucc c) (fsucc K))
      (ex (fsucc P)
        (conj (applicationF (up2 f) fzero (up2 c))
          (ex (up2 H) (conj (applicationF (fsucc fzero) (up3 x) fzero)
            (member (up2 fzero) fzero)))))))
    (impl (member c K)
      (all P (impl (applicationF (fsucc f) fzero (fsucc c))
        (all (fsucc H) (impl (applicationF (fsucc fzero) (up2 x) fzero)
          (all fzero (member fzero (up3 v)))))))).

Theorem coded_value_formula_correct {n} (r : Fin n -> Ens) H P K f c x v :
  (forall g, IN g (r P) -> IN g (global_graph_bound (r H))) ->
  (holds (codedValueF H P K f c x v) r <->
    EQ (r v) (apply_set (apply_set (inverse (r P) (r K) (r f)) (r c)) (r x))).
Proof.
  intro HP; unfold codedValueF; cbn [holds]; setoid_rewrite application_correct.
  change (((forall z, IN z (r v) -> IN (r c) (r K) /\
      exists g, IN g (r P) /\ application (r f) g (r c) /\
        exists y, IN y (r H) /\ application g (r x) y /\ IN z y) /\
    (IN (r c) (r K) -> forall g, IN g (r P) -> application (r f) g (r c) ->
      forall y, IN y (r H) -> application g (r x) y -> forall z, IN z y -> IN z (r v))) <->
    EQ (r v) (apply_set (apply_set (inverse (r P) (r K) (r f)) (r c)) (r x))).
  split.
  - intros [HV HR]; apply INC_EQ.
    + intros z Hz; apply inverse_application_membership.
      destruct (HV z Hz) as [Hc [g [Hg [Hfg [y [Hy [Hxy Hzy]]]]]]].
      split; [exact Hc |]. exists g; split; [exact Hg |].
      split; [exact Hfg |]. exists y; split; assumption.
    + intros z Hz; apply inverse_application_membership in Hz as [Hc [g [Hg [Hfg [y [Hxy Hzy]]]]]].
      exact (HR Hc g Hg Hfg y (graph_range_bound _ _ _ _ (HP g Hg) Hxy) Hxy z Hzy).
  - intro E; split.
    + intros z Hz; pose proof (IN_sound_right _ _ _ E Hz) as Hz'.
      apply inverse_application_membership in Hz' as [Hc [g [Hg [Hfg [y [Hxy Hzy]]]]]].
      split; [exact Hc |]. exists g; split; [exact Hg |].
      split; [exact Hfg |]. exists y; split; [exact (graph_range_bound _ _ _ _ (HP g Hg) Hxy) |].
      split; assumption.
    + intros Hc g Hg Hfg y Hy Hxy z Hzy.
      eapply IN_sound_right; [apply EQ_sym; exact E |].
      apply inverse_application_membership; split; [exact Hc |].
      exists g; split; [exact Hg |]. split; [exact Hfg |]. exists y; split; assumption.
Qed.

Section Selection.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Hypothesis HS : selects_global_witnesses H s.

Local Definition Sgraph := decoded_witness_graph H s.
Local Definition Xbound := Prod omega_codes (global_graph_bound H).
Local Definition ST := decoded_witness_graph_typed W H HW HO HH s HS.

Lemma selected_pair P : IN P (decoded_code_sources H) ->
  IN (global_selected_code H s P) omega_codes /\
  IN (global_selected_bijection H s P) (global_graph_bound H) /\
  EQ (apply_set Sgraph P)
    (Couple (global_selected_code H s P) (global_selected_bijection H s P)).
Proof.
  intro HP.
  pose proof (apply_set_typed _ _ _ P ST HP) as He.
  destruct (IN_Prod_EXType _ _ _ He) as [c [f E]].
  destruct (Couple_Prod_IN _ _ c f (IN_sound_left _ _ _ (EQ_sym _ _ E) He)) as [Hc Hf].
  pose proof (decoded_witness_graph_beta W H HW HO HH s HS P HP) as Eb.
  assert (Ew : EQ (apply_set s (global_code_witnesses H P)) (Couple c f)).
  { eapply EQ_tran; [apply EQ_sym; exact Eb |apply EQ_sym; exact E]. }
  assert (Hca : IN c all_codes).
  { eapply IN_sound_right; [apply omega_codes_all_codes |exact Hc]. }
  assert (Ec : EQ (global_selected_code H s P) c).
  { unfold global_selected_code; exact (pair_first_beta _ _ _ c f Hca Hf Ew). }
  assert (Ef : EQ (global_selected_bijection H s P) f).
  { unfold global_selected_bijection; exact (pair_second_beta _ _ _ c f Hca Hf Ew). }
  split; [eapply IN_sound_left; [apply EQ_sym; exact Ec |exact Hc] |].
  split; [eapply IN_sound_left; [apply EQ_sym; exact Ef |exact Hf] |].
  eapply EQ_tran; [apply EQ_sym; exact E |].
  eapply EQ_tran; [apply Couple_sound_left; apply EQ_sym; exact Ec |].
  apply Couple_sound_right; apply EQ_sym; exact Ef.
Qed.

Local Opaque global_selected_code global_selected_bijection.
Local Opaque apply_set inverse dependent_product.

Theorem selected_formula_correct {n} (r : Fin n -> Ens) S X P c f :
  r S = Sgraph -> r X = Xbound -> IN (r P) (decoded_code_sources H) ->
  (holds (selectedF S X P c f) r <->
    EQ (r c) (global_selected_code H s (r P)) /\
    EQ (r f) (global_selected_bijection H s (r P))).
Proof.
  intros ES EX HP; rewrite selected_formula_meaning, ES, EX.
  destruct (selected_pair (r P) HP) as [Hc [Hf EP]]. split.
  - intros [e [He [Happ Ee]]].
    pose proof (function_value _ _ _ _ _ ST Happ) as Ev.
    assert (E : EQ (Couple (r c) (r f))
        (Couple (global_selected_code H s (r P)) (global_selected_bijection H s (r P)))).
    { eapply EQ_tran; [apply EQ_sym; exact Ee |].
      eapply EQ_tran; [apply EQ_sym; exact Ev |exact EP]. }
    split; [exact (Couple_inj_left _ _ _ _ E) |exact (Couple_inj_right _ _ _ _ E)].
  - intros [Ec Ef]; exists (apply_set Sgraph (r P)); split.
    + exact (apply_set_typed _ _ _ _ ST HP).
    + split; [exact (apply_set_spec _ _ _ _ ST HP) |].
      eapply EQ_tran; [exact EP |].
      eapply EQ_tran; [apply Couple_sound_left; apply EQ_sym; exact Ec |].
      apply Couple_sound_right; apply EQ_sym; exact Ef.
Qed.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (up2 fzero).
Local Abbreviation v3 := (up3 fzero).
Local Abbreviation v4 := (fsucc (up3 fzero)).
Local Abbreviation v5 := (up2 (up3 fzero)).
Local Abbreviation v6 := (up3 (up3 fzero)).
Local Abbreviation v7 := (fsucc (up3 (up3 fzero))).
Local Abbreviation v8 := (up2 (up3 (up3 fzero))).
Local Abbreviation v9 := (up3 (up3 (up3 fzero))).

Definition bundle_env a b c f := fin_match H (fin_match (bounded_decoder H)
  (fin_match (decode a) (fin_match b (fin_match (global_graph_bound H)
    (fin_match (Power H) (fin_match Sgraph (fin_match Xbound
      (fin_match c (fin_match f (fun i : Fin 0 => match i with end)))))))))).
Definition bundle_certificate : Formula 10 := bundleF v0 v1 v2 v3 v4 v5 v6 v7 v8 v9.

Variables classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.

Theorem semantic_bundle_formula_correct m n a b c f :
  IN a (U m) -> IN b (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set b x) (U n)) ->
  (holds bundle_certificate (bundle_env a b c f) <->
    EQ c (semantic_product H s a (apply_set b)) /\
    EQ f (semantic_bijection H s a (apply_set b))).
Proof.
  intros Ha Hb HB.
  set (P0 := semantic_function_set a (apply_set b)).
  assert (HP0 : IN P0 (decoded_code_sources H)).
  { exact (decoded_product_source W H classical_logic comparison gap choice
      m n a (apply_set b) HW HO HH Ha HB). }
  assert (EP : forall P,
    holds (BSP.productF v1 v2 v3 v4 v5 v0) (fin_match P (bundle_env a b c f)) <-> EQ P P0).
  { intro P; apply (BSP.product_formula_correct W H HW HO HH); try reflexivity; [exact Hb | |].
    - apply (envelope_transitive W H HW HH), (envelope_decode W H m a HO HH Ha).
    - intros x Hx; eapply IN_sound_right; [apply EQ_sym, omega_codes_all_codes |].
      apply (universe_in_all_codes n), HB; exact Hx. }
  change ((exists P, IN P (Power H) /\
    holds (BSP.productF v1 v2 v3 v4 v5 v0) (fin_match P (bundle_env a b c f)) /\
    holds (selectedF v7 v8 v0 v9 (fsucc v9)) (fin_match P (bundle_env a b c f))) <->
    EQ c (semantic_product H s a (apply_set b)) /\
    EQ f (semantic_bijection H s a (apply_set b))).
  setoid_rewrite EP; split.
  - intros [P [HP [E Hsel]]].
    assert (HPS : IN P (decoded_code_sources H)).
    { eapply IN_sound_left; [apply EQ_sym; exact E |exact HP0]. }
    apply selected_formula_correct in Hsel; try reflexivity; [|exact HPS].
    destruct Hsel as [Ec Ef]. destruct (global_selected_congruence H s P P0 E) as [EC EF].
    split; eapply EQ_tran; [exact Ec |exact EC |exact Ef |exact EF].
  - intros [Ec Ef]; exists P0; split.
    + apply INC_IN_Power; exact (global_product_bound W H HW HO HH m n a (apply_set b) Ha HB).
    + split; [apply EQ_refl |].
      apply selected_formula_correct; try reflexivity; [exact HP0 |].
      split; [exact Ec |exact Ef].
Qed.

(** The selected code and bijection are quantified and certified inside
    the lambda formula; neither is supplied as an unexplained parameter. *)
Definition lambda_slots : Fin 10 -> Fin 12 := fin_match v2 (fin_match v3
  (fin_match v4 (fin_match v5 (fin_match v6 (fin_match v7 (fin_match v8
    (fin_match v9 (fin_match v1 (fin_match v0 (fun i : Fin 0 => match i with end)))))))))).
Definition lambda_certificate : Formula 10 := ex v0 (ex (fsucc v4)
  (conj (rename_formula lambda_slots bundle_certificate)
    (abstractionF v2 v4 (up2 v8) v6 v0 (up2 v9)))).

Lemma lambda_slots_correct a b body v c f :
  holds (rename_formula lambda_slots bundle_certificate)
    (fin_match f (fin_match c (bundle_env a b body v))) <->
  holds bundle_certificate (bundle_env a b c f).
Proof.
  rewrite holds_rename; apply holds_extensional; intro i.
  repeat (dependent elimination i as [fzero | fsucc i]; [apply EQ_refl |]).
  dependent elimination i.
Qed.

Theorem semantic_lambda_formula_correct m n a b body v :
  IN a (U m) -> IN b (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set b x) (U n)) ->
  IN body (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set body x) H) ->
  (holds lambda_certificate (bundle_env a b body v) <->
    EQ v (semantic_lambda H s a (apply_set b) (apply_set body))).
Proof.
  intros Ha Hb HB Hbody HT.
  assert (HA : INC (decode a) H).
  { apply (envelope_transitive W H HW HH), (envelope_decode W H m a HO HH Ha). }
  assert (EA : forall c f, IN f (global_graph_bound H) ->
    (holds (abstractionF v2 v4 (up2 v8) v6 v0 (up2 v9))
       (fin_match f (fin_match c (bundle_env a b body v))) <->
      EQ v (encode_function f (decode a) (apply_set body)))).
  { intros c f Hf; apply abstraction_formula_correct; try reflexivity; assumption. }
  change ((exists c, IN c H /\ exists f, IN f (global_graph_bound H) /\
    holds (rename_formula lambda_slots bundle_certificate)
      (fin_match f (fin_match c (bundle_env a b body v))) /\
    holds (abstractionF v2 v4 (up2 v8) v6 v0 (up2 v9))
      (fin_match f (fin_match c (bundle_env a b body v)))) <->
    EQ v (semantic_lambda H s a (apply_set b) (apply_set body))).
  split.
  - intros [c [Hc [f [Hf [HD HL]]]]].
    apply (lambda_slots_correct a b body v c f) in HD.
    apply (semantic_bundle_formula_correct m n a b c f Ha Hb HB) in HD as [_ Ef].
    apply (EA c f Hf) in HL; eapply EQ_tran; [exact HL |].
    apply apply_set_extensional; [exact Ef |apply EQ_refl].
  - intro Ev.
    assert (HP : IN (semantic_function_set a (apply_set b)) (decoded_code_sources H)).
    { exact (decoded_product_source W H classical_logic comparison gap choice
        m n a (apply_set b) HW HO HH Ha HB). }
    destruct (selected_pair _ HP) as [Hc [Hf Ee]].
    exists (semantic_product H s a (apply_set b)); split.
    + apply (omega_subset_envelope W H HO HH); exact Hc.
    + exists (semantic_bijection H s a (apply_set b)); split; [exact Hf |]. split.
      * apply (lambda_slots_correct a b body v _ _).
        apply (semantic_bundle_formula_correct m n a b _ _ Ha Hb HB); split; apply EQ_refl.
      * exact (proj2 (EA (semantic_product H s a (apply_set b))
          (semantic_bijection H s a (apply_set b)) Hf) Ev).
Qed.

Local Abbreviation v10 := (fsucc v9).
Local Abbreviation v11 := (up2 v9).
Local Abbreviation v12 := (up3 v9).
Local Abbreviation v13 := (fsucc (up3 v9)).
Local Abbreviation v14 := (up2 (up3 v9)).
Definition operation_env a b u x v := fin_match H (fin_match (bounded_decoder H)
  (fin_match (decode a) (fin_match b (fin_match (global_graph_bound H)
    (fin_match (Power H) (fin_match Sgraph (fin_match Xbound
      (fin_match u (fin_match x (fin_match v (fun i : Fin 0 => match i with end))))))))))).
Definition application_slots : Fin 10 -> Fin 15 := fin_match v4 (fin_match v5
  (fin_match v6 (fin_match v7 (fin_match v8 (fin_match v9 (fin_match v10
    (fin_match v11 (fin_match v2 (fin_match v1 (fun i : Fin 0 => match i with end)))))))))).
Definition application_certificate : Formula 11 :=
  ex v5 (ex (fsucc v0) (ex (up2 v4) (ex (up3 v0)
    (conj (BSP.productF v4 v5 v6 v7 v8 v3)
      (conj (rename_formula application_slots bundle_certificate)
        (conj (applicationF v5 v2 v0) (codedValueF v4 v3 v0 v1 v12 v13 v14))))))).
Definition operation_extended_env a b u x v P c f K :=
  fin_match K (fin_match f (fin_match c (fin_match P (operation_env a b u x v)))).

Lemma application_slots_correct a b u x v P c f K :
  holds (rename_formula application_slots bundle_certificate)
    (operation_extended_env a b u x v P c f K) <->
  holds bundle_certificate (bundle_env a b c f).
Proof.
  rewrite holds_rename; apply holds_extensional; intro i.
  repeat (dependent elimination i as [fzero | fsucc i]; [apply EQ_refl |]).
  dependent elimination i.
Qed.

(** Unlike a beta-law-only certificate, this states equality of the actual
    total operation for arbitrary function/argument values u and x. *)
Theorem semantic_application_formula_correct m n a b u x v :
  IN a (U m) -> IN b (global_graph_bound H) ->
  (forall y, IN y (decode a) -> IN (apply_set b y) (U n)) ->
  (holds application_certificate (operation_env a b u x v) <->
    EQ v (semantic_application H s a (apply_set b) u x)).
Proof.
  intros Ha Hb HB.
  set (P0 := semantic_function_set a (apply_set b)).
  assert (HA : INC (decode a) H).
  { apply (envelope_transitive W H HW HH), (envelope_decode W H m a HO HH Ha). }
  assert (HBc : forall y, IN y (decode a) -> IN (apply_set b y) omega_codes).
  { intros y Hy; eapply IN_sound_right; [apply EQ_sym, omega_codes_all_codes |].
    apply (universe_in_all_codes n), HB; exact Hy. }
  assert (GP : forall g, IN g P0 -> IN g (global_graph_bound H)).
  { intros g Hg; exact (BSP.product_graph_bound W H HW HO HH (decode a) b g HA HBc Hg). }
  assert (EP : forall P c f K,
    holds (BSP.productF v4 v5 v6 v7 v8 v3) (operation_extended_env a b u x v P c f K) <-> EQ P P0).
  { intros P c f K; apply (BSP.product_formula_correct W H HW HO HH); try reflexivity; assumption. }
  assert (EC : forall P c f K, (forall g, IN g P -> IN g (global_graph_bound H)) ->
    (holds (codedValueF v4 v3 v0 v1 v12 v13 v14)
      (operation_extended_env a b u x v P c f K) <->
     EQ v (apply_set (apply_set (inverse P K f) u) x))).
  { intros P c f K HG; apply coded_value_formula_correct; exact HG. }
  change ((exists P, IN P (Power H) /\ exists c, IN c H /\
    exists f, IN f (global_graph_bound H) /\ exists K, IN K H /\
      holds (BSP.productF v4 v5 v6 v7 v8 v3) (operation_extended_env a b u x v P c f K) /\
      holds (rename_formula application_slots bundle_certificate) (operation_extended_env a b u x v P c f K) /\
      holds (applicationF v5 v2 v0) (operation_extended_env a b u x v P c f K) /\
      holds (codedValueF v4 v3 v0 v1 v12 v13 v14) (operation_extended_env a b u x v P c f K)) <->
    EQ v (semantic_application H s a (apply_set b) u x)).
  split.
  - intros [P [HP [c [Hc [f [Hf [K [HK [HPD [HBD [HD HV]]]]]]]]]]].
    apply (EP P c f K) in HPD.
    apply (application_slots_correct a b u x v P c f K) in HBD.
    apply (semantic_bundle_formula_correct m n a b c f Ha Hb HB) in HBD as [Ec Ef].
    apply application_correct in HD.
    apply (bounded_decoder_application W H HW HO HH) in HD as [_ EK].
    assert (EK' : EQ K (decode (semantic_product H s a (apply_set b)))).
    { eapply EQ_tran; [exact EK |apply decoding_extensional; exact Ec]. }
    assert (GP' : forall g, IN g P -> IN g (global_graph_bound H)).
    { intros g Hg; apply GP; eapply IN_sound_right; [exact HPD |exact Hg]. }
    apply (EC P c f K GP') in HV; eapply EQ_tran; [exact HV |].
    apply apply_set_extensional; [|apply EQ_refl].
    apply apply_set_extensional; [|apply EQ_refl].
    apply inverse_congruence; assumption.
  - intro Ev.
    assert (HPS : IN P0 (decoded_code_sources H)).
    { exact (decoded_product_source W H classical_logic comparison gap choice
        m n a (apply_set b) HW HO HH Ha HB). }
    destruct (selected_pair P0 HPS) as [Hc [Hf Ee]].
    exists P0; split.
    + apply INC_IN_Power; exact (global_product_bound W H HW HO HH m n a (apply_set b) Ha HB).
    + exists (semantic_product H s a (apply_set b)); split.
      * apply (omega_subset_envelope W H HO HH); exact Hc.
      * exists (semantic_bijection H s a (apply_set b)); split; [exact Hf |].
        exists (decode (semantic_product H s a (apply_set b))); split.
        -- apply (decoder_value_bound W H HO HH); exact Hc.
        -- split.
           ++ exact (proj2 (EP P0 (semantic_product H s a (apply_set b))
                (semantic_bijection H s a (apply_set b))
                (decode (semantic_product H s a (apply_set b)))) (EQ_refl P0)).
           ++ split.
              ** apply (application_slots_correct a b u x v P0
                   (semantic_product H s a (apply_set b)) (semantic_bijection H s a (apply_set b))
                   (decode (semantic_product H s a (apply_set b)))).
                 apply (semantic_bundle_formula_correct m n a b _ _ Ha Hb HB); split; apply EQ_refl.
              ** split.
                 --- apply application_correct, (bounded_decoder_application W H HW HO HH).
                     split; [exact Hc |apply EQ_refl].
                 --- exact (proj2 (EC P0 (semantic_product H s a (apply_set b))
                       (semantic_bijection H s a (apply_set b))
                       (decode (semantic_product H s a (apply_set b))) GP) Ev).
Qed.
End Selection.

Print Assumptions selected_pair.
Print Assumptions restriction_formula_correct.
Print Assumptions abstraction_formula_correct.
Print Assumptions inverse_application_membership.
Print Assumptions coded_value_formula_correct.
Print Assumptions selected_formula_correct.
Print Assumptions semantic_bundle_formula_correct.
Print Assumptions semantic_lambda_formula_correct.
Print Assumptions semantic_application_formula_correct.
End BoundedSemanticOperations.
