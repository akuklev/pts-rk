(** Native soundness of the positive bounded denotation relation.
    The comparison subset used in the proof is ONLY an Ens metatheoretic
    device. It is not the model's definition and is not claimed to be a
    bounded-Separation instance in material BZC. The actual relation and its
    bounded formula remain those in BoundedDenotationRules. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy HierarchyBounds SuppliedHierarchy
  BoundedModelData CardinalClassification CountableDichotomy GlobalCodeChoice
  GlobalOperations Denotation InterpretedContexts BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import GraphDenotation DenotationCoding
  BoundedDenotationRules.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationSoundness.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Import DR.DG.
Module DC := DenotationCoding.DenotationCoding.
Module GD := GraphDenotation.GraphDenotation.
Module BT := DR.BT.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).

Lemma node_congruent n n' G G' rho rho' t t' v v' :
  EQ n n' -> EQ G G' -> EQ rho rho' -> EQ t t' -> EQ v v' ->
  EQ (BF.node n G rho t v) (BF.node n' G' rho' t' v').
Proof.
  intros En EG Er Et Ev.
  eapply EQ_tran; [apply Couple_sound_left; exact En |]; apply Couple_sound_right.
  eapply EQ_tran; [apply Couple_sound_left; exact EG |]; apply Couple_sound_right.
  eapply EQ_tran; [apply Couple_sound_left; exact Er |]; apply Couple_sound_right.
  eapply EQ_tran; [apply Couple_sound_left; exact Et |]; apply Couple_sound_right.
  apply Couple_sound_left; exact Ev.
Qed.
Lemma node_injective n n' G G' rho rho' t t' v v' :
  EQ (BF.node n G rho t v) (BF.node n' G' rho' t' v') ->
  EQ n n' /\ EQ G G' /\ EQ rho rho' /\ EQ t t' /\ EQ v v'.
Proof.
  intro E; split; [exact (Couple_inj_left _ _ _ _ E) |].
  pose proof (Couple_inj_right _ _ _ _ E) as E1; split; [exact (Couple_inj_left _ _ _ _ E1) |].
  pose proof (Couple_inj_right _ _ _ _ E1) as E2; split; [exact (Couple_inj_left _ _ _ _ E2) |].
  pose proof (Couple_inj_right _ _ _ _ E2) as E3; split; [exact (Couple_inj_left _ _ _ _ E3) |].
  exact (Couple_inj_left _ _ _ _ (Couple_inj_right _ _ _ _ E3)).
Qed.
Lemma lambda_code_inversion {n} (t : Term nat n) a b :
  EQ (DC.term_code t) (BW.node (numeral 3) a b) ->
  exists A : Term nat n, exists body : Term nat (S n),
    t = lam A body /\ EQ a (DC.term_code A) /\ EQ b (DC.term_code body).
Proof.
  destruct t; cbn [DC.term_code]; intro E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate.
  exists t1, t2; split; [reflexivity |].
  pose proof (Couple_inj_right _ _ _ _ E) as Ep; split; apply EQ_sym;
    [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
Qed.
Lemma application_code_inversion {n} (t : Term nat n) f x :
  EQ (DC.term_code t) (BW.node (numeral 4) f x) ->
  exists u v : Term nat n,
    t = app u v /\ EQ f (DC.term_code u) /\ EQ x (DC.term_code v).
Proof.
  destruct t; cbn [DC.term_code]; intro E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate.
  exists t1, t2; split; [reflexivity |].
  pose proof (Couple_inj_right _ _ _ _ E) as Ep; split; apply EQ_sym;
    [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
Qed.

Section Soundness.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Hypothesis HS : selects_global_witnesses H s.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.

Definition recursive_sound R := forall n (G : Ctx nat n) (rho : Fin n -> Ens) t v,
  (forall i, IN (rho i) H) -> IN (DC.judgment_code G rho t v) R ->
  Denotation.denotes H s n G rho t v.

Lemma recursive_native R (IH : recursive_sound R) n (G : Ctx nat n) rho t
  scope context valuation term v :
  (forall i, IN (rho i) H) -> EQ scope (numeral n) -> EQ context (DC.context_code G) ->
  EQ valuation (DC.valuation_code rho) -> EQ term (DC.term_code t) ->
  IN (BF.node scope context valuation term v) R -> Denotation.denotes H s n G rho t v.
Proof.
  intros Hr En EG Er Et HX; apply IH; [exact Hr |].
  eapply IN_sound_left; [apply node_congruent; [exact En |exact EG |exact Er |exact Et |apply EQ_refl] |exact HX].
Qed.

Lemma family_native R (IH : recursive_sound R) n (G : Ctx nat n) rho A t a b
  D scope context valuation term :
  (forall i, IN (rho i) H) -> INC (decode a) H -> EQ D (decode a) ->
  EQ scope (numeral (S n)) -> EQ context (DC.context_code (G & A)) ->
  EQ valuation (DC.valuation_code rho) -> EQ term (DC.term_code t) ->
  DR.family H R D b scope context valuation term ->
  forall x, IN x (decode a) ->
    Denotation.denotes H s (S n) (G & A) (fin_match x rho) t (apply_set b x).
Proof.
  intros Hr HA ED En EG Er Et HF x Hx.
  assert (HDx : IN x D) by (eapply IN_sound_right; [apply EQ_sym; exact ED |exact Hx]).
  destruct (HF x HDx) as (y & Hy & Ey & HX).
  eapply denotes_equal; [|exact Ey].
  eapply recursive_native; [exact IH | |exact En |exact EG | |exact Et |exact HX].
  - intro i; dependent elimination i; cbn [fin_match]; [apply HA; exact Hx |apply Hr].
  - change (EQ (Couple x valuation) (Couple x (DC.valuation_code rho))).
    apply Couple_sound_right; exact Er.
Qed.

Lemma typing_native n (G : Ctx nat n) (t : Term nat n) scope context term T :
  EQ scope (numeral n) -> EQ context (DC.context_code G) -> EQ term (DC.term_code t) ->
  holds BT.typing_formula (BT.formula_env H scope context term T) ->
  exists A : Term nat n, EQ T (DC.term_code A) /\ @typ nat RankSorts n G t A.
Proof.
  intros En EG Et HX.
  assert (HT : holds BT.typing_formula
    (BT.formula_env H (numeral n) (DC.context_code G) (DC.term_code t) T)).
  { refine (proj1 (holds_extensional BT.typing_formula _ _ _) HX); intro i.
    do 9 (dependent elimination i as [fzero |fsucc i];
      [cbv [BT.formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination i. }
  apply (BT.original_typing_formula_reconstruct W H HW HO HH) in HT.
  destruct HT as (D & x & A & EGD & Etx & EA & HT).
  apply DC.context_code_injective in EGD; apply DC.term_code_injective in Etx;
    subst D; subst x; exists A; auto.
Qed.

Lemma decoded_family_bound a b D : bounded_family H a b D -> INC (decode a) H.
Proof.
  intros (_ & m & k & Ha & ED & Hb).
  exact (envelope_transitive W H HW HH (decode a) (envelope_decode W H m a HO HH Ha)).
Qed.

Theorem product_step_sound R (IH : recursive_sound R) n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  DR.product_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr HX; destruct HX as (A & HA & B & HB & a & Ha & D & HD & b & Hb &
    ns & Hns & E & HE & HC & RA & RB).
  destruct HC as (Et & Ens & EE & HF & Ev).
  destruct (BT.product_code_inversion t A B Et) as (A' & B' & -> & EA & EB).
  assert (EE' : EQ E (DC.context_code (G & A'))).
  { eapply EQ_tran; [exact EE |apply Couple_sound_right; exact EA]. }
  pose proof (decoded_family_bound a b D HF) as Hdom.
  destruct HF as (_ & m & k & Hrank & ED & Hfamily).
  eapply denotes_equal; [eapply denotes_product with (a := a) (b := apply_set b) |apply EQ_sym; exact Ev].
  - eapply recursive_native; [exact IH |exact Hr |apply EQ_refl |apply EQ_refl |
      apply EQ_refl |exact EA |exact RA].
  - exact (family_native R IH n G rho A' B' a b D ns E (DC.valuation_code rho) B
      Hr Hdom ED Ens EE' (EQ_refl _) EB RB).
  - apply GD.decoded_graph_extensional.
Qed.

Theorem lambda_step_sound R (IH : recursive_sound R) n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  DR.lambda_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr HX; destruct HX as (A & HA & body & Hbody & B & HB & a & Ha & D & HD & b & Hb &
    g & Hg & ns & Hns & E & HE & HC & RA & RB & Rbody).
  destruct HC as (Et & Ens & EE & HT & HF & Hg' & Hgvalues & Ev).
  destruct (lambda_code_inversion t A body Et) as (A' & body' & -> & EA & Ebody).
  assert (EE' : EQ E (DC.context_code (G & A'))).
  { eapply EQ_tran; [exact EE |apply Couple_sound_right; exact EA]. }
  destruct (typing_native (S n) (G & A') body' ns E body B Ens EE' Ebody HT) as (B' & EB & TB).
  pose proof (decoded_family_bound a b D HF) as Hdom.
  destruct HF as (_ & m & k & Hrank & ED & Hfamily).
  eapply denotes_equal; [eapply denotes_lambda with (B := B') (a := a) (b := apply_set b)
    (body := apply_set g) |apply EQ_sym; exact Ev].
  - exact TB.
  - eapply recursive_native; [exact IH |exact Hr |apply EQ_refl |apply EQ_refl |
      apply EQ_refl |exact EA |exact RA].
  - exact (family_native R IH n G rho A' B' a b D ns E (DC.valuation_code rho) B
      Hr Hdom ED Ens EE' (EQ_refl _) EB RB).
  - exact (family_native R IH n G rho A' body' a g D ns E (DC.valuation_code rho) body
      Hr Hdom ED Ens EE' (EQ_refl _) Ebody Rbody).
  - apply GD.decoded_graph_extensional.
  - apply GD.applied_graph_extensional.
Qed.

Theorem application_step_sound R (IH : recursive_sound R) n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  DR.application_step H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr HX; destruct HX as (f & Hf & x & Hx & A & HA & B & HB & P & HP &
    a & Ha & D & HD & b & Hb & u & Hu & y & Hy & ns & Hns & E & HE & HC & RA & RB & Rf & Rx).
  destruct HC as (Et & EP & Ens & EE & HT & HF & Ev).
  destruct (application_code_inversion t f x Et) as (f' & x' & -> & Ef & Ex).
  destruct (typing_native n G f' (numeral n) (DC.context_code G) f P
    (EQ_refl _) (EQ_refl _) Ef HT) as (P' & EP' & TP).
  assert (EPP : EQ (DC.term_code P') (BW.node (numeral 1) A B)).
  { eapply EQ_tran; [apply EQ_sym; exact EP' |exact EP]. }
  destruct (BT.product_code_inversion P' A B EPP) as (A' & B' & -> & EA & EB).
  assert (EE' : EQ E (DC.context_code (G & A'))).
  { eapply EQ_tran; [exact EE |apply Couple_sound_right; exact EA]. }
  pose proof (decoded_family_bound a b D HF) as Hdom.
  destruct HF as (_ & m & k & Hrank & ED & Hfamily).
  eapply denotes_equal; [eapply denotes_application with (A := A') (B := B') (a := a)
    (b := apply_set b) (f := u) (x := y) |apply EQ_sym; exact Ev].
  - exact TP.
  - eapply recursive_native; [exact IH |exact Hr |apply EQ_refl |apply EQ_refl |
      apply EQ_refl |exact EA |exact RA].
  - exact (family_native R IH n G rho A' B' a b D ns E (DC.valuation_code rho) B
      Hr Hdom ED Ens EE' (EQ_refl _) EB RB).
  - apply GD.decoded_graph_extensional.
  - eapply recursive_native; [exact IH |exact Hr |apply EQ_refl |apply EQ_refl |
      apply EQ_refl |exact Ef |exact Rf].
  - eapply recursive_native; [exact IH |exact Hr |apply EQ_refl |apply EQ_refl |
      apply EQ_refl |exact Ex |exact Rx].
Qed.

Theorem cases_sound R (IH : recursive_sound R) n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  DR.step_cases H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr [_ [HU|[HX|[HP|[HL|HA]]]]].
  - exact (DL.sort_leaf_sound H s G rho t v HU).
  - exact (DL.variable_leaf_sound W H HW HO HH s G rho t v Hr HX).
  - exact (product_step_sound R IH n G rho t v Hr HP).
  - exact (lambda_step_sound R IH n G rho t v Hr HL).
  - exact (application_step_sound R IH n G rho t v Hr HA).
Qed.

Lemma cases_extensional R n G rho t v n' G' rho' t' v' :
  IN n H -> IN G H -> IN rho H -> IN n' H -> IN G' H -> IN rho' H ->
  EQ n n' -> EQ G G' -> EQ rho rho' -> EQ t t' -> EQ v v' ->
  (DR.step_cases H s R n G rho t v <-> DR.step_cases H s R n' G' rho' t' v').
Proof.
  intros Hn HG Hr Hn' HG' Hr' En EG Er Et Ev.
  set (r := DR.cases_env H s n G rho t v).
  set (r' := DR.cases_env H s n' G' rho' t' v').
  assert (EP : model_parameters H s r (fun i => DR.up 5 i)) by (intro i; reflexivity).
  assert (EP' : model_parameters H s r' (fun i => DR.up 5 i)) by (intro i; reflexivity).
  pose proof (DR.cases_correct W H s HW HO HH HS classical_logic comparison gap choice
    r (fun i => DR.up 5 i) v4 v3 v2 v1 v0 R EP Hn HG Hr) as E1.
  pose proof (DR.cases_correct W H s HW HO HH HS classical_logic comparison gap choice
    r' (fun i => DR.up 5 i) v4 v3 v2 v1 v0 R EP' Hn' HG' Hr') as E2.
  eapply iff_trans; [apply iff_sym; exact E1 |].
  eapply iff_trans; [|exact E2].
  apply BC.rule_extensional; [|apply EQ_refl]; intro i.
  do 5 (dependent elimination i as [fzero |fsucc i];
    [cbv [r r' DR.cases_env fin_match eq_rect]; assumption |]); apply EQ_refl.
Qed.

Lemma step_native R n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  BC.step DR.rule (parameters H s) R (DC.judgment_code G rho t v) ->
  DR.step_cases H s R (numeral n) (DC.context_code G) (DC.valuation_code rho) (DC.term_code t) v.
Proof.
  intros Hr HX; apply (DR.step_correct W H s HW HO HH HS classical_logic comparison gap choice) in HX.
  destruct HX as (ns & Hns & E & HE & r & Hrb & u & Hu & w & Hw & Ej & HC).
  pose proof (node_injective ns (numeral n) E (DC.context_code G) r (DC.valuation_code rho)
    u (DC.term_code t) w v (EQ_sym _ _ Ej)) as (En & EG & Er & Et & Ev).
  apply (proj1 (cases_extensional R ns E r u w (numeral n) (DC.context_code G)
    (DC.valuation_code rho) (DC.term_code t) v (omega_subset_envelope W H HO HH ns Hns)
    HE Hrb (DC.numeral_bound W H HO HH n) (DC.context_code_bound W H HW HO HH G)
    (DC.valuation_code_bound W H HW HO HH rho Hr) En EG Er Et Ev)); exact HC.
Qed.

Lemma step_equal R j j' : EQ j j' ->
  BC.step DR.rule (parameters H s) R j -> BC.step DR.rule (parameters H s) R j'.
Proof.
  intros E HX; unfold BC.step in *.
  refine (proj1 (BC.rule_extensional DR.rule _ _ R R _ (EQ_refl _)) HX).
  intro i; dependent elimination i; [exact E |apply EQ_refl].
Qed.

(** This unrestricted native predicate is used only in the Ens comparison
    proof. No claim of its bounded definability is made or needed here. *)
Definition reference_predicate j := forall n (G : Ctx nat n) (rho : Fin n -> Ens) t v,
  (forall i, IN (rho i) H) -> EQ j (DC.judgment_code G rho t v) ->
  Denotation.denotes H s n G rho t v.
Definition reference_set := Comp H reference_predicate.
Lemma reference_extensional x y : reference_predicate x -> EQ x y -> reference_predicate y.
Proof.
  intros HX E n G rho t v Hr Ej; apply HX; [exact Hr |eapply EQ_tran; eassumption].
Qed.
Lemma reference_sound : recursive_sound reference_set.
Proof.
  intros n G rho t v Hr HX.
  exact (IN_Comp_P H _ reference_predicate reference_extensional HX n G rho t v Hr (EQ_refl _)).
Qed.
Lemma reference_closed : BC.closed H DR.rule (parameters H s) reference_set.
Proof.
  intros j Hj HX; apply IN_P_Comp; [exact reference_extensional |exact Hj |].
  intros n G rho t v Hr Ej.
  apply (cases_sound reference_set reference_sound n G rho t v Hr).
  apply step_native; [exact Hr |eapply step_equal; eassumption].
Qed.

Theorem relation_sound n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) -> IN (DC.judgment_code G rho t v) (DR.relation H s) ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr HX; apply (reference_sound n G rho t v Hr).
  exact (DR.relation_minimal H s reference_set (Comp_INC H reference_predicate)
    reference_closed _ HX).
Qed.

Theorem original_denotation_formula_sound n (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) ->
  holds DR.judgment_formula (DR.judgment_env H s (DC.judgment_code G rho t v)) ->
  Denotation.denotes H s n G rho t v.
Proof.
  intros Hr HX; apply (relation_sound n G rho t v Hr).
  exact (proj1 (DR.judgment_formula_correct H s _) HX).
Qed.
End Soundness.

Print Assumptions product_step_sound.
Print Assumptions lambda_step_sound.
Print Assumptions application_step_sound.
Print Assumptions cases_sound.
Print Assumptions cases_extensional.
Print Assumptions step_native.
Print Assumptions reference_closed.
Print Assumptions relation_sound.
Print Assumptions original_denotation_formula_sound.
End BoundedDenotationSoundness.
