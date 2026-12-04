(** Bounded semantic validity for the ORIGINAL contexts and valuations.
    This is an Ens agreement theorem, not internal material soundness. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrkModel Require Import CodeUniverses CountableCodes CardinalHierarchy
  CodeHierarchyBounds HierarchyBounds SuppliedHierarchy CardinalClassification
  CountableDichotomy GlobalCodeChoice GlobalOperations BoundedModelData Denotation
  InterpretedContexts ModelSoundness BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import GraphDenotation DenotationCoding BoundedClosure
  BoundedWeakening BoundedScoping BoundedDenotationRules BoundedDenotationSoundness
  BoundedDenotation BoundedDenotationInterface.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedSemanticValidity.
Module DI := BoundedDenotationInterface.BoundedDenotationInterface.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Module DS := BoundedDenotationSoundness.BoundedDenotationSoundness.
Module BD := BoundedDenotation.BoundedDenotation.
Module GD := GraphDenotation.GraphDenotation.
Module DC := DenotationCoding.DenotationCoding.
Module SC := BoundedScoping.BoundedScoping.
Import DR.DG.
Local Abbreviation up := BoundedDenotationRules.BoundedDenotationRules.up.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).

Definition scopesF {q} (p : Fin 14 -> Fin q) n G rho :=
  conj (DR.scopedF SC.context_formula p n G) (DR.scopedF SC.valuation_formula p n rho).
Definition extension_case {q} (p : Fin 14 -> Fin q) n G rho : BC.Rule q :=
  BC.some (p oslot) (BC.some (up 1 (p hslot)) (BC.some (up 2 (p hslot))
    (BC.some (up 3 (p hslot)) (BC.some (up 4 (p hslot)) (BC.some (up 5 (p oslot))
      (BC.both (BC.guard (conj (singletonF (up 6 n) v5)
        (conj (coupleF (up 6 G) v4 v3) (conj (coupleF (up 6 rho) v1 v2)
          (conj (DI.denotationF (fun i => up 6 (p i)) v5 v4 v2 v3 v0)
            (DI.decodedMemberF (fun i => up 6 (p i)) v0 v1))))))
        (BW.recursive_at (up 6 (p hslot)) v5 v4 v2))))))).
Definition cases {q} (p : Fin 14 -> Fin q) n G rho : BC.Rule q :=
  BC.both (BC.guard (scopesF p n G rho))
    (BC.either (BC.guard (conj (emptyF n) (conj (emptyF G) (emptyF rho))))
      (extension_case p n G rho)).
Definition rule : BC.Rule 15 :=
  BC.some (up 1 oslot) (BC.some (up 2 hslot) (BC.some (up 3 hslot)
    (BC.both (BC.guard (BW.nodeF v3 v2 v1 v0))
      (cases (fun i => up 4 i) v2 v1 v0)))).
Definition relation H s := BC.least H rule (parameters H s).
Definition formula_env H s n G rho :=
  fin_match rho (fin_match G (fin_match n (parameters H s))).

Definition extension H s R n G rho :=
  exists p, IN p omega_codes /\ exists D, IN D H /\ exists A, IN A H /\
  exists r, IN r H /\ exists x, IN x H /\ exists a, IN a omega_codes /\
    (EQ n (Sing p) /\ EQ G (Couple D A) /\ EQ rho (Couple x r) /\
      IN (BF.node p D r A a) (DR.relation H s) /\ IN x (decode a)) /\
    IN (BW.node p D r) H /\ IN (BW.node p D r) R.
Definition step_cases H s R n G rho :=
  (holds SC.context_formula (SC.formula_env H n G) /\
   holds SC.valuation_formula (SC.formula_env H n rho)) /\
  ((EQ n Vide /\ EQ G Vide /\ EQ rho Vide) \/ extension H s R n G rho).

Section RuleCorrectness.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma extension_case_correct {q} (r : Fin q -> Ens) p n G rho R :
  model_parameters H s r p ->
  (BC.rule_holds (extension_case p n G rho) r R <-> extension H s R (r n) (r G) (r rho)).
Proof.
  intro EP; unfold extension_case; cbn [BC.rule_holds holds];
    setoid_rewrite singleton_correct; setoid_rewrite couple_correct;
    setoid_rewrite BW.recursive_at_correct.
  cbv [up fin_match eq_rect]; rewrite (EP oslot), (EP hslot).
  unfold extension.
  apply DR.bounded_exists_congr; intros p' Hp.
  apply DR.bounded_exists_congr; intros D HD.
  apply DR.bounded_exists_congr; intros A HA.
  apply DR.bounded_exists_congr; intros r' Hr.
  apply DR.bounded_exists_congr; intros x Hx.
  apply DR.bounded_exists_congr; intros a Ha.
  set (er := fin_match a (fin_match x (fin_match r' (fin_match A (fin_match D (fin_match p' r)))))).
  assert (EPar : model_parameters H s er (fun i => up 6 (p i))) by (intro i; exact (EP i)).
  pose proof (DI.denotation_formula_correct W H HW HO HH s er (fun i => up 6 (p i))
    v5 v4 v2 v3 v0 EPar (omega_subset_envelope W H HO HH p' Hp) HD Hr HA
      (omega_subset_envelope W H HO HH a Ha)) as ED.
  pose proof (DI.decoded_member_correct W H HW HO HH s er (fun i => up 6 (p i)) v0 v1 EPar) as EX.
  cbv [er up fin_match eq_rect] in ED, EX; rewrite ED, EX; tauto.
Qed.
Lemma cases_correct {q} (r : Fin q -> Ens) p n G rho R :
  model_parameters H s r p ->
  (BC.rule_holds (cases p n G rho) r R <-> step_cases H s R (r n) (r G) (r rho)).
Proof.
  intro EP; unfold cases, scopesF; cbn [BC.rule_holds holds].
  rewrite (DR.scoped_instance SC.context_formula H s r p n G EP),
    (DR.scoped_instance SC.valuation_formula H s r p n rho EP).
  setoid_rewrite empty_correct; rewrite (extension_case_correct r p n G rho R EP); reflexivity.
Qed.
Lemma cases_extensional R n G rho n' G' rho' : EQ n n' -> EQ G G' -> EQ rho rho' ->
  (step_cases H s R n G rho <-> step_cases H s R n' G' rho').
Proof.
  intros En EG Er.
  rewrite <- (cases_correct (formula_env H s n G rho) (fun i => up 3 i) v2 v1 v0 R (fun i => eq_refl)),
    <- (cases_correct (formula_env H s n' G' rho') (fun i => up 3 i) v2 v1 v0 R (fun i => eq_refl)).
  apply BC.rule_extensional; [|apply EQ_refl]; intro i.
  do 17 (dependent elimination i as [fzero |fsucc i];
    [cbv [formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination i.
Qed.
Lemma step_correct R n G rho :
  BC.step rule (parameters H s) R (BW.node n G rho) <->
  IN n omega_codes /\ IN G H /\ IN rho H /\ step_cases H s R n G rho.
Proof.
  unfold BC.step, rule; cbn [BC.rule_holds]; setoid_rewrite BW.node_formula_correct.
  cbv [up hslot oslot parameters fin_match eq_rect]; split.
  - intros (n' & Hn & G' & HG & r' & Hr & E & HC).
    apply BW.node_injective in E as [En [EG Er]].
    assert (ES : model_parameters H s (fin_match r' (fin_match G' (fin_match n'
      (fin_match (BW.node n G rho) (parameters H s))))) (fun i => up 4 i)) by (intro i; reflexivity).
    apply (proj1 (cases_correct _ _ v2 v1 v0 R ES)) in HC.
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact EG |exact HG] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Er |exact Hr] |].
    apply (proj2 (cases_extensional R n G rho n' G' r' En EG Er)); exact HC.
  - intros (Hn & HG & Hr & HC); exists n; split; [exact Hn |]; exists G; split; [exact HG |].
    exists rho; split; [exact Hr |]; split; [apply EQ_refl |].
    apply (proj2 (cases_correct _ (fun i => up 4 i) v2 v1 v0 R (fun i => eq_refl))); exact HC.
Qed.
Theorem relation_unfold n G rho : IN (BW.node n G rho) (relation H s) <->
  IN (BW.node n G rho) H /\ IN n omega_codes /\ IN G H /\ IN rho H /\
    step_cases H s (relation H s) n G rho.
Proof. unfold relation at 1; rewrite BW.least_unfold, step_correct; reflexivity. Qed.
End RuleCorrectness.

Definition certificate : Formula 18 :=
  BW.least_setF rule (fun i => up 4 i) (up 4 hslot) (up 4 phslot) v0.
Definition validity_formula : Formula 17 :=
  ex (up 3 phslot) (conj certificate (BW.node_memberF v0 v3 v2 v1)).
Lemma certificate_correct H s n G rho D :
  holds certificate (fin_match D (formula_env H s n G rho)) <-> EQ D (relation H s).
Proof.
  exact (BW.least_set_correct_params rule (fun i => up 4 i) (up 4 hslot) (up 4 phslot) v0
    (fin_match D (formula_env H s n G rho)) (parameters H s) (EQ_refl _) (fun i => EQ_refl _)).
Qed.
Theorem validity_formula_graph H s n G rho :
  holds validity_formula (formula_env H s n G rho) <-> IN (BW.node n G rho) (relation H s).
Proof.
  unfold validity_formula; cbn [holds]; split.
  - intros (D & _ & ED & HX); apply certificate_correct in ED; apply BW.node_member_correct in HX.
    eapply IN_sound_right; [exact ED |exact HX].
  - intro HX; exists (relation H s); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply certificate_correct, EQ_refl |apply BW.node_member_correct; exact HX].
Qed.
Theorem validity_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 16 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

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

Lemma relation_valuation_bound n (G : Ctx nat n) (rho : Fin n -> Ens) :
  IN (BW.node (numeral n) (DC.context_code G) (DC.valuation_code rho)) (relation H s) ->
  forall i, IN (rho i) H.
Proof.
  intro HX; apply (relation_unfold W H s HW HO HH) in HX as (_ & _ & _ & _ & [_ HV] & _).
  apply (SC.original_valuation_formula_correct W H HW HO HH) in HV as (r & Hr & E).
  pose proof (DC.valuation_code_injective rho r E) as Er; intro i.
  eapply IN_sound_left; [apply EQ_sym; exact (Er i) |apply Hr].
Qed.

Theorem relation_sound n (G : Ctx nat n) (rho : Fin n -> Ens) :
  IN (BW.node (numeral n) (DC.context_code G) (DC.valuation_code rho)) (relation H s) ->
  valid_valuation H s G rho.
Proof.
  revert rho; induction G as [|n G IH A]; intros rho HX; [exact I |].
  pose proof (relation_valuation_bound _ _ _ HX) as Hrho.
  apply (relation_unfold W H s HW HO HH) in HX as (_ & _ & _ & _ & _ & HC).
  destruct HC as [[En _]|(p & Hp & D & HD & aT & HT & r & Hr & x & Hx & a & Ha & HE & _ & HR)];
    [destruct (not_EQ_Sing_Vide (numeral n) En) |].
  destruct HE as (En & EG & Er & DD & Hxa).
  apply EQ_Sing_EQ in En.
  pose proof (Couple_inj_left _ _ _ _ EG) as ED.
  pose proof (Couple_inj_right _ _ _ _ EG) as EA.
  pose proof (Couple_inj_left _ _ _ _ Er) as Ex.
  pose proof (Couple_inj_right _ _ _ _ Er) as Er'.
  cbn [valid_valuation]; split.
  - apply IH; eapply IN_sound_left; [apply BW.node_congruent; apply EQ_sym; eassumption |exact HR].
  - exists a; split.
    + apply (DS.relation_sound W H s HW HO HH HS classical_logic comparison gap choice).
      * intro i; apply Hrho.
      * eapply IN_sound_left; [apply DS.node_congruent;
          [apply EQ_sym; exact En |apply EQ_sym; exact ED |apply EQ_sym; exact Er' |
           apply EQ_sym; exact EA |apply EQ_refl] |exact DD].
    + eapply IN_sound_left; [apply EQ_sym; exact Ex |exact Hxa].
Qed.

Theorem relation_complete n (G : Ctx nat n) rho :
  @wf nat RankSorts n G -> valid_valuation H s G rho ->
  IN (BW.node (numeral n) (DC.context_code G) (DC.valuation_code rho)) (relation H s).
Proof.
  intro WG; revert rho; induction WG as [|n G A i WG IH TA]; intros rho HV.
  all: assert (Hrho : forall i, IN (rho i) H).
  1: { intro i; dependent elimination i. }
  2: { assert (WG' : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons; eassumption).
    exact (GD.original_valuation_bound W H s HW HO HH classical_logic comparison gap choice HS
      _ _ rho WG' HV). }
  all: apply (relation_unfold W H s HW HO HH).
  all: split; [apply (BW.node_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH) |
     apply (DC.valuation_code_bound W H HW HO HH); exact Hrho] |].
  all: split; [apply numeral_in_omega |]; split; [apply (DC.context_code_bound W H HW HO HH) |].
  all: split; [apply (DC.valuation_code_bound W H HW HO HH); exact Hrho |].
  all: split; [split;
    [apply (SC.original_context_formula_correct W H HW HO HH); eexists; apply EQ_refl |
     apply (SC.original_valuation_formula_correct W H HW HO HH); exists rho; split; [exact Hrho |apply EQ_refl]] |].
  - left; split; [apply EQ_refl |]; split; apply EQ_refl.
  - destruct HV as [HV [a [DA Hx]]]; right.
    pose proof (ModelSoundness.original_rank_sound W H s HW HO HH classical_logic comparison gap choice HS
      n G (fun j => rho (fsucc j)) A i a WG TA HV DA) as Ha.
    exists (numeral n); split; [apply numeral_in_omega |].
    exists (DC.context_code G); split; [apply (DC.context_code_bound W H HW HO HH) |].
    exists (DC.term_code A); split; [apply (DC.term_code_bound W H HW HO HH) |].
    exists (DC.valuation_code (fun j => rho (fsucc j))); split;
      [apply (DC.valuation_code_bound W H HW HO HH); intro j; apply Hrho |].
    exists (rho fzero); split; [apply Hrho |].
    exists a; split; [apply (universe_subset_omega i); exact Ha |].
    split.
    + split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [|exact Hx].
      exact (BD.relation_complete W H s HW HO HH classical_logic comparison gap choice HS
        n G _ A (𝓤 i) a WG TA HV DA).
    + split.
      * apply (BW.node_bound W H HW HH); [apply (DC.numeral_bound W H HO HH) |
          apply (DC.context_code_bound W H HW HO HH) |
          apply (DC.valuation_code_bound W H HW HO HH); intro j; apply Hrho].
      * apply IH; exact HV.
Qed.

Theorem original_validity_formula_correct n (G : Ctx nat n) rho :
  @wf nat RankSorts n G ->
  (holds validity_formula (formula_env H s (numeral n) (DC.context_code G) (DC.valuation_code rho)) <->
    valid_valuation H s G rho).
Proof.
  intro WG; rewrite validity_formula_graph; split; [apply relation_sound |apply relation_complete; exact WG].
Qed.

Theorem validity_formula_reconstruct n G rho :
  holds validity_formula (formula_env H s (numeral n) G rho) ->
  exists D : Ctx nat n, exists r : Fin n -> Ens,
    EQ G (DC.context_code D) /\ EQ rho (DC.valuation_code r) /\
    (forall i, IN (r i) H) /\ valid_valuation H s D r.
Proof.
  rewrite validity_formula_graph; intro HX.
  pose proof (proj1 (relation_unfold W H s HW HO HH _ _ _) HX) as (_ & _ & _ & _ & [HC HV] & _).
  apply (SC.original_context_formula_correct W H HW HO HH) in HC as [D ED].
  apply (SC.original_valuation_formula_correct W H HW HO HH) in HV as (r & Hr & Er).
  exists D, r; split; [exact ED |]; split; [exact Er |]; split; [exact Hr |].
  apply relation_sound; eapply IN_sound_left; [apply BW.node_congruent; [apply EQ_refl |exact ED |exact Er] |exact HX].
Qed.
End Agreement.

Print Assumptions extension_case_correct.
Print Assumptions step_correct.
Print Assumptions validity_formula_graph.
Print Assumptions validity_candidate_exists_in_BZC.
Print Assumptions relation_sound.
Print Assumptions relation_complete.
Print Assumptions original_validity_formula_correct.
Print Assumptions validity_formula_reconstruct.
End BoundedSemanticValidity.
