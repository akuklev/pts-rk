(** Positive bounded least closure for ORIGINAL Context.index. Contexts retain
    the existing annotated term codes. Each lookup step performs original
    shift, including shifts of every enclosing declaration. No supplied
    lookup table or replacement typing judgment is used. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedContextLookup.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.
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

(** Case environment: result, context, index, H, omega, shift relation, zero. *)
Definition lookup_cases : BC.Rule 7 :=
  BC.some v3 (BC.some v4
    (BC.both (BC.guard (coupleF v3 v1 v0))
      (BC.either
        (BC.guard (conj (emptyF v4) (BW.node_memberF v7 v8 v0 v2)))
        (BC.some v6 (BC.some v6
          (BC.both (BC.guard (singletonF v6 v1))
            (BC.both (BW.recursive_at v7 v1 v3 v0)
              (BC.guard (BW.node_memberF v9 v10 v0 v4))))))))).
Definition case_env H S Z i G u := fin_match u (fin_match G (fin_match i
  (fin_match H (fin_match omega_codes (fin_match S
    (fin_match Z (fun z : Fin 0 => match z with end))))))).

Lemma lookup_cases_correct H S Z i G u R :
  BC.rule_holds lookup_cases (case_env H S Z i G u) R <->
  exists D, IN D H /\ exists A, IN A H /\ EQ G (Couple D A) /\
    ((EQ i Vide /\ IN (BW.node Z A u) S) \/
     exists j, IN j omega_codes /\ exists v, IN v H /\
       EQ i (Sing j) /\ (IN (BW.node j D v) H /\ IN (BW.node j D v) R) /\
         IN (BW.node Z v u) S).
Proof.
  unfold lookup_cases; cbn [BC.rule_holds holds].
  setoid_rewrite couple_correct; setoid_rewrite empty_correct;
    setoid_rewrite singleton_correct; setoid_rewrite BW.node_member_correct;
    setoid_rewrite BW.recursive_at_correct; cbv [case_env fin_match eq_rect]; reflexivity.
Qed.

(** Root environment: judgment, H, omega, shift relation, zero. *)
Definition lookup_rule : BC.Rule 5 :=
  BC.some v2 (BC.some v2 (BC.some v3
    (BC.both (BC.guard (BW.nodeF v3 v2 v1 v0))
      (BW.rename_rule
        (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v4
          (fin_match v5 (fin_match v6 (fin_match v7
            (fun z : Fin 0 => match z with end)))))))) lookup_cases)))).
Definition lookup_params H S Z := fin_match H (fin_match omega_codes
  (fin_match S (fin_match Z (fun z : Fin 0 => match z with end)))).
Definition lookup_relation H S Z := BC.least H lookup_rule (lookup_params H S Z).
Definition context_lookup H := lookup_relation H (BW.term_relation H) Vide.

Lemma lookup_cases_ext H S Z i G u i' G' u' R :
  EQ i i' -> EQ G G' -> EQ u u' ->
  (BC.rule_holds lookup_cases (case_env H S Z i G u) R <->
   BC.rule_holds lookup_cases (case_env H S Z i' G' u') R).
Proof.
  intros Ei EG Eu; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [case_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Lemma lookup_step_correct H S Z R i G u :
  BC.step lookup_rule (lookup_params H S Z) R (BW.node i G u) <->
  IN i omega_codes /\ IN G H /\ IN u H /\
    BC.rule_holds lookup_cases (case_env H S Z i G u) R.
Proof.
  unfold BC.step, lookup_rule; cbn [BC.rule_holds].
  setoid_rewrite BW.node_formula_correct; setoid_rewrite BW.rename_rule_correct.
  cbv [lookup_params fin_match eq_rect]; split.
  - intros [i' [Hi [G' [HG [u' [Hu [E HC]]]]]]].
    destruct (BW.node_injective _ _ _ _ _ _ E) as [Ei [EG Eu]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ei |exact Hi] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact EG |exact HG] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (lookup_cases_ext H S Z i G u i' G' u' R Ei EG Eu)).
    refine (proj1 (BC.rule_extensional lookup_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Hi [HG [Hu HC]]]. exists i; split; [exact Hi |].
    exists G; split; [exact HG |]. exists u; split; [exact Hu |].
    split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional lookup_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.

Lemma lookup_relation_unfold H S Z i G u :
  IN (BW.node i G u) (lookup_relation H S Z) <->
  IN (BW.node i G u) H /\ IN i omega_codes /\ IN G H /\ IN u H /\
    BC.rule_holds lookup_cases (case_env H S Z i G u) (lookup_relation H S Z).
Proof.
  unfold lookup_relation at 1; rewrite BW.least_unfold, lookup_step_correct; reflexivity.
Qed.

Theorem context_lookup_sound H {n} (G : Ctx nat n) (i : Fin n) u :
  IN (BW.node (numeral (DC.fin_index i)) (DC.context_code G) u) (context_lookup H) ->
  EQ u (DC.term_code (Context.index G i)).
Proof.
  revert i u; induction G as [|n G IH A]; intros i u; [dependent elimination i |].
  intro HX; apply lookup_relation_unfold in HX as [_ [_ [_ [_ HC]]]].
  apply lookup_cases_correct in HC as [D [_ [B [_ [EG HC]]]]].
  pose proof (Couple_inj_left _ _ _ _ EG) as ED.
  pose proof (Couple_inj_right _ _ _ _ EG) as EA.
  dependent elimination i as [fzero | fsucc i]; cbn [DC.fin_index] in HC.
  - destruct HC as [[_ HS]|[j [_ [v [_ [Ei _]]]]]];
      [|destruct (not_EQ_Vide_Sing j Ei)].
    assert (HW : IN (BW.node (numeral 0) (DC.term_code A) u) (BW.term_relation H)).
    { eapply IN_sound_left; [apply BW.node_congruent;
        [apply EQ_refl |apply EQ_sym; exact EA |apply EQ_refl] |exact HS]. }
    exact (BW.term_relation_sound H A 0 u HW).
  - destruct HC as [[Ei _]|[j [_ [v [_ [Ei [[_ HR] HS]]]]]]];
      [destruct (not_EQ_Sing_Vide (numeral (DC.fin_index i)) Ei) |].
    apply EQ_Sing_EQ in Ei.
    assert (HR' : IN (BW.node (numeral (DC.fin_index i)) (DC.context_code G) v)
      (context_lookup H)).
    { eapply IN_sound_left; [apply BW.node_congruent;
        [apply EQ_sym; exact Ei |apply EQ_sym; exact ED |apply EQ_refl] |exact HR]. }
    pose proof (IH i v HR') as EV.
    assert (HW : IN (BW.node (numeral 0) (DC.term_code (Context.index G i)) u)
      (BW.term_relation H)).
    { eapply IN_sound_left; [apply BW.node_congruent;
        [apply EQ_refl |exact EV |apply EQ_refl] |exact HS]. }
    exact (BW.term_relation_sound H (Context.index G i) 0 u HW).
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem context_lookup_complete {n} (G : Ctx nat n) (i : Fin n) :
  IN (BW.node (numeral (DC.fin_index i)) (DC.context_code G)
    (DC.term_code (Context.index G i))) (context_lookup H).
Proof.
  revert i; induction G as [|n G IH A]; intro i; [dependent elimination i |].
  apply lookup_relation_unfold.
  split; [apply (BW.node_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH) |
     apply (DC.term_code_bound W H HW HO HH)] |].
  split; [apply numeral_in_omega |].
  split; [apply (DC.context_code_bound W H HW HO HH) |].
  split; [apply (DC.term_code_bound W H HW HO HH) |].
  apply lookup_cases_correct; exists (DC.context_code G); split;
    [apply (DC.context_code_bound W H HW HO HH) |].
  exists (DC.term_code A); split; [apply (DC.term_code_bound W H HW HO HH) |].
  split; [apply EQ_refl |]. dependent elimination i as [fzero | fsucc i].
  - left; split; [apply EQ_refl |]. apply (BW.term_relation_complete W H HW HO HH A 0).
  - right; exists (numeral (DC.fin_index i)); split; [apply numeral_in_omega |].
    exists (DC.term_code (Context.index G i)); split;
      [apply (DC.term_code_bound W H HW HO HH) |].
    split; [apply EQ_refl |]. split.
    + split; [apply (BW.node_bound W H HW HH);
        [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH) |
          apply (DC.term_code_bound W H HW HO HH)] |apply IH].
    + apply (BW.term_relation_complete W H HW HO HH (Context.index G i) 0).
Qed.

Theorem context_lookup_correct {n} (G : Ctx nat n) (i : Fin n) u :
  IN (BW.node (numeral (DC.fin_index i)) (DC.context_code G) u) (context_lookup H) <->
  EQ u (DC.term_code (Context.index G i)).
Proof.
  split; [apply context_lookup_sound |]. intro E; eapply IN_sound_left.
  - apply BW.node_congruent; [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E].
  - apply context_lookup_complete.
Qed.
End Envelope.

(** Each auxiliary relation is quantified in Power H and certified as its
    specified least closure. Zero is the existing empty-set code. *)
Definition index_certificate : Formula 8 := BW.least_setF BW.index_rule
  (fin_match v4 (fin_match v5 (fun z : Fin 0 => match z with end))) v4 v6 v0.
Definition shift_certificate : Formula 9 := BW.least_setF BW.term_rule
  (fin_match v5 (fin_match v6 (fin_match v1
    (fun z : Fin 0 => match z with end)))) v5 v7 v0.
Definition lookup_certificate : Formula 10 := BW.least_setF lookup_rule
  (fin_match v6 (fin_match v7 (fin_match v1 (fin_match v9
    (fun z : Fin 0 => match z with end))))) v6 v8 v0.
Definition context_lookup_formula : Formula 7 :=
  ex v5 (conj index_certificate
    (ex v6 (conj shift_certificate
      (ex v7 (conj lookup_certificate (BW.node_memberF v0 v5 v4 v3)))))).
Definition formula_env H i G u := fin_match u (fin_match G (fin_match i
  (fin_match H (fin_match omega_codes (fin_match (Power H)
    (fin_match Vide (fun z : Fin 0 => match z with end))))))).

Lemma index_certificate_correct H i G u I :
  holds index_certificate (fin_match I (formula_env H i G u)) <-> EQ I (BW.index_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 2 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]);
    dependent elimination z.
Qed.
Lemma shift_certificate_correct H i G u I S :
  holds shift_certificate (fin_match S (fin_match I (formula_env H i G u))) <->
  EQ S (BC.least H BW.term_rule (BW.operation_params H I)).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 3 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]);
    dependent elimination z.
Qed.
Lemma lookup_certificate_correct H i G u I S R :
  holds lookup_certificate (fin_match R (fin_match S (fin_match I (formula_env H i G u)))) <->
  EQ R (lookup_relation H S Vide).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 4 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]);
    dependent elimination z.
Qed.

Lemma lookup_params_ext H S : EQ S (BW.term_relation H) ->
  EQ (lookup_relation H S Vide) (context_lookup H).
Proof.
  intro E; apply BW.least_params_ext; intro z.
  do 4 (dependent elimination z as [fzero | fsucc z];
    [cbv [lookup_params fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Theorem context_lookup_formula_graph H i G u :
  holds context_lookup_formula (formula_env H i G u) <->
  IN (BW.node i G u) (context_lookup H).
Proof.
  unfold context_lookup_formula; cbn [holds]; split.
  - intros [I [_ [EI [S [_ [ES [R [_ [ER HR]]]]]]]]].
    apply index_certificate_correct in EI; apply shift_certificate_correct in ES;
      apply lookup_certificate_correct in ER; apply BW.node_member_correct in HR.
    assert (ES' : EQ S (BW.term_relation H)).
    { eapply EQ_tran; [exact ES |apply BW.operation_params_ext; exact EI]. }
    eapply IN_sound_right; [apply lookup_params_ext; exact ES' |].
    eapply IN_sound_right; [exact ER |exact HR].
  - intro HR; exists (BW.index_relation H); split;
      [apply INC_IN_Power, BC.least_bound |].
    split; [apply index_certificate_correct, EQ_refl |].
    exists (BW.term_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply shift_certificate_correct, EQ_refl |].
    exists (context_lookup H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply lookup_certificate_correct, EQ_refl |apply BW.node_member_correct; exact HR].
Qed.

Theorem original_context_lookup_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (G : Ctx nat n) (i : Fin n) u :
  holds context_lookup_formula (formula_env H (numeral (DC.fin_index i)) (DC.context_code G) u) <->
  EQ u (DC.term_code (Context.index G i)).
Proof. rewrite context_lookup_formula_graph; apply (context_lookup_correct W H HW HO HH). Qed.

Theorem lookup_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 6 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula lookup_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions lookup_cases_correct.
Print Assumptions lookup_step_correct.
Print Assumptions context_lookup_sound.
Print Assumptions context_lookup_complete.
Print Assumptions context_lookup_correct.
Print Assumptions context_lookup_formula_graph.
Print Assumptions original_context_lookup_formula_correct.
Print Assumptions lookup_candidate_exists_in_BZC.
End BoundedContextLookup.
