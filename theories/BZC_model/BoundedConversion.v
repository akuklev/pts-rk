(** Bounded conversion for ORIGINAL annotated terms. Counted forward paths
    reconstruct native intermediate terms, rather than assuming that an
    arbitrary transitive closure contains only scoped syntax. Original
    confluence then gives exactly DefEq.def_equiv via a common reduct. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax AbstractRewriting Reduction DefEq.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening
  BoundedReduction.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedConversion.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.
Module BW := BoundedWeakening.BoundedWeakening.
Module BR := BoundedReduction.BoundedReduction.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Abbreviation v8 := (fsucc v7).

(** Case environment: target, source, length, H, omega, Power H, zero. *)
Definition cases_env H k t u := fin_match u (fin_match t (fin_match k
  (BR.reduction_params H))).
Definition path_cases : BC.Rule 7 :=
  BC.either (BC.guard (conj (emptyF v2) (equal v1 v0)))
    (BC.some v4 (BC.both (BC.guard (singletonF v3 v0))
      (BC.some v4 (BC.both
        (BC.guard (rename_formula
          (fin_match v0 (fin_match v3 (fin_match v5 (fin_match v6 (fin_match v7
            (fin_match v8 (fun z : Fin 0 => match z with end))))))) BR.reduction_formula))
        (BW.recursive_at v5 v1 v0 v2))))).
Definition path_step H R k t u :=
  (EQ k Vide /\ EQ t u) \/
  exists p, IN p omega_codes /\ EQ k (Sing p) /\ exists v, IN v H /\
    IN (Couple t v) (BR.reduction_relation H) /\
    IN (BW.node p v u) H /\ IN (BW.node p v u) R.

Lemma path_cases_correct H k t u R :
  BC.rule_holds path_cases (cases_env H k t u) R <-> path_step H R k t u.
Proof.
  unfold path_cases; cbn [BC.rule_holds holds].
  setoid_rewrite empty_correct; setoid_rewrite singleton_correct;
    setoid_rewrite BW.recursive_at_correct; setoid_rewrite holds_rename.
  assert (E : forall p v,
    holds BR.reduction_formula
      (fun i => fin_match v (fin_match p (cases_env H k t u))
        ((fin_match v0 (fin_match v3 (fin_match v5 (fin_match v6 (fin_match v7
          (fin_match v8 (fun z : Fin 0 => match z with end))))))) i)) <->
    IN (Couple t v) (BR.reduction_relation H)).
  { intros; rewrite <- BR.reduction_formula_graph; apply holds_extensional.
    intro z; do 6 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z. }
  setoid_rewrite E; cbv [path_step cases_env BR.reduction_params fin_match eq_rect]; reflexivity.
Qed.

Definition path_rule : BC.Rule 5 :=
  BC.some v2 (BC.some v2 (BC.some v3
    (BC.both (BC.guard (BW.nodeF v3 v2 v1 v0))
      (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v4
        (fin_match v5 (fin_match v6 (fin_match v7
          (fun z : Fin 0 => match z with end)))))))) path_cases)))).
Definition path_relation H := BC.least H path_rule (BR.reduction_params H).
Lemma path_cases_ext H k t u k' t' u' R : EQ k k' -> EQ t t' -> EQ u u' ->
  (BC.rule_holds path_cases (cases_env H k t u) R <->
    BC.rule_holds path_cases (cases_env H k' t' u') R).
Proof.
  intros Ek Et Eu; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [cases_env BR.reduction_params fin_match eq_rect]; auto using EQ_refl |]);
      dependent elimination z.
Qed.
Lemma path_step_correct H R k t u :
  BC.step path_rule (BR.reduction_params H) R (BW.node k t u) <->
  IN k omega_codes /\ IN t H /\ IN u H /\ BC.rule_holds path_cases (cases_env H k t u) R.
Proof.
  unfold BC.step, path_rule; cbn [BC.rule_holds]; setoid_rewrite BW.node_formula_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [BR.reduction_params fin_match eq_rect]; split.
  - intros [k' [Hk [t' [Ht [u' [Hu [E HC]]]]]]].
    destruct (BW.node_injective _ _ _ _ _ _ E) as [Ek [Et Eu]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (path_cases_ext H k t u k' t' u' R Ek Et Eu)).
    refine (proj1 (BC.rule_extensional path_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Ht [Hu HC]]]; exists k; split; [exact Hk |].
    exists t; split; [exact Ht |]. exists u; split; [exact Hu |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional path_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma path_relation_unfold H k t u :
  IN (BW.node k t u) (path_relation H) <->
  IN (BW.node k t u) H /\ IN k omega_codes /\ IN t H /\ IN u H /\
    path_step H (path_relation H) k t u.
Proof.
  unfold path_relation at 1; rewrite BW.least_unfold, path_step_correct, path_cases_correct; reflexivity.
Qed.

Theorem path_relation_sound H k {n} (t : Term nat n) u :
  IN (BW.node (numeral k) (DC.term_code t) u) (path_relation H) ->
  exists t' : Term nat n, EQ u (DC.term_code t') /\ RTC (step nat n) t t'.
Proof.
  revert t u; induction k as [|k IH]; intros t u HX;
    apply path_relation_unfold in HX as [_ [_ [_ [_ HC]]]].
  - destruct HC as [[_ Eu]|[p [_ [Ek _]]]];
      [exists t; split; [apply EQ_sym; exact Eu |constructor] |].
    destruct (not_EQ_Vide_Sing p Ek).
  - destruct HC as [[Ek _]|[p [_ [Ek [v [_ [HS [_ HR]]]]]]]];
      [destruct (not_EQ_Sing_Vide (numeral k) Ek) |].
    apply EQ_Sing_EQ in Ek.
    destruct (BR.reduction_relation_sound H t v HS) as [t1 [Ev Ht1]].
    assert (HR' : IN (BW.node (numeral k) (DC.term_code t1) u) (path_relation H)).
    { eapply IN_sound_left; [apply BW.node_congruent;
        [apply EQ_sym; exact Ek |exact Ev |apply EQ_refl] |exact HR]. }
    destruct (IH t1 u HR') as [t' [Eu Ht']]. exists t'; split; [exact Eu |].
    eapply rtc_step; [exact Ht1 |exact Ht'].
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem path_relation_complete {n} (t t' : Term nat n) :
  RTC (step nat n) t t' ->
  exists k, IN (BW.node (numeral k) (DC.term_code t) (DC.term_code t')) (path_relation H).
Proof.
  intro HP; induction HP as [t|t t1 t' HS HP [k IH]].
  - exists 0; apply path_relation_unfold.
    split; [apply (BW.node_bound W H HW HH);
      [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
        apply (DC.term_code_bound W H HW HO HH)] |].
    split; [apply numeral_in_omega |]; split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; [apply (DC.term_code_bound W H HW HO HH) |]. left; split; apply EQ_refl.
  - exists (S k); apply path_relation_unfold.
    split; [apply (BW.node_bound W H HW HH);
      [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
        apply (DC.term_code_bound W H HW HO HH)] |].
    split; [apply numeral_in_omega |]; split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; [apply (DC.term_code_bound W H HW HO HH) |].
    right; exists (numeral k); split; [apply numeral_in_omega |]. split; [apply EQ_refl |].
    exists (DC.term_code t1); split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; [exact (BR.reduction_relation_complete W H HW HO HH t t1 HS) |].
    split; [|exact IH]; apply (BW.node_bound W H HW HH);
      [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
        apply (DC.term_code_bound W H HW HO HH)].
Qed.
End Envelope.

(** Free environment: target, source, H, omega, Power H, zero. *)
Definition path_certificate : Formula 7 := BW.least_setF path_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6
    (fun z : Fin 0 => match z with end))))) v3 v5 v0.
Definition path_formula : Formula 6 :=
  ex v4 (conj path_certificate (ex v4 (BW.node_memberF v1 v0 v3 v2))).
Lemma path_certificate_correct H t u D :
  holds path_certificate (fin_match D (BR.cases_env H t u)) <-> EQ D (path_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 4 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem path_formula_graph H t u :
  holds path_formula (BR.cases_env H t u) <->
  exists k, IN (BW.node (numeral k) t u) (path_relation H).
Proof.
  unfold path_formula; cbn [holds]; split.
  - intros [D [_ [ED [k [Hk HX]]]]]; apply path_certificate_correct in ED;
      apply BW.node_member_correct in HX.
    apply omega_membership in Hk as [i Ei]; exists i.
    eapply IN_sound_left; [apply BW.node_congruent; [exact Ei |apply EQ_refl |apply EQ_refl] |].
    eapply IN_sound_right; [exact ED |exact HX].
  - intros [k HX]; exists (path_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply path_certificate_correct, EQ_refl |].
    exists (numeral k); split; [apply numeral_in_omega |apply BW.node_member_correct; exact HX].
Qed.
Theorem original_path_formula_output_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t : Term nat n) u :
  holds path_formula (BR.cases_env H (DC.term_code t) u) <->
  exists t' : Term nat n, EQ u (DC.term_code t') /\ RTC (step nat n) t t'.
Proof.
  rewrite path_formula_graph; split.
  - intros [k HX]; exact (path_relation_sound H k t u HX).
  - intros [t' [Eu HP]]; destruct (path_relation_complete W H HW HO HH t t' HP) as [k HX].
    exists k; eapply IN_sound_left; [apply BW.node_congruent;
      [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact Eu] |exact HX].
Qed.

Definition conversion_formula : Formula 6 := ex v2
  (conj (rename_formula
    (fin_match v0 (fin_match v2 (fin_match v3 (fin_match v4 (fin_match v5
      (fin_match v6 (fun z : Fin 0 => match z with end))))))) path_formula)
    (rename_formula
      (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4 (fin_match v5
        (fin_match v6 (fun z : Fin 0 => match z with end))))))) path_formula)).
Lemma conversion_formula_graph H t u :
  holds conversion_formula (BR.cases_env H t u) <->
  exists v, IN v H /\ holds path_formula (BR.cases_env H t v) /\
    holds path_formula (BR.cases_env H u v).
Proof.
  unfold conversion_formula; cbn [holds]; setoid_rewrite holds_rename.
  assert (ET : forall v,
    holds path_formula
      (fun i => fin_match v (BR.cases_env H t u)
        ((fin_match v0 (fin_match v2 (fin_match v3 (fin_match v4 (fin_match v5
          (fin_match v6 (fun z : Fin 0 => match z with end))))))) i)) <->
    holds path_formula (BR.cases_env H t v)).
  { intro v; apply holds_extensional. intro z.
    do 6 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z. }
  assert (EU : forall v,
    holds path_formula
      (fun i => fin_match v (BR.cases_env H t u)
        ((fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4 (fin_match v5
          (fin_match v6 (fun z : Fin 0 => match z with end))))))) i)) <->
    holds path_formula (BR.cases_env H u v)).
  { intro v; apply holds_extensional. intro z.
    do 6 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z. }
  split.
  - intros [v [Hv [HT HU]]]; exists v; split; [exact Hv |].
    split; [apply (proj1 (ET v)); exact HT |apply (proj1 (EU v)); exact HU].
  - intros [v [Hv [HT HU]]]; exists v; split; [exact Hv |].
    split; [apply (proj2 (ET v)); exact HT |apply (proj2 (EU v)); exact HU].
Qed.

Theorem original_conversion_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t u : Term nat n) :
  holds conversion_formula (BR.cases_env H (DC.term_code t) (DC.term_code u)) <->
  def_equiv nat n t u.
Proof.
  rewrite conversion_formula_graph, def_equiv_prop; split.
  - intros [v [_ [HT HU]]].
    apply (original_path_formula_output_correct W H HW HO HH) in HT as [t' [Et HT]].
    apply (original_path_formula_output_correct W H HW HO HH) in HU as [u' [Eu HU]].
    assert (E : t' = u').
    { apply DC.term_code_injective; eapply EQ_tran; [apply EQ_sym; exact Et |exact Eu]. }
    subst; exists u'; split; assumption.
  - intros [v [HT HU]]; exists (DC.term_code v); split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; apply (original_path_formula_output_correct W H HW HO HH);
      exists v; split; [apply EQ_refl |exact HT |apply EQ_refl |exact HU].
Qed.

Theorem path_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 6 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula path_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions path_cases_correct.
Print Assumptions path_relation_sound.
Print Assumptions path_relation_complete.
Print Assumptions path_formula_graph.
Print Assumptions original_path_formula_output_correct.
Print Assumptions conversion_formula_graph.
Print Assumptions original_conversion_formula_correct.
Print Assumptions path_candidate_exists_in_BZC.
End BoundedConversion.
