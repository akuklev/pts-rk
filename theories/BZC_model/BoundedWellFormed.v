(** Bounded certificate for the ORIGINAL Preservation.wf context judgment.
    Since wf lives in Type, the proposition characterized is its inhabitation.
    Declaration typing uses the complete original-typing certificate. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening
  BoundedScoping BoundedTypingRules BoundedTyping.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedWellFormed.
Module BT := BoundedTyping.BoundedTyping.
Module TR := BoundedTypingRules.BoundedTypingRules.
Import TR.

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

Definition typingF {q} (H O PO PH Z n G t T : Fin q) :=
  rename_formula (fin_match T (fin_match t (fin_match G (fin_match n (fin_match H
    (fin_match O (fin_match PO (fin_match PH (fin_match Z
      (fun z : Fin 0 => match z with end)))))))))) BT.typing_formula.
Lemma typing_instance {q} (r : Fin q -> Ens) H O PO PH Z n G t T :
  holds (typingF H O PO PH Z n G t T) r <->
  holds BT.typing_formula (fin_match (r T) (fin_match (r t) (fin_match (r G)
    (fin_match (r n) (fin_match (r H) (fin_match (r O) (fin_match (r PO)
      (fin_match (r PH) (fin_match (r Z) (fun z : Fin 0 => match z with end)))))))))).
Proof.
  unfold typingF; rewrite holds_rename; apply holds_extensional; intro z.
  do 9 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.

(** Cases use SC.formula_env: context, length, H, omega, Power omega, Power H, zero. *)
Definition wf_cases : BC.Rule 7 :=
  BC.either (BC.guard (conj (emptyF v1) (emptyF v0)))
    (BC.some v3 (BC.some v3 (BC.some v4 (BC.some v6 (BC.some v6
      (BC.both
        (BC.guard (conj (singletonF v6 v4) (conj (coupleF v5 v3 v2)
          (conj (BW.unaryF 0 v0 v1) (typingF v7 v8 v9 v10 v11 v4 v3 v2 v0)))))
        (SC.recursive_pair v7 v4 v3))))))).
Definition wf_step H R n G := (EQ n Vide /\ EQ G Vide) \/
  exists p, IN p omega_codes /\ exists D, IN D H /\ exists A, IN A H /\
  exists l, IN l omega_codes /\ exists U, IN U H /\
    (EQ n (Sing p) /\ EQ G (Couple D A) /\ EQ U (Couple (numeral 0) l) /\
      holds BT.typing_formula (BT.formula_env H p D A U)) /\
    IN (Couple p D) H /\ IN (Couple p D) R.
Lemma wf_cases_correct H n G R :
  BC.rule_holds wf_cases (SC.formula_env H n G) R <-> wf_step H R n G.
Proof.
  unfold wf_cases; cbn [BC.rule_holds holds]; setoid_rewrite empty_correct;
    setoid_rewrite singleton_correct; setoid_rewrite couple_correct;
    setoid_rewrite BW.unary_formula_correct; setoid_rewrite typing_instance;
    setoid_rewrite SC.recursive_pair_correct.
  cbv [wf_step SC.formula_env BT.formula_env params SC.context_params fin_match eq_rect]; reflexivity.
Qed.
Definition wf_rule : BC.Rule 6 :=
  BC.some v2 (BC.some v2 (BC.both (BC.guard (coupleF v2 v1 v0))
    (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4
      (fin_match v5 (fin_match v6 (fin_match v7
        (fun z : Fin 0 => match z with end)))))))) wf_cases))).
Definition wf_relation H := BC.least H wf_rule (params H).
Lemma wf_cases_ext H n G n' G' R : EQ n n' -> EQ G G' ->
  (BC.rule_holds wf_cases (SC.formula_env H n G) R <->
    BC.rule_holds wf_cases (SC.formula_env H n' G') R).
Proof.
  intros En EG; apply BC.rule_extensional; [|apply EQ_refl]; intro z.
  do 7 (dependent elimination z as [fzero |fsucc z];
    [cbv [SC.formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma wf_step_correct H R n G :
  BC.step wf_rule (params H) R (Couple n G) <->
  IN n omega_codes /\ IN G H /\ BC.rule_holds wf_cases (SC.formula_env H n G) R.
Proof.
  unfold BC.step, wf_rule; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [params SC.context_params fin_match eq_rect]; split.
  - intros (n' & Hn & G' & HG & E & HC).
    pose proof (Couple_inj_left _ _ _ _ E) as En; pose proof (Couple_inj_right _ _ _ _ E) as EG.
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact EG |exact HG] |].
    apply (proj2 (wf_cases_ext H n G n' G' R En EG)).
    refine (proj1 (BC.rule_extensional wf_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
  - intros [Hn [HG HC]]; exists n; split; [exact Hn |]; exists G; split; [exact HG |].
    split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional wf_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma wf_relation_unfold H n G :
  IN (Couple n G) (wf_relation H) <->
  IN (Couple n G) H /\ IN n omega_codes /\ IN G H /\ wf_step H (wf_relation H) n G.
Proof. unfold wf_relation at 1; rewrite BW.least_unfold, wf_step_correct, wf_cases_correct; reflexivity. Qed.

Section Agreement.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem wf_relation_reconstruct n G : IN (Couple (numeral n) G) (wf_relation H) ->
  exists D : Ctx nat n, EQ G (DC.context_code D) /\ inhabited (@wf nat RankSorts n D).
Proof.
  revert G; induction n as [|n IH]; intros G HX; apply wf_relation_unfold in HX as (_ & _ & _ & HC).
  - destruct HC as [[_ EG]|(p & _ & D & _ & A & _ & l & _ & U & _ & [En _] & _)];
      [exists ε; split; [exact EG |constructor; constructor] |destruct (not_EQ_Vide_Sing p En)].
  - destruct HC as [[En _]|(p & Hp & D & HD & A & HA & l & Hl & U & HU & HE & _ & HR)];
      [destruct (not_EQ_Sing_Vide (numeral n) En) |].
    destruct HE as (En & EG & EU & HT); apply EQ_Sing_EQ in En.
    assert (HR' : IN (Couple (numeral n) D) (wf_relation H)).
    { eapply IN_sound_left; [apply Couple_sound_left, EQ_sym; exact En |exact HR]. }
    destruct (IH D HR') as (D' & ED & [WD]).
    assert (HT' : holds BT.typing_formula (BT.formula_env H (numeral n) D A U)).
    { refine (proj1 (holds_extensional BT.typing_formula _ _ _) HT); intro z.
      do 9 (dependent elimination z as [fzero |fsucc z];
        [cbv [BT.formula_env params SC.context_params fin_match eq_rect]; auto using EQ_refl, EQ_sym |]);
        dependent elimination z. }
    apply (BT.original_typing_formula_reconstruct W H HW HO HH) in HT'
      as (D'' & a & V & ED' & EA & EV & DT).
    assert (EDD : D'' = D').
    { apply DC.context_code_injective; eapply EQ_tran; [apply EQ_sym; exact ED' |exact ED]. }
    subst D''; apply omega_membership in Hl as [i Ei].
    pose proof (BT.sort_code_agreement V U l i EV EU Ei) as EVi; subst V.
    exists (D' & a); split.
    + eapply EQ_tran; [exact EG |]. eapply EQ_tran;
        [apply Couple_sound_left; exact ED |apply Couple_sound_right; exact EA].
    + constructor; eapply wf_cons; eassumption.
Qed.
Theorem wf_relation_complete n (G : Ctx nat n) :
  @wf nat RankSorts n G -> IN (Couple (numeral n) (DC.context_code G)) (wf_relation H).
Proof.
  intro WG; induction WG as [|n G A i WG IH DT]; apply wf_relation_unfold.
  all: split; [apply (DC.pair_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |]; split; [apply (DC.context_code_bound W H HW HO HH) |].
  - left; split; apply EQ_refl.
  - right; exists (numeral n); split; [apply numeral_in_omega |].
    exists (DC.context_code G); split; [apply (DC.context_code_bound W H HW HO HH) |].
    exists (DC.term_code A); split; [apply (DC.term_code_bound W H HW HO HH) |].
    exists (numeral i); split; [apply numeral_in_omega |].
    exists (@DC.term_code n (𝓤 i)); split; [apply (DC.term_code_bound W H HW HO HH) |].
    split.
    + split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |].
      apply (BT.original_typing_formula_correct W H HW HO HH); exact DT.
    + split; [apply (DC.pair_bound W H HW HH);
        [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH)] |exact IH].
Qed.
End Agreement.

Definition wf_certificate : Formula 8 := BW.least_setF wf_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6 (fin_match v7
    (fun z : Fin 0 => match z with end)))))) v3 v6 v0.
Definition wf_formula : Formula 7 := ex v5 (conj wf_certificate (SC.pair_memberF v0 v2 v1)).
Lemma wf_certificate_correct H n G D :
  holds wf_certificate (fin_match D (SC.formula_env H n G)) <-> EQ D (wf_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]; intro z.
  do 5 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem wf_formula_graph H n G :
  holds wf_formula (SC.formula_env H n G) <-> IN (Couple n G) (wf_relation H).
Proof.
  unfold wf_formula; cbn [holds]; split.
  - intros (D & _ & ED & HX); apply wf_certificate_correct in ED; apply SC.pair_member_correct in HX.
    eapply IN_sound_right; [exact ED |exact HX].
  - intro HX; exists (wf_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply wf_certificate_correct, EQ_refl |apply SC.pair_member_correct; exact HX].
Qed.
Theorem original_wf_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n (G : Ctx nat n) :
  holds wf_formula (SC.formula_env H (numeral n) (DC.context_code G)) <->
  inhabited (@wf nat RankSorts n G).
Proof.
  rewrite wf_formula_graph; split.
  - intro HX; destruct (wf_relation_reconstruct W H HW HO HH n _ HX) as (D & E & WD).
    apply DC.context_code_injective in E; now subst.
  - intros [WG]; exact (wf_relation_complete W H HW HO HH n G WG).
Qed.
Theorem original_wf_formula_reconstruct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n G :
  holds wf_formula (SC.formula_env H (numeral n) G) <->
  exists D : Ctx nat n, EQ G (DC.context_code D) /\ inhabited (@wf nat RankSorts n D).
Proof.
  rewrite wf_formula_graph; split; [apply (wf_relation_reconstruct W H HW HO HH) |].
  intros (D & E & [WD]); eapply IN_sound_left; [apply Couple_sound_right, EQ_sym; exact E |].
  exact (wf_relation_complete W H HW HO HH n D WD).
Qed.
Theorem wf_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 7 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula wf_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions wf_cases_correct.
Print Assumptions wf_step_correct.
Print Assumptions wf_relation_reconstruct.
Print Assumptions wf_relation_complete.
Print Assumptions wf_formula_graph.
Print Assumptions original_wf_formula_correct.
Print Assumptions original_wf_formula_reconstruct.
Print Assumptions wf_candidate_exists_in_BZC.
End BoundedWellFormed.
