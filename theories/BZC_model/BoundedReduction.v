(** Bounded positive least closure for the ORIGINAL annotated one-step beta
    reduction. A native source has only native successors: malformed codes
    cannot enter a reduction path through an unexplained conversion table.
    This is not yet a bounded certificate for the full conversion relation. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Reduction.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening
  BoundedSubstitution.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedReduction.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.
Module BW := BoundedWeakening.BoundedWeakening.
Module BS := BoundedSubstitution.BoundedSubstitution.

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

Definition recursive_pair {n} (H t u : Fin n) : BC.Rule n :=
  BC.some H (BC.both (BC.guard (coupleF v0 (fsucc t) (fsucc u))) (BC.recursive v0)).
Lemma recursive_pair_correct {n} (r : Fin n -> Ens) H t u R :
  BC.rule_holds (recursive_pair H t u) r R <->
  IN (Couple (r t) (r u)) (r H) /\ IN (Couple (r t) (r u)) R.
Proof.
  unfold recursive_pair; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    cbn [fin_match]; split.
  - intros [j [Hj [E HR]]]; split; eapply IN_sound_left;
      [exact E |exact Hj |exact E |exact HR].
  - intros [HJ HR]; exists (Couple (r t) (r u)); split; [exact HJ |].
    split; [apply EQ_refl |exact HR].
Qed.
Definition pair_memberF {n} (R t u : Fin n) : Formula n :=
  ex R (coupleF v0 (fsucc t) (fsucc u)).
Lemma pair_member_correct {n} (r : Fin n -> Ens) R t u :
  holds (pair_memberF R t u) r <-> IN (Couple (r t) (r u)) (r R).
Proof.
  unfold pair_memberF; cbn [holds]; setoid_rewrite couple_correct;
    cbn [fin_match]; split.
  - intros [j [Hj E]]; eapply IN_sound_left; [exact E |exact Hj].
  - intro HR; exists (Couple (r t) (r u)); split; [exact HR |apply EQ_refl].
Qed.

(** Case environment: output, source, H, omega, Power H, zero. *)
Definition cases_env H t u := fin_match u (fin_match t (fin_match H
  (fin_match omega_codes (fin_match (Power H) (fin_match Vide
    (fun z : Fin 0 => match z with end)))))).
Definition binary_case tag (left : bool) : BC.Rule 6 :=
  BC.some v2 (BC.some v3 (BC.some v4
    (BC.both (BC.guard (conj (BW.binaryF tag v4 v2 v1)
      (BW.binaryF tag v3 (if left then v0 else v2) (if left then v1 else v0))))
      (recursive_pair v5 (if left then v2 else v1) v0)))).
Definition beta_case : BC.Rule 6 :=
  BC.some v2 (BC.some v3 (BC.some v4 (BC.some v5
    (BC.both (BC.guard (conj (BW.binaryF 4 v5 v0 v1) (BW.binaryF 3 v0 v3 v2)))
      (BC.guard (rename_formula
        (fin_match v4 (fin_match v2 (fin_match v1 (fin_match v9 (fin_match v6
          (fin_match v7 (fin_match v8 (fin_match v9
            (fun z : Fin 0 => match z with end))))))))) BS.substitution_formula)))))).
Definition reduction_cases : BC.Rule 6 :=
  BC.either (binary_case 1 true) (BC.either (binary_case 1 false)
    (BC.either (binary_case 3 true) (BC.either (binary_case 3 false)
      (BC.either (binary_case 4 true) (BC.either (binary_case 4 false) beta_case))))).
Definition binary_step H R tag (left : bool) t u :=
  exists a, IN a H /\ exists b, IN b H /\ exists c, IN c H /\
    (EQ t (BW.node (numeral tag) a b) /\
      EQ u (BW.node (numeral tag) (if left then c else a) (if left then b else c))) /\
    IN (Couple (if left then a else b) c) H /\ IN (Couple (if left then a else b) c) R.
Definition beta_step H t u :=
  exists a, IN a H /\ exists b, IN b H /\ exists s, IN s H /\ exists f, IN f H /\
    (EQ t (BW.node (numeral 4) f s) /\ EQ f (BW.node (numeral 3) a b)) /\
    IN (BS.quad Vide s b u) (BS.substitution_relation H).

Lemma binary_case_correct H t u R tag left :
  BC.rule_holds (binary_case tag left) (cases_env H t u) R <-> binary_step H R tag left t u.
Proof.
  unfold binary_case, binary_step; cbn [BC.rule_holds holds].
  setoid_rewrite BW.binary_formula_correct; setoid_rewrite recursive_pair_correct;
    cbv [cases_env fin_match eq_rect]; destruct left; reflexivity.
Qed.
Lemma beta_case_correct H t u R :
  BC.rule_holds beta_case (cases_env H t u) R <-> beta_step H t u.
Proof.
  unfold beta_case; cbn [BC.rule_holds holds].
  setoid_rewrite BW.binary_formula_correct; setoid_rewrite holds_rename.
  assert (E : forall a b s f,
    holds BS.substitution_formula
      (fun i => fin_match f (fin_match s (fin_match b (fin_match a (cases_env H t u))))
        ((fin_match v4 (fin_match v2 (fin_match v1 (fin_match v9 (fin_match v6
          (fin_match v7 (fin_match v8 (fin_match v9
            (fun z : Fin 0 => match z with end))))))))) i)) <->
    IN (BS.quad Vide s b u) (BS.substitution_relation H)).
  { intros; rewrite <- BS.substitution_formula_graph; apply holds_extensional.
    intro z; do 8 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z. }
  setoid_rewrite E; cbv [beta_step cases_env fin_match eq_rect]; reflexivity.
Qed.
Lemma reduction_cases_correct H t u R :
  BC.rule_holds reduction_cases (cases_env H t u) R <->
  binary_step H R 1 true t u \/ binary_step H R 1 false t u \/
  binary_step H R 3 true t u \/ binary_step H R 3 false t u \/
  binary_step H R 4 true t u \/ binary_step H R 4 false t u \/ beta_step H t u.
Proof.
  unfold reduction_cases; cbn [BC.rule_holds].
  rewrite !binary_case_correct, beta_case_correct; reflexivity.
Qed.

(** The beta guard above certifies substitution's own four least closures.
    There is no external substitution relation parameter. *)
Definition reduction_rule : BC.Rule 5 :=
  BC.some v1 (BC.some v2 (BC.both (BC.guard (coupleF v2 v1 v0))
    (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4
      (fin_match v5 (fin_match v6 (fun z : Fin 0 => match z with end))))))) reduction_cases))).
Definition reduction_params H := fin_match H (fin_match omega_codes
  (fin_match (Power H) (fin_match Vide (fun z : Fin 0 => match z with end)))).
Definition reduction_relation H := BC.least H reduction_rule (reduction_params H).
Lemma reduction_cases_ext H t u t' u' R : EQ t t' -> EQ u u' ->
  (BC.rule_holds reduction_cases (cases_env H t u) R <->
    BC.rule_holds reduction_cases (cases_env H t' u') R).
Proof.
  intros Et Eu; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 6 (dependent elimination z as [fzero | fsucc z];
    [cbv [cases_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma reduction_step_correct H R t u :
  BC.step reduction_rule (reduction_params H) R (Couple t u) <->
  IN t H /\ IN u H /\ BC.rule_holds reduction_cases (cases_env H t u) R.
Proof.
  unfold BC.step, reduction_rule; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [reduction_params fin_match eq_rect]; split.
  - intros [t' [Ht [u' [Hu [E HC]]]]].
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
      pose proof (Couple_inj_right _ _ _ _ E) as Eu.
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (reduction_cases_ext H t u t' u' R Et Eu)).
    refine (proj1 (BC.rule_extensional reduction_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 6 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Ht [Hu HC]]; exists t; split; [exact Ht |].
    exists u; split; [exact Hu |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional reduction_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 6 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma reduction_relation_unfold H t u :
  IN (Couple t u) (reduction_relation H) <-> IN (Couple t u) H /\ IN t H /\ IN u H /\
  BC.rule_holds reduction_cases (cases_env H t u) (reduction_relation H).
Proof.
  unfold reduction_relation at 1; rewrite BW.least_unfold, reduction_step_correct; reflexivity.
Qed.

Lemma binary_step_tag H R tag left t u :
  binary_step H R tag left t u -> exists p, EQ t (Couple (numeral tag) p).
Proof. intros [a [_ [b [_ [c [_ [[Et _] _]]]]]]]; exists (Couple a b); exact Et. Qed.
Lemma beta_step_tag H t u : beta_step H t u -> exists p, EQ t (Couple (numeral 4) p).
Proof. intros [a [_ [b [_ [s [_ [f [_ [[Et _] _]]]]]]]]]; exists (Couple f s); exact Et. Qed.

Lemma binary_left_sound H R tag {n m} (a : Term nat n) (b : Term nat m) u :
  (forall c, IN (Couple (DC.term_code a) c) R ->
    exists a', EQ c (DC.term_code a') /\ step nat n a a') ->
  binary_step H R tag true (BW.node (numeral tag) (DC.term_code a) (DC.term_code b)) u ->
  exists a', EQ u (BW.node (numeral tag) (DC.term_code a') (DC.term_code b)) /\ step nat n a a'.
Proof.
  intros IH [c [_ [d [_ [c' [_ [[Et Eu] [_ HR]]]]]]]];
    destruct (BW.node_injective _ _ _ _ _ _ Et) as [_ [EA EB]].
  assert (HR' : IN (Couple (DC.term_code a) c') R).
  { eapply IN_sound_left; [apply Couple_sound_left, EQ_sym; exact EA |exact HR]. }
  destruct (IH c' HR') as [a' [Ec HS]]; exists a'; split; [|exact HS].
  eapply EQ_tran; [exact Eu |apply BW.node_congruent;
    [apply EQ_refl |exact Ec |apply EQ_sym; exact EB]].
Qed.
Lemma binary_right_sound H R tag {n m} (a : Term nat n) (b : Term nat m) u :
  (forall c, IN (Couple (DC.term_code b) c) R ->
    exists b', EQ c (DC.term_code b') /\ step nat m b b') ->
  binary_step H R tag false (BW.node (numeral tag) (DC.term_code a) (DC.term_code b)) u ->
  exists b', EQ u (BW.node (numeral tag) (DC.term_code a) (DC.term_code b')) /\ step nat m b b'.
Proof.
  intros IH [c [_ [d [_ [d' [_ [[Et Eu] [_ HR]]]]]]]];
    destruct (BW.node_injective _ _ _ _ _ _ Et) as [_ [EA EB]].
  assert (HR' : IN (Couple (DC.term_code b) d') R).
  { eapply IN_sound_left; [apply Couple_sound_left, EQ_sym; exact EB |exact HR]. }
  destruct (IH d' HR') as [b' [Ed HS]]; exists b'; split; [|exact HS].
  eapply EQ_tran; [exact Eu |apply BW.node_congruent;
    [apply EQ_refl |apply EQ_sym; exact EA |exact Ed]].
Qed.

Theorem reduction_relation_sound H {n} (t : Term nat n) u :
  IN (Couple (DC.term_code t) u) (reduction_relation H) ->
  exists t' : Term nat n, EQ u (DC.term_code t') /\ step nat n t t'.
Proof.
  revert u; induction t; intros u HX;
    apply reduction_relation_unfold in HX as [_ [_ [_ HC]]];
    apply reduction_cases_correct in HC;
    destruct HC as [PL|[PR|[LL|[LR|[AL|[AR|HB]]]]]].
  all: try (match goal with
    | HB : binary_step _ _ ?tag _ _ _ |- _ =>
      destruct (binary_step_tag _ _ _ _ _ _ HB) as [p Et];
      pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
      apply numeral_injective in Etag; discriminate
    end).
  all: try (destruct (beta_step_tag _ _ _ HB) as [p Et];
    pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
    apply numeral_injective in Etag; discriminate).
  - destruct (binary_left_sound H (reduction_relation H) 1 t1 t2 u IHt1 PL)
      as [a' [Eu HS]]. exists (Π a' t2); split; [exact Eu |constructor; exact HS].
  - destruct (binary_right_sound H (reduction_relation H) 1 t1 t2 u IHt2 PR)
      as [b' [Eu HS]]. exists (Π t1 b'); split; [exact Eu |constructor; exact HS].
  - destruct (binary_left_sound H (reduction_relation H) 3 t1 t2 u IHt1 LL)
      as [a' [Eu HS]]. exists (lam a' t2); split; [exact Eu |constructor; exact HS].
  - destruct (binary_right_sound H (reduction_relation H) 3 t1 t2 u IHt2 LR)
      as [b' [Eu HS]]. exists (lam t1 b'); split; [exact Eu |constructor; exact HS].
  - destruct (binary_left_sound H (reduction_relation H) 4 t1 t2 u IHt1 AL)
      as [a' [Eu HS]]. exists (app a' t2); split; [exact Eu |constructor; exact HS].
  - destruct (binary_right_sound H (reduction_relation H) 4 t1 t2 u IHt2 AR)
      as [b' [Eu HS]]. exists (app t1 b'); split; [exact Eu |constructor; exact HS].
  - destruct HB as [a [_ [b [_ [s [_ [f [_ [[Et Ef] HR]]]]]]]]].
    destruct (BW.node_injective _ _ _ _ _ _ Et) as [_ [EF ES]].
    assert (EL : EQ (DC.term_code t1) (BW.node (numeral 3) a b)).
    { eapply EQ_tran; [exact EF |exact Ef]. }
    destruct t1 as [l|A B|i|A body|g v];
      pose proof (Couple_inj_left _ _ _ _ EL) as Etag;
      apply numeral_injective in Etag; try discriminate.
    destruct (BW.node_injective _ _ _ _ _ _ EL) as [_ [EA EB]].
    assert (HR' : IN (BS.quad (numeral 0) (DC.term_code t2) (DC.term_code body) u)
      (BS.substitution_relation H)).
    { eapply IN_sound_left; [apply BS.quad_congruent;
        [apply EQ_refl |apply EQ_sym; exact ES |apply EQ_sym; exact EB |apply EQ_refl] |exact HR]. }
    exists (subst body t2); split; [|constructor].
    exact (BS.term_substitution_sound H body 0 n eq_refl t2 u HR').
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma binary_step_complete R tag (left : bool) a b c :
  IN a H -> IN b H -> IN c H -> IN (Couple (if left then a else b) c) R ->
  binary_step H R tag left (BW.node (numeral tag) a b)
    (BW.node (numeral tag) (if left then c else a) (if left then b else c)).
Proof.
  intros Ha Hb Hc HR; exists a; split; [exact Ha |].
  exists b; split; [exact Hb |]. exists c; split; [exact Hc |].
  split; [split; apply EQ_refl |]. split; [|exact HR].
  apply (DC.pair_bound W H HW HH); [destruct left; assumption |exact Hc].
Qed.

Theorem reduction_relation_complete {n} (t t' : Term nat n) :
  step nat n t t' -> IN (Couple (DC.term_code t) (DC.term_code t')) (reduction_relation H).
Proof.
  intro HS; induction HS; apply reduction_relation_unfold.
  all: split; [apply (DC.pair_bound W H HW HH); apply (DC.term_code_bound W H HW HO HH) |].
  all: split; [apply (DC.term_code_bound W H HW HO HH) |];
    split; [apply (DC.term_code_bound W H HW HO HH) |]; apply reduction_cases_correct.
  - left; apply (binary_step_complete _ 1 true);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; left; apply (binary_step_complete _ 1 false);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; right; left; apply (binary_step_complete _ 3 true);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; right; right; left; apply (binary_step_complete _ 3 false);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; right; right; right; left; apply (binary_step_complete _ 4 true);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; right; right; right; right; left; apply (binary_step_complete _ 4 false);
      try apply (DC.term_code_bound W H HW HO HH); exact IHHS.
  - right; right; right; right; right; right.
    exists (DC.term_code T); split; [apply (DC.term_code_bound W H HW HO HH) |].
    exists (DC.term_code f); split; [apply (DC.term_code_bound W H HW HO HH) |].
    exists (DC.term_code t); split; [apply (DC.term_code_bound W H HW HO HH) |].
    exists (DC.term_code (lam T f)); split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; [split; apply EQ_refl |].
    apply (BS.original_subst_correct W H HW HO HH), EQ_refl.
Qed.

Theorem original_step_correct {n} (t t' : Term nat n) :
  IN (Couple (DC.term_code t) (DC.term_code t')) (reduction_relation H) <-> step nat n t t'.
Proof.
  split; [|apply reduction_relation_complete].
  intro HX; destruct (reduction_relation_sound H t (DC.term_code t') HX) as [u [E HS]].
  apply DC.term_code_injective in E; subst; exact HS.
Qed.
End Envelope.

Definition reduction_certificate : Formula 7 := BW.least_setF reduction_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6
    (fun z : Fin 0 => match z with end))))) v3 v5 v0.
Definition reduction_formula : Formula 6 :=
  ex v4 (conj reduction_certificate (pair_memberF v0 v2 v1)).
Lemma reduction_certificate_correct H t u D :
  holds reduction_certificate (fin_match D (cases_env H t u)) <-> EQ D (reduction_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 4 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem reduction_formula_graph H t u :
  holds reduction_formula (cases_env H t u) <-> IN (Couple t u) (reduction_relation H).
Proof.
  unfold reduction_formula; cbn [holds]; split.
  - intros [D [_ [ED HX]]]; apply reduction_certificate_correct in ED;
      apply pair_member_correct in HX; eapply IN_sound_right; [exact ED |exact HX].
  - intro HX; exists (reduction_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply reduction_certificate_correct, EQ_refl |apply pair_member_correct; exact HX].
Qed.
Theorem original_step_formula_output_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t : Term nat n) u :
  holds reduction_formula (cases_env H (DC.term_code t) u) <->
  exists t' : Term nat n, EQ u (DC.term_code t') /\ step nat n t t'.
Proof.
  rewrite reduction_formula_graph; split; [apply reduction_relation_sound |].
  intros [t' [E HS]]; eapply IN_sound_left.
  - apply Couple_sound_right, EQ_sym; exact E.
  - exact (reduction_relation_complete W H HW HO HH t t' HS).
Qed.
Theorem original_step_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t t' : Term nat n) :
  holds reduction_formula (cases_env H (DC.term_code t) (DC.term_code t')) <-> step nat n t t'.
Proof. rewrite reduction_formula_graph; apply (original_step_correct W H HW HO HH). Qed.

Theorem reduction_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 6 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula reduction_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions reduction_cases_correct.
Print Assumptions reduction_relation_sound.
Print Assumptions reduction_relation_complete.
Print Assumptions original_step_correct.
Print Assumptions reduction_formula_graph.
Print Assumptions original_step_formula_output_correct.
Print Assumptions original_step_formula_correct.
Print Assumptions reduction_candidate_exists_in_BZC.
End BoundedReduction.
