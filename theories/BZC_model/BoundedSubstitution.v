(** Bounded positive least closures for ORIGINAL Syntax.push/subst_at/subst.
    Lambda annotations and binder lifting use the original operations.
    Auxiliary operation relations are certified by bounded formulas, rather
    than supplied as unexplained native tables. *)
From Stdlib Require Import Arith.PeanoNat.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedSubstitution.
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
Local Abbreviation v11 := (fsucc v10).
Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).

Definition quad k s t u := Couple (Couple k s) (Couple t u).
Definition quadF {n} (j k s t u : Fin n) : Formula n :=
  ex j (ex v0 (conj (BW.nodeF (up2 j) v0 (up2 t) (up2 u))
    (coupleF v0 (up2 k) (up2 s)))).
Lemma quad_formula_correct {n} (r : Fin n -> Ens) j k s t u :
  holds (quadF j k s t u) r <-> EQ (r j) (quad (r k) (r s) (r t) (r u)).
Proof.
  unfold quadF; cbn [holds]; setoid_rewrite BW.node_formula_correct;
    setoid_rewrite couple_correct; cbv [up2 fin_match eq_rect]; split.
  - intros [p [_ [a [_ [Ej Ea]]]]]; eapply EQ_tran;
      [exact Ej |apply Couple_sound_left; exact Ea].
  - intro E; exists (Sing (Couple (r k) (r s))); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_left].
    + exists (Couple (r k) (r s)); split; [apply IN_Sing |].
      split; [exact E |apply EQ_refl].
Qed.
Lemma quad_congruent k k' s s' t t' u u' :
  EQ k k' -> EQ s s' -> EQ t t' -> EQ u u' -> EQ (quad k s t u) (quad k' s' t' u').
Proof.
  intros Ek Es Et Eu; eapply EQ_tran.
  - apply Couple_sound_left; eapply EQ_tran;
      [apply Couple_sound_left; exact Ek |apply Couple_sound_right; exact Es].
  - apply Couple_sound_right; eapply EQ_tran;
      [apply Couple_sound_left; exact Et |apply Couple_sound_right; exact Eu].
Qed.
Lemma quad_injective k s t u k' s' t' u' :
  EQ (quad k s t u) (quad k' s' t' u') -> EQ k k' /\ EQ s s' /\ EQ t t' /\ EQ u u'.
Proof.
  intro E; pose proof (Couple_inj_left _ _ _ _ E) as EL;
    pose proof (Couple_inj_right _ _ _ _ E) as ER.
  split; [exact (Couple_inj_left _ _ _ _ EL) |].
  split; [exact (Couple_inj_right _ _ _ _ EL) |].
  split; [exact (Couple_inj_left _ _ _ _ ER) |exact (Couple_inj_right _ _ _ _ ER)].
Qed.
Definition recursive_quad {n} (H k s t u : Fin n) : BC.Rule n :=
  BC.some H (BC.both (BC.guard (quadF v0 (fsucc k) (fsucc s) (fsucc t) (fsucc u)))
    (BC.recursive v0)).
Lemma recursive_quad_correct {n} (r : Fin n -> Ens) H k s t u R :
  BC.rule_holds (recursive_quad H k s t u) r R <->
  IN (quad (r k) (r s) (r t) (r u)) (r H) /\ IN (quad (r k) (r s) (r t) (r u)) R.
Proof.
  unfold recursive_quad; cbn [BC.rule_holds]; setoid_rewrite quad_formula_correct;
    cbv [fin_match eq_rect]; split.
  - intros [j [Hj [E HR]]]; split; eapply IN_sound_left;
      [exact E |exact Hj |exact E |exact HR].
  - intros [HJ HR]; exists (quad (r k) (r s) (r t) (r u)); split; [exact HJ |].
    split; [apply EQ_refl |exact HR].
Qed.
Definition quad_memberF {n} (R k s t u : Fin n) : Formula n :=
  ex R (quadF v0 (fsucc k) (fsucc s) (fsucc t) (fsucc u)).
Lemma quad_member_correct {n} (r : Fin n -> Ens) R k s t u :
  holds (quad_memberF R k s t u) r <-> IN (quad (r k) (r s) (r t) (r u)) (r R).
Proof.
  unfold quad_memberF; cbn [holds]; setoid_rewrite quad_formula_correct;
    cbv [fin_match eq_rect]; split.
  - intros [j [Hj E]]; eapply IN_sound_left; [exact E |exact Hj].
  - intro HX; exists (quad (r k) (r s) (r t) (r u)); split; [exact HX |apply EQ_refl].
Qed.

(** Variable case environment: output, index, replacement, cutoff, H,
    omega, original weakening relation, zero. *)
Definition variable_cases : BC.Rule 8 :=
  BC.either
    (BC.both (BC.guard (emptyF v3))
      (BC.either (BC.guard (conj (emptyF v1) (equal v0 v2)))
        (BC.some v5 (BC.guard (conj (singletonF v2 v0) (BW.unaryF 2 v1 v0))))))
    (BC.some v5 (BC.both (BC.guard (singletonF v4 v0))
      (BC.either (BC.guard (conj (emptyF v2) (BW.unaryF 2 v1 v8)))
        (BC.some v6 (BC.some v6 (BC.both (BC.guard (singletonF v4 v1))
          (BC.both (recursive_quad v7 v2 v5 v1 v0)
            (BC.guard (BW.node_memberF v9 v10 v0 v3))))))))).
Definition variable_env H S Z k s i u := fin_match u (fin_match i (fin_match s
  (fin_match k (fin_match H (fin_match omega_codes
    (fin_match S (fin_match Z (fun z : Fin 0 => match z with end)))))))).

Lemma variable_cases_correct H S Z k s i u R :
  BC.rule_holds variable_cases (variable_env H S Z k s i u) R <->
  (EQ k Vide /\ ((EQ i Vide /\ EQ u s) \/
    exists j, IN j omega_codes /\ EQ i (Sing j) /\ EQ u (Couple (numeral 2) j))) \/
  exists p, IN p omega_codes /\ EQ k (Sing p) /\
    ((EQ i Vide /\ EQ u (Couple (numeral 2) Z)) \/
      exists j, IN j omega_codes /\ exists v, IN v H /\ EQ i (Sing j) /\
        (IN (quad p s j v) H /\ IN (quad p s j v) R) /\ IN (BW.node Z v u) S).
Proof.
  unfold variable_cases; cbn [BC.rule_holds holds].
  setoid_rewrite empty_correct; setoid_rewrite singleton_correct;
    setoid_rewrite BW.unary_formula_correct; setoid_rewrite recursive_quad_correct;
    setoid_rewrite BW.node_member_correct; cbv [variable_env fin_match eq_rect]; reflexivity.
Qed.

(** Root environment: judgment, H, omega, weakening relation, zero. *)
Definition variable_rule : BC.Rule 5 :=
  BC.some v2 (BC.some v2 (BC.some v4 (BC.some v4
    (BC.both (BC.guard (quadF v4 v3 v2 v1 v0))
      (BW.rename_rule
        (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v3 (fin_match v5
          (fin_match v6 (fin_match v7 (fin_match v8
            (fun z : Fin 0 => match z with end))))))))) variable_cases))))).
Definition variable_params H S Z := fin_match H (fin_match omega_codes
  (fin_match S (fin_match Z (fun z : Fin 0 => match z with end)))).
Definition variable_relation H S Z := BC.least H variable_rule (variable_params H S Z).
Definition variable_substitution H := variable_relation H (BW.term_relation H) Vide.

Lemma variable_cases_ext H S Z k s i u k' s' i' u' R :
  EQ k k' -> EQ s s' -> EQ i i' -> EQ u u' ->
  (BC.rule_holds variable_cases (variable_env H S Z k s i u) R <->
   BC.rule_holds variable_cases (variable_env H S Z k' s' i' u') R).
Proof.
  intros Ek Es Ei Eu; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 8 (dependent elimination z as [fzero | fsucc z];
    [cbv [variable_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Lemma variable_step_correct H S Z R k s i u :
  BC.step variable_rule (variable_params H S Z) R (quad k s i u) <->
  IN k omega_codes /\ IN s H /\ IN i omega_codes /\ IN u H /\
    BC.rule_holds variable_cases (variable_env H S Z k s i u) R.
Proof.
  unfold BC.step, variable_rule; cbn [BC.rule_holds].
  setoid_rewrite quad_formula_correct; setoid_rewrite BW.rename_rule_correct.
  cbv [variable_params fin_match eq_rect]; split.
  - intros [k' [Hk [s' [Hs [i' [Hi [u' [Hu [E HC]]]]]]]]].
    destruct (quad_injective _ _ _ _ _ _ _ _ E) as [Ek [Es [Ei Eu]]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Es |exact Hs] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ei |exact Hi] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (variable_cases_ext H S Z k s i u k' s' i' u' R Ek Es Ei Eu)).
    refine (proj1 (BC.rule_extensional variable_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 8 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Hs [Hi [Hu HC]]]]. exists k; split; [exact Hk |].
    exists s; split; [exact Hs |]. exists i; split; [exact Hi |].
    exists u; split; [exact Hu |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional variable_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 8 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.

Lemma variable_relation_unfold H S Z k s i u :
  IN (quad k s i u) (variable_relation H S Z) <->
  IN (quad k s i u) H /\ IN k omega_codes /\ IN s H /\ IN i omega_codes /\ IN u H /\
    BC.rule_holds variable_cases (variable_env H S Z k s i u) (variable_relation H S Z).
Proof.
  unfold variable_relation at 1; rewrite BW.least_unfold, variable_step_correct; reflexivity.
Qed.

Theorem variable_substitution_sound H m n (t : Term nat n) (i : Fin (S m+n)) u :
  IN (quad (numeral m) (DC.term_code t) (numeral (DC.fin_index i)) u)
    (variable_substitution H) -> EQ u (DC.term_code (@push nat m n t i)).
Proof.
  revert n t i u; induction m as [|m IH]; intros n t i u HX;
    apply variable_relation_unfold in HX as [_ [_ [_ [_ [_ HC]]]]];
    apply variable_cases_correct in HC.
  - destruct HC as [[_ HC]|[p [_ [Ek _]]]];
      [|destruct (not_EQ_Vide_Sing p Ek)].
    dependent elimination i as [fzero | fsucc i]; cbn [DC.fin_index] in HC.
    + destruct HC as [[_ Eu]|[j [_ [Ei _]]]];
        [exact Eu |destruct (not_EQ_Vide_Sing j Ei)].
    + destruct HC as [[Ei _]|[j [_ [Ei Eu]]]];
        [destruct (not_EQ_Sing_Vide (numeral (DC.fin_index i)) Ei) |].
      apply EQ_Sing_EQ in Ei; eapply EQ_tran; [exact Eu |].
      apply Couple_sound_right, EQ_sym; exact Ei.
  - destruct HC as [[Ek _]|[p [_ [Ek HC]]]];
      [destruct (not_EQ_Sing_Vide (numeral m) Ek) |].
    apply EQ_Sing_EQ in Ek.
    dependent elimination i as [fzero | fsucc i]; cbn [DC.fin_index] in HC.
    + destruct HC as [[_ Eu]|[j [_ [v [_ [Ei _]]]]]];
        [exact Eu |destruct (not_EQ_Vide_Sing j Ei)].
    + destruct HC as [[Ei _]|[j [_ [v [_ [Ei [[_ HR] HS]]]]]]];
        [destruct (not_EQ_Sing_Vide (numeral (DC.fin_index i)) Ei) |].
      apply EQ_Sing_EQ in Ei.
      assert (HR' : IN (quad (numeral m) (DC.term_code t) (numeral (DC.fin_index i)) v)
        (variable_substitution H)).
      { eapply IN_sound_left; [apply quad_congruent;
          [apply EQ_sym; exact Ek |apply EQ_refl |apply EQ_sym; exact Ei |apply EQ_refl] |exact HR]. }
      pose proof (IH n t i v HR') as EV.
      assert (HS' : IN (BW.node (numeral 0) (DC.term_code (@push nat m n t i)) u)
        (BW.term_relation H)).
      { eapply IN_sound_left; [apply BW.node_congruent;
          [apply EQ_refl |exact EV |apply EQ_refl] |exact HS]. }
      exact (BW.term_relation_sound H (@push nat m n t i) 0 u HS').
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma quad_bound k s t u : IN k H -> IN s H -> IN t H -> IN u H -> IN (quad k s t u) H.
Proof.
  intros Hk Hs Ht Hu; apply (DC.pair_bound W H HW HH);
    apply (DC.pair_bound W H HW HH); assumption.
Qed.

Theorem variable_substitution_complete m n (t : Term nat n) (i : Fin (S m+n)) :
  IN (quad (numeral m) (DC.term_code t) (numeral (DC.fin_index i))
    (DC.term_code (@push nat m n t i))) (variable_substitution H).
Proof.
  revert n t i; induction m as [|m IH]; intros n t i; apply variable_relation_unfold.
  all: split; [apply quad_bound;
    [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
      apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |]; split; [apply (DC.term_code_bound W H HW HO HH) |];
    split; [apply numeral_in_omega |]; split; [apply (DC.term_code_bound W H HW HO HH) |];
    apply variable_cases_correct.
  - left; split; [apply EQ_refl |]; dependent elimination i as [fzero | fsucc i].
    + left; split; apply EQ_refl.
    + right; exists (numeral (DC.fin_index i)); split; [apply numeral_in_omega |].
      split; apply EQ_refl.
  - right; exists (numeral m); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |]; dependent elimination i as [fzero | fsucc i].
    + left; split; apply EQ_refl.
    + right; exists (numeral (DC.fin_index i)); split; [apply numeral_in_omega |].
      exists (DC.term_code (@push nat m n t i)); split; [apply (DC.term_code_bound W H HW HO HH) |].
      split; [apply EQ_refl |]. split.
      * split; [apply quad_bound;
          [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
            apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH)] |apply IH].
      * apply (BW.term_relation_complete W H HW HO HH (@push nat m n t i) 0).
Qed.

Theorem variable_substitution_correct m n (t : Term nat n) (i : Fin (S m+n)) u :
  IN (quad (numeral m) (DC.term_code t) (numeral (DC.fin_index i)) u)
    (variable_substitution H) <-> EQ u (DC.term_code (@push nat m n t i)).
Proof.
  split; [apply variable_substitution_sound |]. intro E; eapply IN_sound_left.
  - apply quad_congruent; [apply EQ_refl |apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E].
  - apply variable_substitution_complete.
Qed.
End Envelope.

(** Term-case environment: output, input, replacement, cutoff, H, omega,
    the independently defined variable-substitution relation. *)
Definition term_env H V k s t u := fin_match u (fin_match t (fin_match s
  (fin_match k (fin_match H (fin_match omega_codes
    (fin_match V (fun z : Fin 0 => match z with end))))))).
Definition sort_case : BC.Rule 7 :=
  BC.some v5 (BC.guard (conj (BW.unaryF 0 v2 v0) (equal v1 v2))).
Definition variable_case : BC.Rule 7 :=
  BC.some v5 (BC.guard (conj (BW.unaryF 2 v2 v0) (quad_memberF v7 v4 v3 v0 v1))).
Definition binary_case tag binder : BC.Rule 7 :=
  BC.some v4 (BC.some v5 (BC.some v6 (BC.some v7 (BC.some v9
    (BC.both (BC.guard (conj (BW.binaryF tag v6 v4 v3) (BW.binaryF tag v5 v2 v1)))
      (BC.both (BC.guard (BW.cutoffF binder v0 v8))
        (BC.both (recursive_quad v9 v8 v7 v4 v2)
          (recursive_quad v9 v0 v7 v3 v1)))))))).
Definition term_cases : BC.Rule 7 := BC.either sort_case (BC.either variable_case
  (BC.either (binary_case 1 true) (BC.either (binary_case 3 true) (binary_case 4 false)))).

Definition binary_step H R tag (binder : bool) k s t u :=
  exists a, IN a H /\ exists b, IN b H /\ exists a', IN a' H /\ exists b', IN b' H /\
  exists k', IN k' omega_codes /\
    (EQ t (BW.node (numeral tag) a b) /\ EQ u (BW.node (numeral tag) a' b')) /\
    EQ k' (if binder then Sing k else k) /\
    (IN (quad k s a a') H /\ IN (quad k s a a') R) /\
    (IN (quad k' s b b') H /\ IN (quad k' s b b') R).
Lemma sort_case_correct H V k s t u R :
  BC.rule_holds sort_case (term_env H V k s t u) R <->
  exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l) /\ EQ u t.
Proof.
  unfold sort_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct;
    cbv [term_env fin_match eq_rect]; reflexivity.
Qed.
Lemma variable_case_correct H V k s t u R :
  BC.rule_holds variable_case (term_env H V k s t u) R <->
  exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN (quad k s i u) V.
Proof.
  unfold variable_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct;
    setoid_rewrite quad_member_correct; cbv [term_env fin_match eq_rect]; reflexivity.
Qed.
Lemma binary_case_correct H V k s t u R tag binder :
  BC.rule_holds (binary_case tag binder) (term_env H V k s t u) R <->
  binary_step H R tag binder k s t u.
Proof.
  unfold binary_case, binary_step; cbn [BC.rule_holds holds].
  setoid_rewrite BW.binary_formula_correct; setoid_rewrite BW.cutoff_formula_correct;
    setoid_rewrite recursive_quad_correct; cbv [term_env fin_match eq_rect]; reflexivity.
Qed.
Lemma term_cases_correct H V k s t u R :
  BC.rule_holds term_cases (term_env H V k s t u) R <->
  (exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l) /\ EQ u t) \/
  (exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN (quad k s i u) V) \/
  binary_step H R 1 true k s t u \/ binary_step H R 3 true k s t u \/
  binary_step H R 4 false k s t u.
Proof.
  unfold term_cases; cbn [BC.rule_holds]. rewrite sort_case_correct, variable_case_correct,
    !binary_case_correct; reflexivity.
Qed.

Definition term_rule : BC.Rule 4 :=
  BC.some v2 (BC.some v2 (BC.some v3 (BC.some v4
    (BC.both (BC.guard (quadF v4 v3 v2 v1 v0))
      (BW.rename_rule
        (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v3 (fin_match v5
          (fin_match v6 (fin_match v7 (fun z : Fin 0 => match z with end)))))))) term_cases))))).
Definition term_params H V := fin_match H (fin_match omega_codes
  (fin_match V (fun z : Fin 0 => match z with end))).
Definition term_relation H V := BC.least H term_rule (term_params H V).
Definition substitution_relation H := term_relation H (variable_substitution H).

Lemma term_cases_ext H V k s t u k' s' t' u' R :
  EQ k k' -> EQ s s' -> EQ t t' -> EQ u u' ->
  (BC.rule_holds term_cases (term_env H V k s t u) R <->
   BC.rule_holds term_cases (term_env H V k' s' t' u') R).
Proof.
  intros Ek Es Et Eu; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [term_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma term_step_correct H V R k s t u :
  BC.step term_rule (term_params H V) R (quad k s t u) <->
  IN k omega_codes /\ IN s H /\ IN t H /\ IN u H /\
    BC.rule_holds term_cases (term_env H V k s t u) R.
Proof.
  unfold BC.step, term_rule; cbn [BC.rule_holds].
  setoid_rewrite quad_formula_correct; setoid_rewrite BW.rename_rule_correct.
  cbv [term_params fin_match eq_rect]; split.
  - intros [k' [Hk [s' [Hs [t' [Ht [u' [Hu [E HC]]]]]]]]].
    destruct (quad_injective _ _ _ _ _ _ _ _ E) as [Ek [Es [Et Eu]]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Es |exact Hs] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (term_cases_ext H V k s t u k' s' t' u' R Ek Es Et Eu)).
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Hs [Ht [Hu HC]]]]. exists k; split; [exact Hk |].
    exists s; split; [exact Hs |]. exists t; split; [exact Ht |].
    exists u; split; [exact Hu |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma term_relation_unfold H V k s t u :
  IN (quad k s t u) (term_relation H V) <->
  IN (quad k s t u) H /\ IN k omega_codes /\ IN s H /\ IN t H /\ IN u H /\
    BC.rule_holds term_cases (term_env H V k s t u) (term_relation H V).
Proof. unfold term_relation at 1; rewrite BW.least_unfold, term_step_correct; reflexivity. Qed.

Lemma binary_step_tag H R tag binder k s t u :
  binary_step H R tag binder k s t u -> exists p, EQ t (Couple (numeral tag) p).
Proof.
  intros [a [_ [b [_ [a' [_ [b' [_ [k' [_ [[Et _] _]]]]]]]]]]].
  exists (Couple a b); exact Et.
Qed.
Lemma binary_step_sound H R tag (binder : bool) k s a b a' b' u :
  (forall x, IN (quad k s a x) R -> EQ x a') ->
  (forall x, IN (quad (if binder then Sing k else k) s b x) R -> EQ x b') ->
  binary_step H R tag binder k s (BW.node (numeral tag) a b) u ->
  EQ u (BW.node (numeral tag) a' b').
Proof.
  intros HA HB [c [Hc [d [Hd [c' [Hc' [d' [Hd' [k' [Hk
    [[Et Eu] [Ek [[_ RA] [_ RB]]]]]]]]]]]]]].
  destruct (BW.node_injective _ _ _ _ _ _ Et) as [_ [EA EB]].
  eapply EQ_tran; [exact Eu |apply BW.node_congruent; [apply EQ_refl | |]].
  - apply HA; eapply IN_sound_left; [apply quad_congruent;
      [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact EA |apply EQ_refl] |exact RA].
  - apply HB; eapply IN_sound_left; [apply quad_congruent;
      [exact Ek |apply EQ_refl |apply EQ_sym; exact EB |apply EQ_refl] |exact RB].
Qed.

(** Equality transport is solely for the induction motive's natural-number
    scope. The public original-operation statements below have no transport
    premise and no change of annotated syntax. *)
Definition cast_term {l r} (E : l = r) (f : Term nat l) : Term nat r :=
  match E with eq_refl => f end.

Theorem term_substitution_sound H {l} (f : Term nat l) :
  forall m n (E : l = S (m+n)) (t : Term nat n) u,
  IN (quad (numeral m) (DC.term_code t) (DC.term_code f) u) (substitution_relation H) ->
  EQ u (DC.term_code (@subst_at nat m n (cast_term E f) t)).
Proof.
  induction f; intros m b E t u HX;
    match type of E with ?scope = _ => subst scope end;
    apply term_relation_unfold in HX as [_ [_ [_ [_ [_ HC]]]]]; apply term_cases_correct in HC.
  all: destruct HC as [HS|[HV|[HP|[HL|HA]]]].
  all: try (destruct HS as [s [_ [Et Eu]]];
    pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
    apply numeral_injective in Etag; try discriminate; exact Eu).
  all: try (destruct HV as [i [_ [Et HR]]];
    pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
    apply numeral_injective in Etag; discriminate).
  all: try (match goal with
    | HB : binary_step _ _ ?tag _ _ _ _ _ |- _ =>
      destruct (binary_step_tag _ _ _ _ _ _ _ _ HB) as [p Et];
      pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
      apply numeral_injective in Etag; discriminate
    end).
  - cbn [cast_term subst_at replace DC.term_code].
    eapply (binary_step_sound H (substitution_relation H) 1 true).
    + intros x HR; exact (IHf1 m b eq_refl t x HR).
    + intros x HR; exact (IHf2 (S m) b eq_refl t x HR).
    + exact HP.
  - destruct HV as [i [_ [Et HR]]]; pose proof (Couple_inj_right _ _ _ _ Et) as Ei.
    eapply variable_substitution_sound; eapply IN_sound_left;
      [apply quad_congruent;
        [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact Ei |apply EQ_refl] |exact HR].
  - cbn [cast_term subst_at replace DC.term_code].
    eapply (binary_step_sound H (substitution_relation H) 3 true).
    + intros x HR; exact (IHf1 m b eq_refl t x HR).
    + intros x HR; exact (IHf2 (S m) b eq_refl t x HR).
    + exact HL.
  - cbn [cast_term subst_at replace DC.term_code].
    eapply (binary_step_sound H (substitution_relation H) 4 false).
    + intros x HR; exact (IHf1 m b eq_refl t x HR).
    + intros x HR; exact (IHf2 m b eq_refl t x HR).
    + exact HA.
Qed.

Section TermEnvelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma binary_step_complete R tag (binder : bool) k s a b a' b' :
  IN s H -> IN a H -> IN b H -> IN a' H -> IN b' H ->
  IN (quad (numeral k) s a a') R ->
  IN (quad (numeral (if binder then S k else k)) s b b') R ->
  binary_step H R tag binder (numeral k) s
    (BW.node (numeral tag) a b) (BW.node (numeral tag) a' b').
Proof.
  intros Hs Ha Hb Ha' Hb' RA RB.
  exists a; split; [exact Ha |]. exists b; split; [exact Hb |].
  exists a'; split; [exact Ha' |]. exists b'; split; [exact Hb' |].
  exists (numeral (if binder then S k else k)); split; [apply numeral_in_omega |].
  split; [split; apply EQ_refl |]. split; [destruct binder; apply EQ_refl |].
  split; split; try assumption; apply (quad_bound W H HW HH);
    try assumption; apply (DC.numeral_bound W H HO HH).
Qed.

Theorem term_substitution_complete {l} (f : Term nat l) :
  forall m n (E : l = S (m+n)) (t : Term nat n),
  IN (quad (numeral m) (DC.term_code t) (DC.term_code f)
    (DC.term_code (@subst_at nat m n (cast_term E f) t))) (substitution_relation H).
Proof.
  induction f; intros m b E t; match type of E with ?scope = _ => subst scope end;
    apply term_relation_unfold.
  all: split; [apply (quad_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
      apply (DC.term_code_bound W H HW HO HH) |apply (DC.term_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |]; split; [apply (DC.term_code_bound W H HW HO HH) |];
    split; [apply (DC.term_code_bound W H HW HO HH) |];
    split; [apply (DC.term_code_bound W H HW HO HH) |]; apply term_cases_correct.
  - left; exists (numeral l); split; [apply numeral_in_omega |]; split; apply EQ_refl.
  - right; right; left; apply (binary_step_complete _ 1 true);
      try apply (DC.term_code_bound W H HW HO HH).
    + exact (IHf1 m b eq_refl t).
    + exact (IHf2 (S m) b eq_refl t).
  - right; left; exists (numeral (DC.fin_index f)); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |]. apply (variable_substitution_complete W H HW HO HH).
  - right; right; right; left; apply (binary_step_complete _ 3 true);
      try apply (DC.term_code_bound W H HW HO HH).
    + exact (IHf1 m b eq_refl t).
    + exact (IHf2 (S m) b eq_refl t).
  - right; right; right; right; apply (binary_step_complete _ 4 false);
      try apply (DC.term_code_bound W H HW HO HH).
    + exact (IHf1 m b eq_refl t).
    + exact (IHf2 m b eq_refl t).
Qed.

Theorem original_subst_at_correct m n (f : Term nat (S (m+n))) (t : Term nat n) u :
  IN (quad (numeral m) (DC.term_code t) (DC.term_code f) u) (substitution_relation H) <->
  EQ u (DC.term_code (@subst_at nat m n f t)).
Proof.
  split; [exact (term_substitution_sound H f m n eq_refl t u) |].
  intro E; eapply IN_sound_left.
  - apply quad_congruent; [apply EQ_refl |apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E].
  - exact (term_substitution_complete f m n eq_refl t).
Qed.

Theorem original_subst_correct {n} (f : Term nat (S n)) (t : Term nat n) u :
  IN (quad (numeral 0) (DC.term_code t) (DC.term_code f) u) (substitution_relation H) <->
  EQ u (DC.term_code (subst f t)).
Proof. apply (original_subst_at_correct 0 n). Qed.
End TermEnvelope.

(** Certify all four auxiliary least relations inside Power H. In particular
    the variable substitution and weakening tables are never free hypotheses
    of the final original-operation formula. *)
Lemma variable_params_ext H S : EQ S (BW.term_relation H) ->
  EQ (variable_relation H S Vide) (variable_substitution H).
Proof.
  intro E; apply BW.least_params_ext; intro z.
  do 4 (dependent elimination z as [fzero | fsucc z];
    [cbv [variable_params fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma term_params_ext H V : EQ V (variable_substitution H) ->
  EQ (term_relation H V) (substitution_relation H).
Proof.
  intro E; apply BW.least_params_ext; intro z.
  do 3 (dependent elimination z as [fzero | fsucc z];
    [cbv [term_params fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Definition index_certificate : Formula 9 := BW.least_setF BW.index_rule
  (fin_match v5 (fin_match v6 (fun z : Fin 0 => match z with end))) v5 v7 v0.
Definition shift_certificate : Formula 10 := BW.least_setF BW.term_rule
  (fin_match v6 (fin_match v7 (fin_match v1
    (fun z : Fin 0 => match z with end)))) v6 v8 v0.
Definition variable_certificate : Formula 11 := BW.least_setF variable_rule
  (fin_match v7 (fin_match v8 (fin_match v1 (fin_match v10
    (fun z : Fin 0 => match z with end))))) v7 v9 v0.
Definition term_certificate : Formula 12 := BW.least_setF term_rule
  (fin_match v8 (fin_match v9 (fin_match v1
    (fun z : Fin 0 => match z with end)))) v8 v10 v0.
Definition substitution_formula : Formula 8 :=
  ex v6 (conj index_certificate
    (ex v7 (conj shift_certificate
      (ex v8 (conj variable_certificate
        (ex v9 (conj term_certificate (quad_memberF v0 v7 v6 v5 v4)))))))).
Definition formula_env H k s t u := fin_match u (fin_match t (fin_match s
  (fin_match k (fin_match H (fin_match omega_codes (fin_match (Power H)
    (fin_match Vide (fun z : Fin 0 => match z with end)))))))).

Lemma index_certificate_correct H k s t u I :
  holds index_certificate (fin_match I (formula_env H k s t u)) <-> EQ I (BW.index_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 2 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma shift_certificate_correct H k s t u I S :
  holds shift_certificate (fin_match S (fin_match I (formula_env H k s t u))) <->
  EQ S (BC.least H BW.term_rule (BW.operation_params H I)).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 3 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma variable_certificate_correct H k s t u I S V :
  holds variable_certificate
    (fin_match V (fin_match S (fin_match I (formula_env H k s t u)))) <->
  EQ V (variable_relation H S Vide).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 4 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma term_certificate_correct H k s t u I S V T :
  holds term_certificate
    (fin_match T (fin_match V (fin_match S (fin_match I (formula_env H k s t u))))) <->
  EQ T (term_relation H V).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 3 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.

Theorem substitution_formula_graph H k s t u :
  holds substitution_formula (formula_env H k s t u) <->
  IN (quad k s t u) (substitution_relation H).
Proof.
  unfold substitution_formula; cbn [holds]; split.
  - intros [I [_ [EI [S [_ [ES [V [_ [EV [T [_ [ET HR]]]]]]]]]]]].
    apply index_certificate_correct in EI; apply shift_certificate_correct in ES;
      apply variable_certificate_correct in EV; apply term_certificate_correct in ET;
      apply quad_member_correct in HR.
    assert (ES' : EQ S (BW.term_relation H)).
    { eapply EQ_tran; [exact ES |apply BW.operation_params_ext; exact EI]. }
    assert (EV' : EQ V (variable_substitution H)).
    { eapply EQ_tran; [exact EV |apply variable_params_ext; exact ES']. }
    eapply IN_sound_right; [apply term_params_ext; exact EV' |].
    eapply IN_sound_right; [exact ET |exact HR].
  - intro HR; exists (BW.index_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply index_certificate_correct, EQ_refl |].
    exists (BW.term_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply shift_certificate_correct, EQ_refl |].
    exists (variable_substitution H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply variable_certificate_correct, EQ_refl |].
    exists (substitution_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply term_certificate_correct, EQ_refl |apply quad_member_correct; exact HR].
Qed.

Theorem original_subst_at_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  m n (f : Term nat (S (m+n))) (t : Term nat n) u :
  holds substitution_formula
    (formula_env H (numeral m) (DC.term_code t) (DC.term_code f) u) <->
  EQ u (DC.term_code (@subst_at nat m n f t)).
Proof. rewrite substitution_formula_graph; apply (original_subst_at_correct W H HW HO HH). Qed.

Theorem original_subst_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (f : Term nat (S n)) (t : Term nat n) u :
  holds substitution_formula
    (formula_env H (numeral 0) (DC.term_code t) (DC.term_code f) u) <->
  EQ u (DC.term_code (subst f t)).
Proof. apply (original_subst_at_formula_correct W H HW HO HH 0 n). Qed.

Theorem variable_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 6 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula variable_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.
Theorem term_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 5 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula term_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions quad_formula_correct.
Print Assumptions variable_substitution_sound.
Print Assumptions variable_substitution_complete.
Print Assumptions variable_substitution_correct.
Print Assumptions term_substitution_sound.
Print Assumptions term_substitution_complete.
Print Assumptions original_subst_at_correct.
Print Assumptions original_subst_correct.
Print Assumptions substitution_formula_graph.
Print Assumptions original_subst_at_formula_correct.
Print Assumptions original_subst_formula_correct.
Print Assumptions variable_candidate_exists_in_BZC.
Print Assumptions term_candidate_exists_in_BZC.
End BoundedSubstitution.
