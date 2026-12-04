(** Bounded scoped-syntax certificates for ORIGINAL annotated terms/contexts.
    Soundness reconstructs native witnesses from arbitrary accepted codes.
    A finite depth budget is a proof measure, not an assumed syntax table,
    a typing checker, or an external normalization bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import CodeUniverses CountableCodes CodeHierarchyBounds
  HierarchyBounds SuppliedHierarchy BoundedFormulas BoundedFormulaTransport
  BoundedFiniteCarriers.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedScoping.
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

Lemma fin_index_bound {n} (i : Fin n) : DC.fin_index i < n.
Proof. induction i; cbn [DC.fin_index]; lia. Qed.
Lemma fin_index_exists n j : j < n -> exists i : Fin n, DC.fin_index i = j.
Proof.
  revert j; induction n as [|n IH]; intros j Hj; [lia |].
  destruct j as [|j]; [exists fzero; reflexivity |].
  destruct (IH j ltac:(lia)) as [i Ei]; exists (fsucc i); cbn [DC.fin_index]; now rewrite Ei.
Qed.

Definition scoped_indexF {k} (P q i : Fin k) : Formula k :=
  ex P (conj (finiteCarrierF (fsucc P) (fsucc q) v0) (member (fsucc i) v0)).
Lemma scoped_index_formula_correct {k} (r : Fin k -> Ens) P q i n :
  EQ (r P) (Power omega_codes) -> EQ (r q) (numeral n) ->
  (holds (scoped_indexF P q i) r <-> IN (r i) (finite_carrier n)).
Proof.
  intros EP EN; unfold scoped_indexF; cbn [holds]; split.
  - intros [C [_ [HC Hi]]].
    apply (proj1 (finite_carrier_formula_correct (fin_match C r) (fsucc P) (fsucc q) v0 n EP EN)) in HC.
    eapply IN_sound_right; [exact HC |exact Hi].
  - intro Hi; exists (finite_carrier n); split.
    + eapply IN_sound_right; [apply EQ_sym; exact EP |apply INC_IN_Power, finite_subset_omega].
    + split; [|exact Hi].
      apply (proj2 (finite_carrier_formula_correct (fin_match (finite_carrier n) r)
        (fsucc P) (fsucc q) v0 n EP EN)), EQ_refl.
Qed.

(** Cases: code, scope, budget, H, omega, Power omega, zero. *)
Definition term_params H := fin_match H (fin_match omega_codes
  (fin_match (Power omega_codes) (fin_match Vide (fun z : Fin 0 => match z with end)))).
Definition cases_env H k n t := fin_match t (fin_match n (fin_match k (term_params H))).
Definition sort_case : BC.Rule 7 := BC.some v4 (BC.guard (BW.unaryF 0 v1 v0)).
Definition variable_case : BC.Rule 7 := BC.some v4
  (BC.guard (conj (BW.unaryF 2 v1 v0) (scoped_indexF v6 v2 v0))).
Definition binary_case tag (binder : bool) : BC.Rule 7 :=
  BC.some v4 (BC.both (BC.guard (singletonF v3 v0))
    (BC.some v4 (BC.some v5 (BC.some v7
      (BC.both (BC.guard (conj (BW.binaryF tag v4 v2 v1) (BW.cutoffF binder v0 v5)))
        (BC.both (BW.recursive_at v7 v3 v5 v2) (BW.recursive_at v7 v3 v0 v1))))))).
Definition term_cases : BC.Rule 7 := BC.either sort_case (BC.either variable_case
  (BC.either (binary_case 1 true) (BC.either (binary_case 3 true) (binary_case 4 false)))).
Definition binary_step H R tag (binder : bool) k n t :=
  exists p, IN p omega_codes /\ EQ k (Sing p) /\
    exists a, IN a H /\ exists b, IN b H /\ exists s, IN s omega_codes /\
      (EQ t (BW.node (numeral tag) a b) /\ EQ s (if binder then Sing n else n)) /\
      (IN (BW.node p n a) H /\ IN (BW.node p n a) R) /\
      (IN (BW.node p s b) H /\ IN (BW.node p s b) R).
Lemma sort_case_correct H k n t R :
  BC.rule_holds sort_case (cases_env H k n t) R <->
  exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l).
Proof.
  unfold sort_case; cbn [BC.rule_holds]; setoid_rewrite BW.unary_formula_correct;
    cbv [cases_env term_params fin_match eq_rect]; reflexivity.
Qed.
Lemma variable_case_correct H k n t R :
  BC.rule_holds variable_case (cases_env H k (numeral n) t) R <->
  exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN i (finite_carrier n).
Proof.
  unfold variable_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct.
  assert (E : forall i,
    holds (scoped_indexF v6 v2 v0) (fin_match i (cases_env H k (numeral n) t)) <->
    IN i (finite_carrier n)).
  { intro i; apply scoped_index_formula_correct; apply EQ_refl. }
  setoid_rewrite E; cbv [cases_env term_params fin_match eq_rect]; reflexivity.
Qed.
Lemma binary_case_correct H k n t R tag binder :
  BC.rule_holds (binary_case tag binder) (cases_env H k n t) R <-> binary_step H R tag binder k n t.
Proof.
  unfold binary_case, binary_step; cbn [BC.rule_holds holds]; setoid_rewrite singleton_correct;
    setoid_rewrite BW.binary_formula_correct; setoid_rewrite BW.cutoff_formula_correct;
    setoid_rewrite BW.recursive_at_correct; cbv [cases_env term_params fin_match eq_rect]; reflexivity.
Qed.
Lemma term_cases_correct H k n t R :
  BC.rule_holds term_cases (cases_env H k (numeral n) t) R <->
  (exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l)) \/
  (exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN i (finite_carrier n)) \/
  binary_step H R 1 true k (numeral n) t \/ binary_step H R 3 true k (numeral n) t \/
  binary_step H R 4 false k (numeral n) t.
Proof.
  unfold term_cases; cbn [BC.rule_holds]; rewrite sort_case_correct, variable_case_correct,
    !binary_case_correct; reflexivity.
Qed.

Definition term_rule : BC.Rule 5 :=
  BC.some v2 (BC.some v3 (BC.some v3
    (BC.both (BC.guard (BW.nodeF v3 v2 v1 v0))
      (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v4
        (fin_match v5 (fin_match v6 (fin_match v7
          (fun z : Fin 0 => match z with end)))))))) term_cases)))).
Definition term_relation H := BC.least H term_rule (term_params H).
Lemma term_cases_ext H k n t k' n' t' R : EQ k k' -> EQ n n' -> EQ t t' ->
  (BC.rule_holds term_cases (cases_env H k n t) R <->
    BC.rule_holds term_cases (cases_env H k' n' t') R).
Proof.
  intros Ek En Et; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [cases_env term_params fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma term_step_correct H R k n t :
  BC.step term_rule (term_params H) R (BW.node k n t) <->
  IN k omega_codes /\ IN n omega_codes /\ IN t H /\ BC.rule_holds term_cases (cases_env H k n t) R.
Proof.
  unfold BC.step, term_rule; cbn [BC.rule_holds]; setoid_rewrite BW.node_formula_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [term_params fin_match eq_rect]; split.
  - intros [k' [Hk [n' [Hn [t' [Ht [E HC]]]]]]].
    destruct (BW.node_injective _ _ _ _ _ _ E) as [Ek [En Et]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    apply (proj2 (term_cases_ext H k n t k' n' t' R Ek En Et)).
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Hn [Ht HC]]]; exists k; split; [exact Hk |].
    exists n; split; [exact Hn |]. exists t; split; [exact Ht |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma term_relation_unfold H k n t :
  IN (BW.node k (numeral n) t) (term_relation H) <->
  IN (BW.node k (numeral n) t) H /\ IN k omega_codes /\ IN (numeral n) omega_codes /\ IN t H /\
    ((exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l)) \/
     (exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN i (finite_carrier n)) \/
     binary_step H (term_relation H) 1 true k (numeral n) t \/
     binary_step H (term_relation H) 3 true k (numeral n) t \/
     binary_step H (term_relation H) 4 false k (numeral n) t).
Proof.
  unfold term_relation at 1; rewrite BW.least_unfold, term_step_correct, term_cases_correct; reflexivity.
Qed.

Lemma sort_reconstruct n t :
  (exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l)) ->
  exists x : Term nat n, EQ t (DC.term_code x).
Proof.
  intros [l [Hl Et]]; apply omega_membership in Hl as [i Ei]; exists (𝓤 i).
  eapply EQ_tran; [exact Et |apply Couple_sound_right; exact Ei].
Qed.
Lemma variable_reconstruct n t :
  (exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN i (finite_carrier n)) ->
  exists x : Term nat n, EQ t (DC.term_code x).
Proof.
  intros [i [_ [Et Hi]]]; apply finite_carrier_membership in Hi as [j [Hj Ei]].
  destruct (fin_index_exists n j Hj) as [v Ev]; exists (var v).
  eapply EQ_tran; [exact Et |apply Couple_sound_right]. cbn [DC.term_code]; now rewrite Ev.
Qed.
Lemma binary_positive H R tag binder k n t :
  binary_step H R tag binder k n t -> exists p, EQ k (Sing p).
Proof. intros [p [_ [Ek _]]]; exists p; exact Ek. Qed.
Lemma binary_reconstruct H R tag (binder : bool) k n t :
  (forall m u, IN (BW.node (numeral k) (numeral m) u) R ->
    exists x : Term nat m, EQ u (DC.term_code x)) ->
  binary_step H R tag binder (numeral (S k)) (numeral n) t ->
  exists a : Term nat n, exists b : Term nat (if binder then S n else n),
    EQ t (BW.node (numeral tag) (DC.term_code a) (DC.term_code b)).
Proof.
  intros IH [p [_ [Ek [a [_ [b [_ [s [_ [[Et Es] [[_ RA] [_ RB]]]]]]]]]]]].
  apply EQ_Sing_EQ in Ek.
  assert (RA' : IN (BW.node (numeral k) (numeral n) a) R).
  { eapply IN_sound_left; [apply BW.node_congruent;
      [apply EQ_sym; exact Ek |apply EQ_refl |apply EQ_refl] |exact RA]. }
  assert (RB' : IN (BW.node (numeral k) (numeral (if binder then S n else n)) b) R).
  { eapply IN_sound_left; [apply BW.node_congruent;
      [apply EQ_sym; exact Ek |destruct binder; exact Es |apply EQ_refl] |exact RB]. }
  destruct (IH n a RA') as [A EA]; destruct (IH _ b RB') as [B EB].
  exists A, B; eapply EQ_tran; [exact Et |apply BW.node_congruent; [apply EQ_refl |exact EA |exact EB]].
Qed.

Theorem term_relation_sound H k n t :
  IN (BW.node (numeral k) (numeral n) t) (term_relation H) ->
  exists x : Term nat n, EQ t (DC.term_code x).
Proof.
  revert n t; induction k as [|k IH]; intros n t HX;
    apply term_relation_unfold in HX as [_ [_ [_ [_ HC]]]];
    destruct HC as [HS|[HV|[HP|[HL|HA]]]].
  all: try solve [apply sort_reconstruct; exact HS |apply variable_reconstruct; exact HV].
  all: try (match goal with
    | HB : binary_step _ _ _ _ (numeral 0) _ _ |- _ =>
      destruct (binary_positive _ _ _ _ _ _ _ HB) as [p E]; destruct (not_EQ_Vide_Sing p E)
    end).
  - destruct (binary_reconstruct H (term_relation H) 1 true k n t IH HP) as [A [B E]].
    exists (Π A B); exact E.
  - destruct (binary_reconstruct H (term_relation H) 3 true k n t IH HL) as [A [B E]].
    exists (lam A B); exact E.
  - destruct (binary_reconstruct H (term_relation H) 4 false k n t IH HA) as [A [B E]].
    exists (app A B); exact E.
Qed.

Fixpoint term_depth {n} (t : Term nat n) : nat :=
  match t with
  | 𝓤 _ | var _ => 0
  | Π a b | lam a b => S (Nat.max (term_depth a) (term_depth b))
  | app a b => S (Nat.max (term_depth a) (term_depth b))
  end.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma binary_complete R tag (binder : bool) k n a b :
  IN a H -> IN b H -> IN (BW.node (numeral k) (numeral n) a) R ->
  IN (BW.node (numeral k) (numeral (if binder then S n else n)) b) R ->
  binary_step H R tag binder (numeral (S k)) (numeral n) (BW.node (numeral tag) a b).
Proof.
  intros Ha Hb RA RB; exists (numeral k); split; [apply numeral_in_omega |].
  split; [apply EQ_refl |]; exists a; split; [exact Ha |]; exists b; split; [exact Hb |].
  exists (numeral (if binder then S n else n)); split; [apply numeral_in_omega |].
  split; [split; [apply EQ_refl |destruct binder; apply EQ_refl] |].
  split; split; try assumption; apply (BW.node_bound W H HW HH);
    try assumption; apply (DC.numeral_bound W H HO HH).
Qed.

Theorem term_relation_complete {n} (t : Term nat n) :
  forall k, term_depth t <= k ->
  IN (BW.node (numeral k) (numeral n) (DC.term_code t)) (term_relation H).
Proof.
  induction t; intros k Hdepth; apply term_relation_unfold.
  all: split; [apply (BW.node_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.numeral_bound W H HO HH) |
      apply (DC.term_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |]; split; [apply numeral_in_omega |];
    split; [apply (DC.term_code_bound W H HW HO HH) |].
  - left; exists (numeral l); split; [apply numeral_in_omega |apply EQ_refl].
  - right; right; left; destruct k as [|k]; cbn [term_depth] in Hdepth; [lia |].
    apply (binary_complete _ 1 true k n); try apply (DC.term_code_bound W H HW HO HH).
    + apply IHt1; eapply Nat.le_trans; [exact (Nat.le_max_l (term_depth t1) (term_depth t2)) |lia].
    + apply IHt2; eapply Nat.le_trans; [exact (Nat.le_max_r (term_depth t1) (term_depth t2)) |lia].
  - right; left; exists (numeral (DC.fin_index f)); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |apply finite_carrier_membership].
    exists (DC.fin_index f); split; [apply fin_index_bound |apply EQ_refl].
  - right; right; right; left; destruct k as [|k]; cbn [term_depth] in Hdepth; [lia |].
    apply (binary_complete _ 3 true k n); try apply (DC.term_code_bound W H HW HO HH).
    + apply IHt1; eapply Nat.le_trans; [exact (Nat.le_max_l (term_depth t1) (term_depth t2)) |lia].
    + apply IHt2; eapply Nat.le_trans; [exact (Nat.le_max_r (term_depth t1) (term_depth t2)) |lia].
  - right; right; right; right; destruct k as [|k]; cbn [term_depth] in Hdepth; [lia |].
    apply (binary_complete _ 4 false k n); try apply (DC.term_code_bound W H HW HO HH).
    + apply IHt1; eapply Nat.le_trans; [exact (Nat.le_max_l (term_depth t1) (term_depth t2)) |lia].
    + apply IHt2; eapply Nat.le_trans; [exact (Nat.le_max_r (term_depth t1) (term_depth t2)) |lia].
Qed.
End Envelope.

(** Free environment: code, scope, H, omega, Power omega, Power H, zero. *)
Definition formula_env H n t := fin_match t (fin_match n (fin_match H
  (fin_match omega_codes (fin_match (Power omega_codes) (fin_match (Power H)
    (fin_match Vide (fun z : Fin 0 => match z with end))))))).
Definition term_certificate : Formula 8 := BW.least_setF term_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v7
    (fun z : Fin 0 => match z with end))))) v3 v6 v0.
Definition term_formula : Formula 7 :=
  ex v5 (conj term_certificate (ex v4 (BW.node_memberF v1 v0 v3 v2))).
Lemma term_certificate_correct H n t D :
  holds term_certificate (fin_match D (formula_env H n t)) <-> EQ D (term_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 4 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem term_formula_graph H n t :
  holds term_formula (formula_env H n t) <->
  exists k, IN (BW.node (numeral k) n t) (term_relation H).
Proof.
  unfold term_formula; cbn [holds]; split.
  - intros [D [_ [ED [k [Hk HX]]]]]; apply term_certificate_correct in ED;
      apply BW.node_member_correct in HX.
    apply omega_membership in Hk as [i Ei]; exists i.
    eapply IN_sound_left; [apply BW.node_congruent; [exact Ei |apply EQ_refl |apply EQ_refl] |].
    eapply IN_sound_right; [exact ED |exact HX].
  - intros [k HX]; exists (term_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply term_certificate_correct, EQ_refl |].
    exists (numeral k); split; [apply numeral_in_omega |apply BW.node_member_correct; exact HX].
Qed.
Theorem term_formula_sound H n t :
  holds term_formula (formula_env H (numeral n) t) -> exists x : Term nat n, EQ t (DC.term_code x).
Proof. rewrite term_formula_graph; intros [k HX]; exact (term_relation_sound H k n t HX). Qed.
Theorem original_term_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n t :
  holds term_formula (formula_env H (numeral n) t) <-> exists x : Term nat n, EQ t (DC.term_code x).
Proof.
  split; [apply term_formula_sound |].
  intros [x E]; apply term_formula_graph; exists (term_depth x).
  eapply IN_sound_left; [apply BW.node_congruent;
    [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E] |].
  apply (term_relation_complete W H HW HO HH); apply Nat.le_refl.
Qed.
Lemma term_formula_ext H n n' t t' : EQ n n' -> EQ t t' ->
  (holds term_formula (formula_env H n t) <-> holds term_formula (formula_env H n' t')).
Proof.
  intros En Et; apply holds_extensional; intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

(** Context length itself supplies the well-founded counter. Declaration
    types are recognized by the complete term formula, not by a native table. *)
Definition recursive_pair {n} (H a b : Fin n) : BC.Rule n :=
  BC.some H (BC.both (BC.guard (coupleF v0 (fsucc a) (fsucc b))) (BC.recursive v0)).
Lemma recursive_pair_correct {n} (r : Fin n -> Ens) H a b R :
  BC.rule_holds (recursive_pair H a b) r R <->
  IN (Couple (r a) (r b)) (r H) /\ IN (Couple (r a) (r b)) R.
Proof.
  unfold recursive_pair; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    cbn [fin_match]; split.
  - intros [j [Hj [E HR]]]; split; eapply IN_sound_left;
      [exact E |exact Hj |exact E |exact HR].
  - intros [HJ HR]; exists (Couple (r a) (r b)); split; [exact HJ |].
    split; [apply EQ_refl |exact HR].
Qed.
Definition pair_memberF {n} (R a b : Fin n) : Formula n :=
  ex R (coupleF v0 (fsucc a) (fsucc b)).
Lemma pair_member_correct {n} (r : Fin n -> Ens) R a b :
  holds (pair_memberF R a b) r <-> IN (Couple (r a) (r b)) (r R).
Proof.
  unfold pair_memberF; cbn [holds]; setoid_rewrite couple_correct;
    cbn [fin_match]; split.
  - intros [j [Hj E]]; eapply IN_sound_left; [exact E |exact Hj].
  - intro HR; exists (Couple (r a) (r b)); split; [exact HR |apply EQ_refl].
Qed.

Definition context_params H := fin_match H (fin_match omega_codes
  (fin_match (Power omega_codes) (fin_match (Power H)
    (fin_match Vide (fun z : Fin 0 => match z with end))))).
Definition context_termF : Formula 10 := rename_formula
  (fin_match v0 (fin_match v2 (fin_match v5 (fin_match v6 (fin_match v7
    (fin_match v8 (fin_match v9 (fun z : Fin 0 => match z with end)))))))) term_formula.
Definition context_cases : BC.Rule 7 :=
  BC.either (BC.guard (conj (emptyF v1) (emptyF v0)))
    (BC.some v3 (BC.both (BC.guard (singletonF v2 v0))
      (BC.some v3 (BC.some v4
        (BC.both (BC.guard (conj (coupleF v3 v1 v0) context_termF))
          (recursive_pair v5 v2 v1)))))).
Definition context_step H R n G :=
  (EQ n Vide /\ EQ G Vide) \/
  exists p, IN p omega_codes /\ EQ n (Sing p) /\
    exists D, IN D H /\ exists A, IN A H /\
      (EQ G (Couple D A) /\ holds term_formula (formula_env H p A)) /\
      IN (Couple p D) H /\ IN (Couple p D) R.
Lemma context_cases_correct H n G R :
  BC.rule_holds context_cases (formula_env H n G) R <-> context_step H R n G.
Proof.
  unfold context_cases, context_termF; cbn [BC.rule_holds holds].
  setoid_rewrite empty_correct; setoid_rewrite singleton_correct; setoid_rewrite couple_correct;
    setoid_rewrite recursive_pair_correct; setoid_rewrite holds_rename.
  assert (E : forall p D A,
    holds term_formula
      (fun i => fin_match A (fin_match D (fin_match p (formula_env H n G)))
        ((fin_match v0 (fin_match v2 (fin_match v5 (fin_match v6 (fin_match v7
          (fin_match v8 (fin_match v9 (fun z : Fin 0 => match z with end)))))))) i)) <->
    holds term_formula (formula_env H p A)).
  { intros; apply holds_extensional. intro z.
    do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z. }
  setoid_rewrite E; cbv [context_step formula_env fin_match eq_rect]; reflexivity.
Qed.
Definition context_rule : BC.Rule 6 :=
  BC.some v2 (BC.some v2 (BC.both (BC.guard (coupleF v2 v1 v0))
    (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4
      (fin_match v5 (fin_match v6 (fin_match v7
        (fun z : Fin 0 => match z with end)))))))) context_cases))).
Definition context_relation H := BC.least H context_rule (context_params H).
Lemma context_cases_ext H n G n' G' R : EQ n n' -> EQ G G' ->
  (BC.rule_holds context_cases (formula_env H n G) R <->
    BC.rule_holds context_cases (formula_env H n' G') R).
Proof.
  intros En EG; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma context_step_correct H R n G :
  BC.step context_rule (context_params H) R (Couple n G) <->
  IN n omega_codes /\ IN G H /\ BC.rule_holds context_cases (formula_env H n G) R.
Proof.
  unfold BC.step, context_rule; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [context_params fin_match eq_rect]; split.
  - intros [n' [Hn [G' [HG [E HC]]]]].
    pose proof (Couple_inj_left _ _ _ _ E) as En;
      pose proof (Couple_inj_right _ _ _ _ E) as EG.
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact EG |exact HG] |].
    apply (proj2 (context_cases_ext H n G n' G' R En EG)).
    refine (proj1 (BC.rule_extensional context_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
  - intros [Hn [HG HC]]; exists n; split; [exact Hn |].
    exists G; split; [exact HG |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional context_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma context_relation_unfold H n G :
  IN (Couple n G) (context_relation H) <->
  IN (Couple n G) H /\ IN n omega_codes /\ IN G H /\ context_step H (context_relation H) n G.
Proof.
  unfold context_relation at 1; rewrite BW.least_unfold, context_step_correct, context_cases_correct; reflexivity.
Qed.
Theorem context_relation_sound H n G :
  IN (Couple (numeral n) G) (context_relation H) -> exists D : Ctx nat n, EQ G (DC.context_code D).
Proof.
  revert G; induction n as [|n IH]; intros G HX;
    apply context_relation_unfold in HX as [_ [_ [_ HC]]].
  - destruct HC as [[_ EG]|[p [_ [En _]]]];
      [exists ε; exact EG |destruct (not_EQ_Vide_Sing p En)].
  - destruct HC as [[En _]|[p [_ [En [D [_ [A [_ [[EG HT] [_ HR]]]]]]]]]];
      [destruct (not_EQ_Sing_Vide (numeral n) En) |].
    apply EQ_Sing_EQ in En.
    assert (HR' : IN (Couple (numeral n) D) (context_relation H)).
    { eapply IN_sound_left; [apply Couple_sound_left, EQ_sym; exact En |exact HR]. }
    destruct (IH D HR') as [D' ED].
    apply (proj1 (term_formula_ext H p (numeral n) A A (EQ_sym _ _ En) (EQ_refl A))) in HT.
    destruct (term_formula_sound H n A HT) as [T ET]. exists (D' & T).
    eapply EQ_tran; [exact EG |].
    eapply EQ_tran; [apply Couple_sound_left; exact ED |apply Couple_sound_right; exact ET].
Qed.

Section ContextEnvelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem context_relation_complete {n} (G : Ctx nat n) :
  IN (Couple (numeral n) (DC.context_code G)) (context_relation H).
Proof.
  induction G as [|n G IH A]; apply context_relation_unfold.
  all: split; [apply (DC.pair_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |]; split; [apply (DC.context_code_bound W H HW HO HH) |].
  - left; split; apply EQ_refl.
  - right; exists (numeral n); split; [apply numeral_in_omega |]; split; [apply EQ_refl |].
    exists (DC.context_code G); split; [apply (DC.context_code_bound W H HW HO HH) |].
    exists (DC.term_code A); split; [apply (DC.term_code_bound W H HW HO HH) |].
    split; [split; [apply EQ_refl |] |].
    + apply (original_term_formula_correct W H HW HO HH); exists A; apply EQ_refl.
    + split; [|exact IH]; apply (DC.pair_bound W H HW HH);
        [apply (DC.numeral_bound W H HO HH) |apply (DC.context_code_bound W H HW HO HH)].
Qed.
End ContextEnvelope.

Definition context_certificate : Formula 8 := BW.least_setF context_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6 (fin_match v7
    (fun z : Fin 0 => match z with end)))))) v3 v6 v0.
Definition context_formula : Formula 7 := ex v5
  (conj context_certificate (pair_memberF v0 v2 v1)).
Lemma context_certificate_correct H n G D :
  holds context_certificate (fin_match D (formula_env H n G)) <-> EQ D (context_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 5 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem context_formula_graph H n G :
  holds context_formula (formula_env H n G) <-> IN (Couple n G) (context_relation H).
Proof.
  unfold context_formula; cbn [holds]; split.
  - intros [D [_ [ED HX]]]; apply context_certificate_correct in ED; apply pair_member_correct in HX.
    eapply IN_sound_right; [exact ED |exact HX].
  - intro HX; exists (context_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply context_certificate_correct, EQ_refl |apply pair_member_correct; exact HX].
Qed.
Theorem context_formula_sound H n G :
  holds context_formula (formula_env H (numeral n) G) -> exists D : Ctx nat n, EQ G (DC.context_code D).
Proof. rewrite context_formula_graph; apply context_relation_sound. Qed.
Theorem original_context_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n G :
  holds context_formula (formula_env H (numeral n) G) <-> exists D : Ctx nat n, EQ G (DC.context_code D).
Proof.
  split; [apply context_formula_sound |]. intros [D E]; apply context_formula_graph.
  eapply IN_sound_left; [apply Couple_sound_right, EQ_sym; exact E |].
  exact (context_relation_complete W H HW HO HH D).
Qed.

(** Valuation tuples are also reconstructed, not assumed to be native
    sequences. Their entries lie in H, with no class/function choice used. *)
Definition valuation_cases : BC.Rule 7 :=
  BC.either (BC.guard (conj (emptyF v1) (emptyF v0)))
    (BC.some v3 (BC.both (BC.guard (singletonF v2 v0))
      (BC.some v3 (BC.some v4 (BC.both (BC.guard (coupleF v3 v1 v0))
        (recursive_pair v5 v2 v0)))))).
Definition valuation_step H R n r :=
  (EQ n Vide /\ EQ r Vide) \/
  exists p, IN p omega_codes /\ EQ n (Sing p) /\
    exists x, IN x H /\ exists tail, IN tail H /\
      EQ r (Couple x tail) /\ IN (Couple p tail) H /\ IN (Couple p tail) R.
Lemma valuation_cases_correct H n r R :
  BC.rule_holds valuation_cases (formula_env H n r) R <-> valuation_step H R n r.
Proof.
  unfold valuation_cases, valuation_step; cbn [BC.rule_holds holds].
  setoid_rewrite empty_correct; setoid_rewrite singleton_correct; setoid_rewrite couple_correct;
    setoid_rewrite recursive_pair_correct; cbv [formula_env fin_match eq_rect]; reflexivity.
Qed.
Definition valuation_rule : BC.Rule 6 :=
  BC.some v2 (BC.some v2 (BC.both (BC.guard (coupleF v2 v1 v0))
    (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4
      (fin_match v5 (fin_match v6 (fin_match v7
        (fun z : Fin 0 => match z with end)))))))) valuation_cases))).
Definition valuation_relation H := BC.least H valuation_rule (context_params H).
Lemma valuation_cases_ext H n r n' r' R : EQ n n' -> EQ r r' ->
  (BC.rule_holds valuation_cases (formula_env H n r) R <->
    BC.rule_holds valuation_cases (formula_env H n' r') R).
Proof.
  intros En Er; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 7 (dependent elimination z as [fzero | fsucc z];
    [cbv [formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma valuation_step_correct H R n r :
  BC.step valuation_rule (context_params H) R (Couple n r) <->
  IN n omega_codes /\ IN r H /\ BC.rule_holds valuation_cases (formula_env H n r) R.
Proof.
  unfold BC.step, valuation_rule; cbn [BC.rule_holds]; setoid_rewrite couple_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [context_params fin_match eq_rect]; split.
  - intros [n' [Hn [r' [Hr [E HC]]]]].
    pose proof (Couple_inj_left _ _ _ _ E) as En;
      pose proof (Couple_inj_right _ _ _ _ E) as Er.
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Er |exact Hr] |].
    apply (proj2 (valuation_cases_ext H n r n' r' R En Er)).
    refine (proj1 (BC.rule_extensional valuation_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
  - intros [Hn [Hr HC]]; exists n; split; [exact Hn |].
    exists r; split; [exact Hr |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional valuation_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 7 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma valuation_relation_unfold H n r :
  IN (Couple n r) (valuation_relation H) <->
  IN (Couple n r) H /\ IN n omega_codes /\ IN r H /\ valuation_step H (valuation_relation H) n r.
Proof.
  unfold valuation_relation at 1; rewrite BW.least_unfold, valuation_step_correct, valuation_cases_correct; reflexivity.
Qed.
Theorem valuation_relation_sound H n r :
  IN (Couple (numeral n) r) (valuation_relation H) ->
  exists rho : Fin n -> Ens, (forall i, IN (rho i) H) /\ EQ r (DC.valuation_code rho).
Proof.
  revert r; induction n as [|n IH]; intros r HX;
    apply valuation_relation_unfold in HX as [_ [_ [_ HC]]].
  - destruct HC as [[_ Er]|[p [_ [En _]]]];
      [exists (fun i : Fin 0 => match i with end); split;
        [intro i; dependent elimination i |exact Er] |destruct (not_EQ_Vide_Sing p En)].
  - destruct HC as [[En _]|[p [_ [En [x [Hx [tail [_ [Er [_ HR]]]]]]]]]];
      [destruct (not_EQ_Sing_Vide (numeral n) En) |].
    apply EQ_Sing_EQ in En.
    assert (HR' : IN (Couple (numeral n) tail) (valuation_relation H)).
    { eapply IN_sound_left; [apply Couple_sound_left, EQ_sym; exact En |exact HR]. }
    destruct (IH tail HR') as [rho [HB E]]; exists (fin_match x rho); split.
    + intro i; dependent elimination i; cbn [fin_match]; [exact Hx |apply HB].
    + eapply EQ_tran; [exact Er |apply Couple_sound_right; exact E].
Qed.

Section ValuationEnvelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem valuation_relation_complete {n} (rho : Fin n -> Ens) :
  (forall i, IN (rho i) H) ->
  IN (Couple (numeral n) (DC.valuation_code rho)) (valuation_relation H).
Proof.
  revert rho; induction n as [|n IH]; intros rho HB; apply valuation_relation_unfold.
  all: split; [apply (DC.pair_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.valuation_code_bound W H HW HO HH); exact HB] |].
  all: split; [apply numeral_in_omega |];
    split; [apply (DC.valuation_code_bound W H HW HO HH); exact HB |].
  - left; split; apply EQ_refl.
  - right; exists (numeral n); split; [apply numeral_in_omega |]; split; [apply EQ_refl |].
    exists (rho fzero); split; [apply HB |].
    exists (DC.valuation_code (fun i => rho (fsucc i))); split.
    + apply (DC.valuation_code_bound W H HW HO HH); intro i; apply HB.
    + split; [apply EQ_refl |]. split.
      * apply (DC.pair_bound W H HW HH); [apply (DC.numeral_bound W H HO HH) |].
        apply (DC.valuation_code_bound W H HW HO HH); intro i; apply HB.
      * apply IH; intro i; apply HB.
Qed.
End ValuationEnvelope.

Definition valuation_certificate : Formula 8 := BW.least_setF valuation_rule
  (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6 (fin_match v7
    (fun z : Fin 0 => match z with end)))))) v3 v6 v0.
Definition valuation_formula : Formula 7 := ex v5
  (conj valuation_certificate (pair_memberF v0 v2 v1)).
Lemma valuation_certificate_correct H n r D :
  holds valuation_certificate (fin_match D (formula_env H n r)) <-> EQ D (valuation_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]. intro z.
  do 5 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem valuation_formula_graph H n r :
  holds valuation_formula (formula_env H n r) <-> IN (Couple n r) (valuation_relation H).
Proof.
  unfold valuation_formula; cbn [holds]; split.
  - intros [D [_ [ED HX]]]; apply valuation_certificate_correct in ED; apply pair_member_correct in HX.
    eapply IN_sound_right; [exact ED |exact HX].
  - intro HX; exists (valuation_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply valuation_certificate_correct, EQ_refl |apply pair_member_correct; exact HX].
Qed.
Theorem valuation_formula_sound H n r :
  holds valuation_formula (formula_env H (numeral n) r) ->
  exists rho : Fin n -> Ens, (forall i, IN (rho i) H) /\ EQ r (DC.valuation_code rho).
Proof. rewrite valuation_formula_graph; apply valuation_relation_sound. Qed.
Theorem original_valuation_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n r :
  holds valuation_formula (formula_env H (numeral n) r) <->
  exists rho : Fin n -> Ens, (forall i, IN (rho i) H) /\ EQ r (DC.valuation_code rho).
Proof.
  split; [apply valuation_formula_sound |]. intros [rho [HB E]]; apply valuation_formula_graph.
  eapply IN_sound_left; [apply Couple_sound_right, EQ_sym; exact E |].
  exact (valuation_relation_complete W H HW HO HH rho HB).
Qed.

Theorem term_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 6 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula term_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.
Theorem context_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 7 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula context_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.
Theorem valuation_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 7 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula valuation_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions scoped_index_formula_correct.
Print Assumptions term_cases_correct.
Print Assumptions term_relation_sound.
Print Assumptions term_relation_complete.
Print Assumptions term_formula_graph.
Print Assumptions term_formula_sound.
Print Assumptions original_term_formula_correct.
Print Assumptions term_candidate_exists_in_BZC.
Print Assumptions context_cases_correct.
Print Assumptions context_relation_sound.
Print Assumptions context_relation_complete.
Print Assumptions context_formula_graph.
Print Assumptions context_formula_sound.
Print Assumptions original_context_formula_correct.
Print Assumptions context_candidate_exists_in_BZC.
Print Assumptions valuation_cases_correct.
Print Assumptions valuation_relation_sound.
Print Assumptions valuation_relation_complete.
Print Assumptions valuation_formula_graph.
Print Assumptions valuation_formula_sound.
Print Assumptions original_valuation_formula_correct.
Print Assumptions valuation_candidate_exists_in_BZC.
End BoundedScoping.
