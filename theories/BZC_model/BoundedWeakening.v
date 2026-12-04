(** Bounded least-closure construction of de Bruijn weakening. The operation
    agrees with ORIGINAL Syntax.rename, including both lambda annotations
    and bodies. It is a prerequisite for the original typing guards, not a
    replacement typing relation or a completed material soundness theorem. *)
From Stdlib Require Import Arith.PeanoNat.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedSyntax.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedWeakening.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.
Module BS := BoundedSyntax.BoundedSyntax.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (fsucc (fsucc fzero)).
Local Abbreviation v3 := (fsucc (fsucc (fsucc fzero))).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Abbreviation v8 := (fsucc v7).
Local Abbreviation v9 := (fsucc v8).
Local Abbreviation v10 := (fsucc v9).
Local Definition up3 {n} (i : Fin n) := fsucc (fsucc (fsucc i)).

Definition node a b c := Couple a (Couple b c).
(** All auxiliary witnesses are bounded INSIDE the supplied node. No
    hierarchy premise is needed for this purely structural certificate. *)
Definition nodeF {n} (j a b c : Fin n) : Formula n :=
  ex j (ex fzero (ex fzero (conj (coupleF (up3 j) (up3 a) v0)
    (coupleF v0 (up3 b) (up3 c))))).

Lemma node_formula_correct {n} (r : Fin n -> Ens) j a b c :
  holds (nodeF j a b c) r <-> EQ (r j) (node (r a) (r b) (r c)).
Proof.
  unfold nodeF; cbn [holds]; setoid_rewrite couple_correct; cbn [fin_match up3]. split.
  - intros [x [Hx [y [Hy [p [Hp [Ej Ep]]]]]]].
    eapply EQ_tran; [exact Ej |apply Couple_sound_right; exact Ep].
  - intro E; exists (Paire Vide (Sing (Couple (r b) (r c)))); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_right].
    + exists (Sing (Couple (r b) (r c))); split; [apply IN_Paire_right |].
      exists (Couple (r b) (r c)); split; [apply IN_Sing |].
      split; [exact E |apply EQ_refl].
Qed.

Lemma node_congruent a a' b b' c c' : EQ a a' -> EQ b b' -> EQ c c' ->
  EQ (node a b c) (node a' b' c').
Proof.
  intros Ea Eb Ec; eapply EQ_tran; [apply Couple_sound_left; exact Ea |].
  apply Couple_sound_right; eapply EQ_tran;
    [apply Couple_sound_left; exact Eb |apply Couple_sound_right; exact Ec].
Qed.
Lemma node_injective a b c a' b' c' : EQ (node a b c) (node a' b' c') ->
  EQ a a' /\ EQ b b' /\ EQ c c'.
Proof.
  intro E; split; [exact (Couple_inj_left _ _ _ _ E) |].
  pose proof (Couple_inj_right _ _ _ _ E) as E'; split;
    [exact (Couple_inj_left _ _ _ _ E') |exact (Couple_inj_right _ _ _ _ E')].
Qed.

Definition recursive_at {n} (H a b c : Fin n) : BC.Rule n :=
  BC.some H (BC.both (BC.guard (nodeF v0 (fsucc a) (fsucc b) (fsucc c))) (BC.recursive v0)).
Lemma recursive_at_correct {n} (r : Fin n -> Ens) H a b c R :
  BC.rule_holds (recursive_at H a b c) r R <->
  IN (node (r a) (r b) (r c)) (r H) /\ IN (node (r a) (r b) (r c)) R.
Proof.
  unfold recursive_at; cbn [BC.rule_holds]; setoid_rewrite node_formula_correct;
    cbn [fin_match]; split.
  - intros [j [Hj [E HR]]]; split; eapply IN_sound_left; [exact E |exact Hj |exact E |exact HR].
  - intros [HJ HR]; exists (node (r a) (r b) (r c)); split; [exact HJ |].
    split; [apply EQ_refl |exact HR].
Qed.

Fixpoint bump_index (k i : nat) : nat :=
  match k, i with 0, i => S i | S _, 0 => 0 | S k, S i => S (bump_index k i) end.
Fixpoint bump (k : nat) {n} : Fin n -> Fin (S n) :=
  match k with
  | 0 => fsucc
  | S k => match n with
    | 0 => fun i => match i with end
    | S n => weak (@bump k n)
    end
  end.
Lemma bump_index_correct k {n} (i : Fin n) :
  DC.fin_index (bump k i) = bump_index k (DC.fin_index i).
Proof.
  revert n i; induction k; intros n i; [reflexivity |].
  dependent elimination i; cbn [bump weak fin_match DC.fin_index bump_index]; [reflexivity |].
  f_equal; apply IHk.
Qed.
Lemma bump_wr m n (i : Fin (m+n)) : bump m i = @wr m n i.
Proof.
  induction m; [reflexivity |].
  dependent elimination i; cbn [Nat.add bump wr weak fin_match]; [reflexivity |].
  f_equal; apply IHm.
Qed.

Fixpoint rename_rule {n m} (f : Fin n -> Fin m) (p : BC.Rule n) : BC.Rule m :=
  match p in BC.Rule k return (Fin k -> Fin m) -> BC.Rule m with
  | @BC.guard _ p => fun f => BC.guard (rename_formula f p)
  | @BC.recursive _ j => fun f => BC.recursive (f j)
  | @BC.both _ p q => fun f => BC.both (rename_rule f p) (rename_rule f q)
  | @BC.either _ p q => fun f => BC.either (rename_rule f p) (rename_rule f q)
  | @BC.given _ p q => fun f => BC.given (rename_formula f p) (rename_rule f q)
  | @BC.every _ b p => fun f => BC.every (f b) (rename_rule (weak f) p)
  | @BC.some _ b p => fun f => BC.some (f b) (rename_rule (weak f) p)
  end f.

Lemma rename_rule_correct {n} (p : BC.Rule n) :
  forall m (f : Fin n -> Fin m) r R,
  BC.rule_holds (rename_rule f p) r R <->
  BC.rule_holds p (fun i => r (f i)) R.
Proof.
  induction p; intros m f r R; cbn [rename_rule BC.rule_holds].
  - apply holds_rename.
  - reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite holds_rename, IHp; reflexivity.
  - assert (E : forall x,
      BC.rule_holds (rename_rule (weak f) p) (fin_match x r) R <->
      BC.rule_holds p (fin_match x (fun i => r (f i))) R).
    { intro x; rewrite IHp. apply BC.rule_extensional; [|apply EQ_refl].
      intro i; dependent elimination i; apply EQ_refl. }
    setoid_rewrite E; reflexivity.
  - assert (E : forall x,
      BC.rule_holds (rename_rule (weak f) p) (fin_match x r) R <->
      BC.rule_holds p (fin_match x (fun i => r (f i))) R).
    { intro x; rewrite IHp. apply BC.rule_extensional; [|apply EQ_refl].
      intro i; dependent elimination i; apply EQ_refl. }
    setoid_rewrite E; reflexivity.
Qed.

(** Index cases. Environment: result, input, cutoff, H, omega. *)
Definition index_cases : BC.Rule 5 :=
  BC.either (BC.guard (conj (emptyF v2) (singletonF v0 v1)))
    (BC.some v4 (BC.both (BC.guard (singletonF v3 v0))
      (BC.either (BC.guard (conj (emptyF v2) (emptyF v1)))
        (BC.some v5 (BC.some v6
          (BC.both (BC.guard (conj (singletonF v4 v1) (singletonF v3 v0)))
            (recursive_at v6 v2 v1 v0))))))).
Definition index_env (H k i j : Ens) := fin_match j (fin_match i (fin_match k
  (fin_match H (fin_match omega_codes (fun x : Fin 0 => match x with end))))).

Lemma index_cases_correct H k i j R :
  BC.rule_holds index_cases (index_env H k i j) R <->
  (EQ k Vide /\ EQ j (Sing i)) \/
  exists p, IN p omega_codes /\ EQ k (Sing p) /\
    ((EQ i Vide /\ EQ j Vide) \/ exists q, IN q omega_codes /\
      exists u, IN u omega_codes /\ EQ i (Sing q) /\ EQ j (Sing u) /\
        IN (node p q u) H /\ IN (node p q u) R).
Proof.
  unfold index_cases; cbn [BC.rule_holds holds].
  setoid_rewrite empty_correct; setoid_rewrite singleton_correct;
    setoid_rewrite recursive_at_correct; cbv [index_env fin_match eq_rect].
  split; intros [H0|[p [Hp [Ek HS]]]]; [left; exact H0 | |left; exact H0 |].
  all: right; exists p; split; [exact Hp |]; split; [exact Ek |].
  all: destruct HS as [H0|[q [Hq [u [Hu HU]]]]]; [left; exact H0 |].
  all: right; exists q; split; [exact Hq |]; exists u; split; [exact Hu |]; tauto.
Qed.

(** Root environment: judgment, H, omega. *)
Definition index_rule : BC.Rule 3 :=
  BC.some v2 (BC.some v3 (BC.some v4
    (BC.both (BC.guard (nodeF v3 v2 v1 v0))
      (rename_rule
        (fin_match v0 (fin_match v1 (fin_match v2
          (fin_match v4 (fin_match v5 (fun x : Fin 0 => match x with end))))))
        index_cases)))).

Definition index_params H := fin_match H
  (fin_match omega_codes (fun x : Fin 0 => match x with end)).
Definition index_relation H := BC.least H index_rule (index_params H).

Lemma index_cases_ext H k i j k' i' j' R :
  EQ k k' -> EQ i i' -> EQ j j' ->
  (BC.rule_holds index_cases (index_env H k i j) R <->
   BC.rule_holds index_cases (index_env H k' i' j') R).
Proof.
  intros Ek Ei Ej; apply BC.rule_extensional; [|apply EQ_refl].
  intro z; do 5 (dependent elimination z as [fzero | fsucc z];
    [cbv [index_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Lemma index_step_correct H R k i j :
  BC.step index_rule (index_params H) R (node k i j) <->
  IN k omega_codes /\ IN i omega_codes /\ IN j omega_codes /\
    BC.rule_holds index_cases (index_env H k i j) R.
Proof.
  unfold BC.step, index_rule; cbn [BC.rule_holds].
  setoid_rewrite node_formula_correct; setoid_rewrite rename_rule_correct.
  cbv [index_params fin_match eq_rect]. split.
  - intros [k' [Hk [i' [Hi [j' [Hj [E HP]]]]]]].
    destruct (node_injective _ _ _ _ _ _ E) as [Ek [Ei Ej]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ei |exact Hi] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ej |exact Hj] |].
    apply (proj2 (index_cases_ext H k i j k' i' j' R Ek Ei Ej)).
    exact HP.
  - intros [Hk [Hi [Hj HP]]]. exists k; split; [exact Hk |].
    exists i; split; [exact Hi |]. exists j; split; [exact Hj |].
    split; [apply EQ_refl |exact HP].
Qed.

Lemma least_unfold {n} H (p : BC.Rule (S n)) params x :
  IN x (BC.least H p params) <->
  IN x H /\ BC.step p params (BC.least H p params) x.
Proof.
  split; intro HX.
  - apply BC.advance_spec. eapply IN_sound_right;
      [apply BC.least_fixed_point |exact HX].
  - eapply IN_sound_right; [apply EQ_sym, BC.least_fixed_point |].
    apply BC.advance_spec; exact HX.
Qed.

Lemma index_relation_unfold H k i j :
  IN (node k i j) (index_relation H) <->
  IN (node k i j) H /\ IN k omega_codes /\ IN i omega_codes /\
    IN j omega_codes /\ BC.rule_holds index_cases (index_env H k i j) (index_relation H).
Proof. unfold index_relation at 1; rewrite least_unfold, index_step_correct; reflexivity. Qed.

Theorem index_relation_sound H k i j :
  IN (node (numeral k) (numeral i) j) (index_relation H) ->
  EQ j (numeral (bump_index k i)).
Proof.
  revert i j; induction k as [|k IH]; intros i j HX;
    apply index_relation_unfold in HX as [_ [_ [_ [_ HX]]]];
    apply index_cases_correct in HX.
  - destruct HX as [[_ E]|[p [_ [E _]]]]; [exact E |].
    destruct (not_EQ_Vide_Sing p E).
  - destruct HX as [[E _]|[p [_ [E HP]]]];
      [destruct (not_EQ_Sing_Vide (numeral k) E) |].
    apply EQ_Sing_EQ in E. destruct i as [|i].
    + destruct HP as [[_ Ej]|[q [_ [u [_ [Ei _]]]]]];
        [exact Ej |destruct (not_EQ_Vide_Sing q Ei)].
    + destruct HP as [[Ei _]|[q [_ [u [_ [Ei [Ej [_ HR]]]]]]]];
        [destruct (not_EQ_Sing_Vide (numeral i) Ei) |].
      apply EQ_Sing_EQ in Ei.
      assert (HU : IN (node (numeral k) (numeral i) u) (index_relation H)).
      { eapply IN_sound_left; [apply node_congruent;
          [apply EQ_sym; exact E |apply EQ_sym; exact Ei |apply EQ_refl] |exact HR]. }
      eapply EQ_tran; [exact Ej |apply Sing_sound; apply IH; exact HU].
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma node_bound a b c : IN a H -> IN b H -> IN c H -> IN (node a b c) H.
Proof. intros Ha Hb Hc; apply (DC.pair_bound W H HW HH); [exact Ha |].
  apply (DC.pair_bound W H HW HH); assumption. Qed.

Theorem index_relation_complete k i :
  IN (node (numeral k) (numeral i) (numeral (bump_index k i))) (index_relation H).
Proof.
  revert i; induction k as [|k IH]; intro i; apply index_relation_unfold.
  all: split; [apply node_bound; apply (DC.numeral_bound W H HO HH) |].
  all: split; [apply numeral_in_omega |]; split; [apply numeral_in_omega |].
  all: split; [apply numeral_in_omega |]; apply index_cases_correct.
  - left; split; apply EQ_refl.
  - right; exists (numeral k); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |]. destruct i as [|i].
    + left; split; apply EQ_refl.
    + right; exists (numeral i); split; [apply numeral_in_omega |].
      exists (numeral (bump_index k i)); split; [apply numeral_in_omega |].
      split; [apply EQ_refl |]. split; [apply EQ_refl |].
      split; [apply node_bound; apply (DC.numeral_bound W H HO HH) |apply IH].
Qed.

Theorem index_relation_correct k i j :
  IN (node (numeral k) (numeral i) j) (index_relation H) <->
  EQ j (numeral (bump_index k i)).
Proof.
  split; [apply index_relation_sound |]. intro E; eapply IN_sound_left.
  - apply node_congruent; [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E].
  - apply index_relation_complete.
Qed.
End Envelope.

(** Closed numeral and tagged-constructor certificates. Witnesses are
    bounded inside the encoded value, not in an unspecified ambient class. *)
Fixpoint numeralF {n} (k : nat) (x : Fin n) : Formula n :=
  match k with
  | 0 => emptyF x
  | S k => ex x (conj (singletonF (fsucc x) v0) (numeralF k v0))
  end.
Lemma numeral_formula_correct k : forall n (r : Fin n -> Ens) x,
  holds (numeralF k x) r <-> EQ (r x) (numeral k).
Proof.
  induction k; intros n r x; cbn [numeralF]; [apply empty_correct |].
  cbn [holds]; setoid_rewrite singleton_correct; setoid_rewrite IHk.
  cbv [fin_match eq_rect]; split.
  - intros [p [_ [E Ep]]]; eapply EQ_tran; [exact E |apply Sing_sound; exact Ep].
  - intro E; exists (numeral k); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Sing].
    + split; [exact E |apply EQ_refl].
Qed.

Definition unaryF {n} tag (t a : Fin n) : Formula n :=
  ex t (ex v0 (conj (numeralF tag v0)
    (coupleF (fsucc (fsucc t)) v0 (fsucc (fsucc a))))).
Lemma unary_formula_correct {n} (r : Fin n -> Ens) tag t a :
  holds (unaryF tag t a) r <-> EQ (r t) (Couple (numeral tag) (r a)).
Proof.
  unfold unaryF; cbn [holds]; setoid_rewrite numeral_formula_correct;
    setoid_rewrite couple_correct; cbv [fin_match eq_rect]; split.
  - intros [s [_ [z [_ [Ez Et]]]]]; eapply EQ_tran;
      [exact Et |apply Couple_sound_left; exact Ez].
  - intro E; exists (Sing (numeral tag)); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_left].
    + exists (numeral tag); split; [apply IN_Sing |].
      split; [apply EQ_refl |exact E].
Qed.

Definition binaryF {n} tag (t a b : Fin n) : Formula n :=
  ex t (ex v0 (conj (numeralF tag v0)
    (nodeF (fsucc (fsucc t)) v0 (fsucc (fsucc a)) (fsucc (fsucc b))))).
Lemma binary_formula_correct {n} (r : Fin n -> Ens) tag t a b :
  holds (binaryF tag t a b) r <-> EQ (r t) (node (numeral tag) (r a) (r b)).
Proof.
  unfold binaryF; cbn [holds]; setoid_rewrite numeral_formula_correct;
    setoid_rewrite node_formula_correct; cbv [fin_match eq_rect]; split.
  - intros [s [_ [z [_ [Ez Et]]]]]; eapply EQ_tran;
      [exact Et |apply Couple_sound_left; exact Ez].
  - intro E; exists (Sing (numeral tag)); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_left].
    + exists (numeral tag); split; [apply IN_Sing |].
      split; [apply EQ_refl |exact E].
Qed.

Definition node_memberF {n} (R a b c : Fin n) : Formula n :=
  ex R (nodeF v0 (fsucc a) (fsucc b) (fsucc c)).
Lemma node_member_correct {n} (r : Fin n -> Ens) R a b c :
  holds (node_memberF R a b c) r <-> IN (node (r a) (r b) (r c)) (r R).
Proof.
  unfold node_memberF; cbn [holds]; setoid_rewrite node_formula_correct;
    cbv [fin_match eq_rect]; split.
  - intros [j [Hj E]]; eapply IN_sound_left; [exact E |exact Hj].
  - intro HX; exists (node (r a) (r b) (r c)); split; [exact HX |apply EQ_refl].
Qed.

(** Term-case environment: output, input, cutoff, H, omega, index relation. *)
Definition term_env H I k t u := fin_match u (fin_match t (fin_match k
  (fin_match H (fin_match omega_codes
    (fin_match I (fun x : Fin 0 => match x with end)))))).

Definition sort_case : BC.Rule 6 :=
  BC.some v4 (BC.guard (conj (unaryF 0 v2 v0) (equal v1 v2))).
Definition variable_case : BC.Rule 6 :=
  BC.some v4 (BC.some v5 (BC.guard
    (conj (unaryF 2 v3 v1) (conj (unaryF 2 v2 v0) (node_memberF v7 v4 v1 v0))))).
Definition cutoffF {n} (binder : bool) (k' k : Fin n) : Formula n :=
  if binder then singletonF k' k else equal k' k.
Definition binary_case tag binder : BC.Rule 6 :=
  BC.some v3 (BC.some v4 (BC.some v5 (BC.some v6 (BC.some v8
    (BC.both (BC.guard (conj (binaryF tag v6 v4 v3) (binaryF tag v5 v2 v1)))
      (BC.both (BC.guard (cutoffF binder v0 v7))
        (BC.both (recursive_at v8 v7 v4 v2) (recursive_at v8 v0 v3 v1)))))))).
Definition term_cases : BC.Rule 6 :=
  BC.either sort_case (BC.either variable_case
    (BC.either (binary_case 1 true)
      (BC.either (binary_case 3 true) (binary_case 4 false)))).

Lemma sort_case_correct H I k t u R :
  BC.rule_holds sort_case (term_env H I k t u) R <->
  exists s, IN s omega_codes /\ EQ t (Couple (numeral 0) s) /\ EQ u t.
Proof.
  unfold sort_case; cbn [BC.rule_holds holds]; setoid_rewrite unary_formula_correct.
  cbv [term_env fin_match eq_rect]; reflexivity.
Qed.
Lemma variable_case_correct H I k t u R :
  BC.rule_holds variable_case (term_env H I k t u) R <->
  exists i, IN i omega_codes /\ exists j, IN j omega_codes /\
    EQ t (Couple (numeral 2) i) /\ EQ u (Couple (numeral 2) j) /\ IN (node k i j) I.
Proof.
  unfold variable_case; cbn [BC.rule_holds holds]; setoid_rewrite unary_formula_correct;
    setoid_rewrite node_member_correct; cbv [term_env fin_match eq_rect]; reflexivity.
Qed.
Lemma cutoff_formula_correct {n} (r : Fin n -> Ens) binder k' k :
  holds (cutoffF binder k' k) r <-> EQ (r k') (if binder then Sing (r k) else r k).
Proof. destruct binder; [apply singleton_correct |reflexivity]. Qed.

Definition binary_step H R tag (binder : bool) k t u :=
  exists a, IN a H /\ exists b, IN b H /\
  exists a', IN a' H /\ exists b', IN b' H /\
  exists k', IN k' omega_codes /\
    (EQ t (node (numeral tag) a b) /\ EQ u (node (numeral tag) a' b')) /\
    EQ k' (if binder then Sing k else k) /\
    (IN (node k a a') H /\ IN (node k a a') R) /\
    (IN (node k' b b') H /\ IN (node k' b b') R).

Lemma binary_case_correct H I k t u R tag binder :
  BC.rule_holds (binary_case tag binder) (term_env H I k t u) R <->
  binary_step H R tag binder k t u.
Proof.
  unfold binary_case, binary_step; cbn [BC.rule_holds holds].
  setoid_rewrite binary_formula_correct; setoid_rewrite cutoff_formula_correct;
    setoid_rewrite recursive_at_correct; cbv [term_env fin_match eq_rect]; reflexivity.
Qed.

Lemma term_cases_correct H I k t u R :
  BC.rule_holds term_cases (term_env H I k t u) R <->
  (exists s, IN s omega_codes /\ EQ t (Couple (numeral 0) s) /\ EQ u t) \/
  (exists i, IN i omega_codes /\ exists j, IN j omega_codes /\
    EQ t (Couple (numeral 2) i) /\ EQ u (Couple (numeral 2) j) /\ IN (node k i j) I) \/
  binary_step H R 1 true k t u \/ binary_step H R 3 true k t u \/
  binary_step H R 4 false k t u.
Proof.
  unfold term_cases; cbn [BC.rule_holds]. rewrite sort_case_correct, variable_case_correct,
    !binary_case_correct; reflexivity.
Qed.

(** Root environment: judgment, H, omega, index relation. *)
Definition term_rule : BC.Rule 4 :=
  BC.some v2 (BC.some v2 (BC.some v3
    (BC.both (BC.guard (nodeF v3 v2 v1 v0))
      (rename_rule
        (fin_match v0 (fin_match v1 (fin_match v2
          (fin_match v4 (fin_match v5 (fin_match v6
            (fun x : Fin 0 => match x with end))))))) term_cases)))).
Definition term_params H := fin_match H (fin_match omega_codes
  (fin_match (index_relation H) (fun x : Fin 0 => match x with end))).
Definition term_relation H := BC.least H term_rule (term_params H).

Lemma term_cases_ext H I k t u k' t' u' R :
  EQ k k' -> EQ t t' -> EQ u u' ->
  (BC.rule_holds term_cases (term_env H I k t u) R <->
   BC.rule_holds term_cases (term_env H I k' t' u') R).
Proof.
  intros Ek Et Eu; apply BC.rule_extensional; [|apply EQ_refl].
  intro z; do 6 (dependent elimination z as [fzero | fsucc z];
    [cbv [term_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Lemma term_step_correct H R k t u :
  BC.step term_rule (term_params H) R (node k t u) <->
  IN k omega_codes /\ IN t H /\ IN u H /\
    BC.rule_holds term_cases (term_env H (index_relation H) k t u) R.
Proof.
  unfold BC.step, term_rule; cbn [BC.rule_holds].
  setoid_rewrite node_formula_correct; setoid_rewrite rename_rule_correct.
  cbv [term_params fin_match eq_rect]. split.
  - intros [k' [Hk [t' [Ht [u' [Hu [E HP]]]]]]].
    destruct (node_injective _ _ _ _ _ _ E) as [Ek [Et Eu]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Eu |exact Hu] |].
    apply (proj2 (term_cases_ext H (index_relation H) k t u k' t' u' R Ek Et Eu)).
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HP).
    intro z; do 6 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Ht [Hu HP]]]. exists k; split; [exact Hk |].
    exists t; split; [exact Ht |]. exists u; split; [exact Hu |].
    split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional term_cases _ _ R R _ (EQ_refl R)) HP).
    intro z; do 6 (dependent elimination z as [fzero | fsucc z];
      [apply EQ_refl |]); dependent elimination z.
Qed.

Lemma term_relation_unfold H k t u :
  IN (node k t u) (term_relation H) <->
  IN (node k t u) H /\ IN k omega_codes /\ IN t H /\ IN u H /\
    BC.rule_holds term_cases (term_env H (index_relation H) k t u) (term_relation H).
Proof. unfold term_relation at 1; rewrite least_unfold, term_step_correct; reflexivity. Qed.

Lemma binary_step_tag H R tag binder k t u :
  binary_step H R tag binder k t u ->
  exists p, EQ t (Couple (numeral tag) p).
Proof.
  intros [a [_ [b [_ [a' [_ [b' [_ [k' [_ [[Et _] _]]]]]]]]]]].
  exists (Couple a b); exact Et.
Qed.

Lemma binary_step_sound H R tag (binder : bool) k a b a' b' u :
  (forall x, IN (node k a x) R -> EQ x a') ->
  (forall x, IN (node (if binder then Sing k else k) b x) R -> EQ x b') ->
  binary_step H R tag binder k (node (numeral tag) a b) u ->
  EQ u (node (numeral tag) a' b').
Proof.
  intros HA HB [c [Hc [d [Hd [c' [Hc' [d' [Hd' [k' [Hk
    [[Et Eu] [Ek [[_ RA] [_ RB]]]]]]]]]]]]]].
  destruct (node_injective _ _ _ _ _ _ Et) as [_ [EA EB]].
  eapply EQ_tran; [exact Eu |apply node_congruent; [apply EQ_refl | |]].
  - apply HA; eapply IN_sound_left; [apply node_congruent;
      [apply EQ_refl |apply EQ_sym; exact EA |apply EQ_refl] |exact RA].
  - apply HB; eapply IN_sound_left; [apply node_congruent;
      [exact Ek |apply EQ_sym; exact EB |apply EQ_refl] |exact RB].
Qed.

Theorem term_relation_sound H {n} (t : Term nat n) k u :
  IN (node (numeral k) (DC.term_code t) u) (term_relation H) ->
  EQ u (DC.term_code (rename (bump k) t)).
Proof.
  revert k u; induction t; intros k u HX;
    apply term_relation_unfold in HX as [_ [_ [_ [_ HX]]]];
    apply term_cases_correct in HX.
  all: destruct HX as [HS|[HV|[HP|[HL|HA]]]].
  all: try (destruct HS as [s [_ [Et Eu]]];
    pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
    apply numeral_injective in Etag; try discriminate; exact Eu).
  all: try (destruct HV as [i [_ [j [_ [Et [Eu HR]]]]]];
    pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
    apply numeral_injective in Etag; discriminate).
  all: try (match goal with
    | HB : binary_step _ _ ?tag _ _ _ _ |- _ =>
      destruct (binary_step_tag _ _ _ _ _ _ _ HB) as [p Et];
      pose proof (Couple_inj_left _ _ _ _ Et) as Etag;
      apply numeral_injective in Etag; discriminate
    end).
  - cbn [rename DC.term_code].
    eapply (binary_step_sound H (term_relation H) 1 true);
      [apply IHt1 |apply (IHt2 (S k)) |exact HP].
  - destruct HV as [i [_ [j [_ [Et [Eu HR]]]]]].
    pose proof (Couple_inj_right _ _ _ _ Et) as Ei.
    assert (HJ : IN (node (numeral k) (numeral (DC.fin_index f)) j) (index_relation H)).
    { eapply IN_sound_left; [apply node_congruent;
        [apply EQ_refl |apply EQ_sym; exact Ei |apply EQ_refl] |exact HR]. }
    eapply EQ_tran; [exact Eu |]. cbn [rename DC.term_code].
    apply Couple_sound_right; rewrite bump_index_correct; eapply index_relation_sound; exact HJ.
  - cbn [rename DC.term_code].
    eapply (binary_step_sound H (term_relation H) 3 true);
      [apply IHt1 |apply (IHt2 (S k)) |exact HL].
  - cbn [rename DC.term_code].
    eapply (binary_step_sound H (term_relation H) 4 false);
      [apply IHt1 |apply IHt2 |exact HA].
Qed.

Section TermEnvelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma binary_step_complete R tag (binder : bool) k a b a' b' :
  IN a H -> IN b H -> IN a' H -> IN b' H ->
  IN (node (numeral k) a a') R ->
  IN (node (numeral (if binder then S k else k)) b b') R ->
  binary_step H R tag binder (numeral k)
    (node (numeral tag) a b) (node (numeral tag) a' b').
Proof.
  intros Ha Hb Ha' Hb' RA RB.
  exists a; split; [exact Ha |]. exists b; split; [exact Hb |].
  exists a'; split; [exact Ha' |]. exists b'; split; [exact Hb' |].
  exists (numeral (if binder then S k else k)); split; [apply numeral_in_omega |].
  split; [split; apply EQ_refl |].
  split; [destruct binder; apply EQ_refl |]. split; split;
    try assumption; apply (node_bound W H HW HH);
    try assumption; apply (DC.numeral_bound W H HO HH).
Qed.

Theorem term_relation_complete {n} (t : Term nat n) k :
  IN (node (numeral k) (DC.term_code t) (DC.term_code (rename (bump k) t)))
    (term_relation H).
Proof.
  revert k; induction t; intro k; apply term_relation_unfold.
  all: split; [apply (node_bound W H HW HH);
    [apply (DC.numeral_bound W H HO HH) |apply (DC.term_code_bound W H HW HO HH) |
      apply (DC.term_code_bound W H HW HO HH)] |].
  all: split; [apply numeral_in_omega |];
    split; [apply (DC.term_code_bound W H HW HO HH) |];
    split; [apply (DC.term_code_bound W H HW HO HH) |]; apply term_cases_correct.
  - left; exists (numeral l); split; [apply numeral_in_omega |]; split; apply EQ_refl.
  - right; right; left; apply (binary_step_complete _ 1 true);
      try apply (DC.term_code_bound W H HW HO HH); auto.
  - right; left; exists (numeral (DC.fin_index f)); split; [apply numeral_in_omega |].
    exists (numeral (DC.fin_index (bump k f))); split; [apply numeral_in_omega |].
    split; [apply EQ_refl |]. split; [apply EQ_refl |].
    rewrite bump_index_correct; apply (index_relation_complete W H HW HO HH).
  - right; right; right; left; apply (binary_step_complete _ 3 true);
      try apply (DC.term_code_bound W H HW HO HH); auto.
  - right; right; right; right; apply (binary_step_complete _ 4 false);
      try apply (DC.term_code_bound W H HW HO HH); auto.
Qed.

Theorem term_relation_correct {n} (t : Term nat n) k u :
  IN (node (numeral k) (DC.term_code t) u) (term_relation H) <->
  EQ u (DC.term_code (rename (bump k) t)).
Proof.
  split; [apply term_relation_sound |]. intro E; eapply IN_sound_left.
  - apply node_congruent; [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact E].
  - apply term_relation_complete.
Qed.

Theorem original_shift_correct {n} (t : Term nat n) u :
  IN (node (numeral 0) (DC.term_code t) u) (term_relation H) <->
  EQ u (DC.term_code (shift t)).
Proof. apply term_relation_correct. Qed.

Theorem original_wr_correct m n (t : Term nat (m+n)) u :
  IN (node (numeral m) (DC.term_code t) u) (term_relation H) <->
  EQ u (DC.term_code (rename (@wr m n) t)).
Proof.
  rewrite term_relation_correct.
  rewrite (rename_ext (bump m) (@wr m n) (bump_wr m n)); reflexivity.
Qed.
End TermEnvelope.

(** Bounded certificates for the auxiliary least relations themselves.
    The final formula quantifies both relations in Power H, rather than
    accepting an unexplained externally supplied operation table. *)
Definition least_atF {n m} (p : BC.Rule (S n)) (params : Fin n -> Fin m)
  (H Q x : Fin m) : Formula m :=
  rename_formula (fin_match x (fin_match H (fin_match Q params))) (BC.least_formula p).

Lemma least_at_correct {n m} (p : BC.Rule (S n)) params H Q x (r : Fin m -> Ens) :
  holds (least_atF p params H Q x) r <->
  forall R, IN R (r Q) -> BC.closed (r H) p (fun i => r (params i)) R -> IN (r x) R.
Proof.
  unfold least_atF; rewrite holds_rename.
  transitivity (holds (BC.least_formula p)
    (fin_match (r x) (fin_match (r H) (fin_match (r Q) (fun i => r (params i)))))).
  - apply holds_extensional. intro z.
    do 3 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]).
    apply EQ_refl.
  - apply BC.least_formula_correct.
Qed.

Definition least_setF {n m} (p : BC.Rule (S n)) (params : Fin n -> Fin m)
  (H Q R : Fin m) : Formula m :=
  conj (all R (member v0 (fsucc H)))
    (all H (conj
      (impl (member v0 (fsucc R))
        (least_atF p (fun i => fsucc (params i)) (fsucc H) (fsucc Q) v0))
      (impl (least_atF p (fun i => fsucc (params i)) (fsucc H) (fsucc Q) v0)
        (member v0 (fsucc R))))).

Lemma least_set_correct {n m} (p : BC.Rule (S n)) params H Q R (r : Fin m -> Ens) :
  EQ (r Q) (Power (r H)) ->
  (holds (least_setF p params H Q R) r <->
    EQ (r R) (BC.least (r H) p (fun i => r (params i)))).
Proof.
  intro EQP; unfold least_setF; cbn [holds]; setoid_rewrite least_at_correct.
  cbv [fin_match eq_rect]; split.
  - intros [HB HC]; apply INC_EQ; intros x Hx.
    + apply BC.least_spec; split; [apply HB; exact Hx |].
      intros S HS CS; apply (proj1 (HC x (HB x Hx)) Hx S);
        [eapply IN_sound_right; [apply EQ_sym; exact EQP |exact HS] |exact CS].
    + apply BC.least_spec in Hx as [Hx HR]; apply (proj2 (HC x Hx)).
      intros S HS CS; apply HR; [eapply IN_sound_right; [exact EQP |exact HS] |exact CS].
  - intro E; split.
    + intros x Hx; apply (BC.least_bound (r H) p (fun i => r (params i))).
      eapply IN_sound_right; [exact E |exact Hx].
    + intros x Hx; split.
      * intro HR; assert (HL : IN x (BC.least (r H) p (fun i => r (params i)))).
        { eapply IN_sound_right; [exact E |exact HR]. }
        apply BC.least_spec in HL as [_ HL]; intros S HS CS.
        apply HL; [eapply IN_sound_right; [exact EQP |exact HS] |exact CS].
      * intro HL; eapply IN_sound_right; [apply EQ_sym; exact E |].
        apply BC.least_spec; split; [exact Hx |].
        intros S HS CS; apply HL;
          [eapply IN_sound_right; [apply EQ_sym; exact EQP |exact HS] |exact CS].
Qed.

Lemma least_params_ext {n} H (p : BC.Rule (S n)) r r' :
  (forall i, EQ (r i) (r' i)) -> EQ (BC.least H p r) (BC.least H p r').
Proof.
  intro E.
  assert (EC : forall R, BC.closed H p r R <-> BC.closed H p r' R).
  { intro R; split; intros HC x Hx HP; apply HC; [exact Hx | |exact Hx |].
    - apply (proj2 (BC.rule_extensional p (fin_match x r) (fin_match x r') R R
        (formula_environment_extend x r r' E) (EQ_refl R))); exact HP.
    - apply (proj1 (BC.rule_extensional p (fin_match x r) (fin_match x r') R R
        (formula_environment_extend x r r' E) (EQ_refl R))); exact HP. }
  apply INC_EQ; intros x Hx; apply BC.least_spec in Hx as [Hx HC];
    apply BC.least_spec; split; [exact Hx | |exact Hx |]; intros R HR CR; apply HC;
    try exact HR; apply EC; exact CR.
Qed.

Definition operation_params H I := fin_match H (fin_match omega_codes
  (fin_match I (fun x : Fin 0 => match x with end))).
Lemma operation_params_ext H I : EQ I (index_relation H) ->
  EQ (BC.least H term_rule (operation_params H I)) (term_relation H).
Proof.
  intro E; apply least_params_ext; intro z.
  do 3 (dependent elimination z as [fzero | fsucc z];
    [cbv [operation_params term_params fin_match eq_rect]; auto using EQ_refl |]);
    dependent elimination z.
Qed.

Lemma least_set_correct_params {n m} (p : BC.Rule (S n)) params H Q R
  (r : Fin m -> Ens) params' :
  EQ (r Q) (Power (r H)) ->
  (forall i, EQ (r (params i)) (params' i)) ->
  (holds (least_setF p params H Q R) r <-> EQ (r R) (BC.least (r H) p params')).
Proof.
  intros EQP E; rewrite least_set_correct by exact EQP.
  pose proof (least_params_ext (r H) p _ _ E) as EL; split; intro ER;
    eapply EQ_tran; [exact ER |exact EL |exact ER |apply EQ_sym; exact EL].
Qed.

Definition index_set_formula : Formula 7 := least_setF index_rule
  (fin_match v4 (fin_match v5 (fun z : Fin 0 => match z with end))) v4 v6 v0.
Definition term_set_formula : Formula 8 := least_setF term_rule
  (fin_match v5 (fin_match v6 (fin_match v1
    (fun z : Fin 0 => match z with end)))) v5 v7 v0.
(** Free variables: output, input, cutoff, H, omega, Power H. *)
Definition weakening_formula : Formula 6 :=
  ex v5 (conj index_set_formula
    (ex v6 (conj term_set_formula (node_memberF v0 v4 v3 v2)))).
Definition weakening_env H k t u := fin_match u (fin_match t (fin_match k
  (fin_match H (fin_match omega_codes
    (fin_match (Power H) (fun z : Fin 0 => match z with end)))))).

Lemma index_set_formula_correct H k t u I :
  holds index_set_formula (fin_match I (weakening_env H k t u)) <->
  EQ I (index_relation H).
Proof.
  apply least_set_correct_params; [apply EQ_refl |]. intro z.
  do 2 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]);
    dependent elimination z.
Qed.
Lemma term_set_formula_correct H k t u I T :
  holds term_set_formula (fin_match T (fin_match I (weakening_env H k t u))) <->
  EQ T (BC.least H term_rule (operation_params H I)).
Proof.
  apply least_set_correct_params; [apply EQ_refl |]. intro z.
  do 3 (dependent elimination z as [fzero | fsucc z]; [apply EQ_refl |]);
    dependent elimination z.
Qed.

Theorem weakening_formula_graph H k t u :
  holds weakening_formula (weakening_env H k t u) <->
  IN (node k t u) (term_relation H).
Proof.
  unfold weakening_formula; cbn [holds]; split.
  - intros [I [_ [EI [T [_ [ET HX]]]]]].
    apply index_set_formula_correct in EI; apply term_set_formula_correct in ET.
    apply node_member_correct in HX; cbv [weakening_env fin_match eq_rect] in HX.
    eapply IN_sound_right; [apply operation_params_ext; exact EI |].
    eapply IN_sound_right; [exact ET |exact HX].
  - intro HX; exists (index_relation H); split;
      [apply INC_IN_Power, BC.least_bound |].
    split; [apply index_set_formula_correct, EQ_refl |].
    exists (term_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply term_set_formula_correct, EQ_refl |apply node_member_correct; exact HX].
Qed.

Theorem weakening_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t : Term nat n) k u :
  holds weakening_formula (weakening_env H (numeral k) (DC.term_code t) u) <->
  EQ u (DC.term_code (rename (bump k) t)).
Proof. rewrite weakening_formula_graph; apply (term_relation_correct W H HW HO HH). Qed.

Theorem original_shift_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  {n} (t : Term nat n) u :
  holds weakening_formula (weakening_env H (numeral 0) (DC.term_code t) u) <->
  EQ u (DC.term_code (shift t)).
Proof. apply (weakening_formula_correct W H HW HO HH). Qed.

Theorem original_wr_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  m n (t : Term nat (m+n)) u :
  holds weakening_formula (weakening_env H (numeral m) (DC.term_code t) u) <->
  EQ u (DC.term_code (rename (@wr m n) t)).
Proof. rewrite weakening_formula_graph; apply (original_wr_correct W H HW HO HH). Qed.

Theorem index_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 4 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula index_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.
Theorem term_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 5 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula term_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions node_formula_correct.
Print Assumptions recursive_at_correct.
Print Assumptions bump_index_correct.
Print Assumptions bump_wr.
Print Assumptions index_cases_correct.
Print Assumptions index_relation_sound.
Print Assumptions index_relation_complete.
Print Assumptions index_relation_correct.
Print Assumptions term_relation_sound.
Print Assumptions term_relation_complete.
Print Assumptions term_relation_correct.
Print Assumptions original_shift_correct.
Print Assumptions original_wr_correct.
Print Assumptions least_set_correct.
Print Assumptions weakening_formula_graph.
Print Assumptions weakening_formula_correct.
Print Assumptions original_shift_formula_correct.
Print Assumptions original_wr_formula_correct.
Print Assumptions index_candidate_exists_in_BZC.
Print Assumptions term_candidate_exists_in_BZC.
End BoundedWeakening.
