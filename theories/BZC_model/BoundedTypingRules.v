(** Bounded certificates for ORIGINAL RankSorts typing derivations.
    All recursive derivation premises decrease a finite height counter.
    Guards use the checked original scoped syntax and operations. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation DefEq.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening
  BoundedScoping BoundedSubstitution BoundedContextLookup BoundedConversion.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedTypingRules.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.
Module BW := BoundedWeakening.BoundedWeakening.
Module SC := BoundedScoping.BoundedScoping.
Module SU := BoundedSubstitution.BoundedSubstitution.
Module CL := BoundedContextLookup.BoundedContextLookup.
Module CV := BoundedConversion.BoundedConversion.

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
Local Abbreviation v12 := (fsucc v11).
Local Abbreviation v13 := (fsucc v12).
Local Abbreviation v14 := (fsucc v13).
Local Abbreviation v15 := (fsucc v14).
Local Abbreviation v16 := (fsucc v15).
Local Abbreviation v17 := (fsucc v16).
Local Abbreviation v18 := (fsucc v17).
Local Abbreviation v19 := (fsucc v18).
Local Abbreviation v20 := (fsucc v19).
Local Abbreviation v21 := (fsucc v20).
Local Abbreviation v22 := (fsucc v21).
Local Definition up3 {n} (i : Fin n) := fsucc (fsucc (fsucc i)).

Definition ltF {n} (P a b : Fin n) := SC.scoped_indexF P b a.
Definition leF {n} (P a b : Fin n) := disj (equal a b) (ltF P a b).
Lemma lt_formula_correct {q} (r : Fin q -> Ens) P a b i j :
  EQ (r P) (Power omega_codes) -> EQ (r a) (numeral i) -> EQ (r b) (numeral j) ->
  (holds (ltF P a b) r <-> i < j).
Proof.
  intros EP EA EB; unfold ltF; rewrite (SC.scoped_index_formula_correct r P b a j EP EB).
  split.
  - intro HX; apply finite_carrier_membership in HX as [k [Hk E]].
    assert (i = k) by (apply numeral_injective; eapply EQ_tran; [apply EQ_sym; exact EA |exact E]).
    lia.
  - intro HI; apply finite_carrier_membership; exists i; auto.
Qed.
Lemma le_formula_correct {q} (r : Fin q -> Ens) P a b i j :
  EQ (r P) (Power omega_codes) -> EQ (r a) (numeral i) -> EQ (r b) (numeral j) ->
  (holds (leF P a b) r <-> i <= j).
Proof.
  intros EP EA EB; unfold leF; cbn [holds].
  rewrite (lt_formula_correct r P a b i j EP EA EB); split.
  - intros [E|E]; [|lia].
    assert (i = j).
    { apply numeral_injective; eapply EQ_tran; [apply EQ_sym; exact EA |].
      eapply EQ_tran; [exact E |exact EB]. }
    lia.
  - intro HI; destruct (Nat.eq_dec i j) as [E|E]; [left |right; lia].
    subst j; eapply EQ_tran; [exact EA |apply EQ_sym; exact EB].
Qed.
Definition rankF {q} (O P a b c : Fin q) : Formula q :=
  ex O (conj (singletonF v0 (fsucc a))
    (disj (conj (leF (fsucc P) v0 (fsucc b)) (equal (fsucc c) (fsucc b)))
      (conj (leF (fsucc P) (fsucc b) v0) (equal (fsucc c) v0)))).
Theorem rank_formula_correct {q} (r : Fin q -> Ens) O P a b c i j k :
  EQ (r O) omega_codes -> EQ (r P) (Power omega_codes) ->
  EQ (r a) (numeral i) -> EQ (r b) (numeral j) -> EQ (r c) (numeral k) ->
  (holds (rankF O P a b c) r <-> k = Nat.max (S i) j).
Proof.
  intros EO EP EA EB EC; unfold rankF; cbn [holds]; split.
  - intros [s [_ [ES HC]]]; apply singleton_correct in ES.
    assert (ES' : EQ s (numeral (S i))).
    { eapply EQ_tran; [exact ES |apply Sing_sound; exact EA]. }
    destruct HC as [[HL E]|[HL E]].
    + apply (proj1 (le_formula_correct (fin_match s r) (fsucc P) v0 (fsucc b)
        (S i) j EP ES' EB)) in HL.
      rewrite Nat.max_r by exact HL; apply numeral_injective.
      eapply EQ_tran; [apply EQ_sym; exact EC |eapply EQ_tran; [exact E |exact EB]].
    + apply (proj1 (le_formula_correct (fin_match s r) (fsucc P) (fsucc b) v0
        j (S i) EP EB ES')) in HL.
      rewrite Nat.max_l by exact HL; apply numeral_injective.
      eapply EQ_tran; [apply EQ_sym; exact EC |eapply EQ_tran; [exact E |exact ES']].
  - intro E; exists (numeral (S i)); split.
    + eapply IN_sound_right; [apply EQ_sym; exact EO |apply numeral_in_omega].
    + split; [apply singleton_correct, EQ_sym, Sing_sound; exact EA |].
      destruct (Nat.le_ge_cases (S i) j) as [HL|HL].
      * left; split.
        -- apply (proj2 (le_formula_correct (fin_match (numeral (S i)) r)
            (fsucc P) v0 (fsucc b) (S i) j EP (EQ_refl _) EB)); exact HL.
        -- rewrite Nat.max_r in E by exact HL; subst k.
           eapply EQ_tran; [exact EC |apply EQ_sym; exact EB].
      * right; split.
        -- apply (proj2 (le_formula_correct (fin_match (numeral (S i)) r)
            (fsucc P) (fsucc b) v0 j (S i) EP EB (EQ_refl _))); exact HL.
        -- rewrite Nat.max_l in E by exact HL; subst k; exact EC.
Qed.

(** The derivation code carries height, scope, context, term and type.
    Auxiliary structural witnesses are bounded inside the code itself. *)
Definition node k n G t T := Couple k (SU.quad n G t T).
Definition nodeF {q} (j k n G t T : Fin q) : Formula q :=
  ex j (ex v0 (ex v0 (conj (coupleF (up3 j) (up3 k) v0)
    (SU.quadF v0 (up3 n) (up3 G) (up3 t) (up3 T))))).
Lemma node_formula_correct {q} (r : Fin q -> Ens) j k n G t T :
  holds (nodeF j k n G t T) r <-> EQ (r j) (node (r k) (r n) (r G) (r t) (r T)).
Proof.
  unfold nodeF; cbn [holds]; setoid_rewrite couple_correct;
    setoid_rewrite SU.quad_formula_correct; cbn [fin_match up3]; split.
  - intros [x [_ [y [_ [p [_ [Ej Ep]]]]]]]; eapply EQ_tran;
      [exact Ej |apply Couple_sound_right; exact Ep].
  - intro E; exists (Paire Vide (Sing (SU.quad (r n) (r G) (r t) (r T)))); split.
    + eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_right].
    + exists (Sing (SU.quad (r n) (r G) (r t) (r T))); split; [apply IN_Paire_right |].
      exists (SU.quad (r n) (r G) (r t) (r T)); split; [apply IN_Sing |].
      split; [exact E |apply EQ_refl].
Qed.
Lemma node_congruent k k' n n' G G' t t' T T' :
  EQ k k' -> EQ n n' -> EQ G G' -> EQ t t' -> EQ T T' ->
  EQ (node k n G t T) (node k' n' G' t' T').
Proof.
  intros Ek En EG Et ET; eapply EQ_tran; [apply Couple_sound_left; exact Ek |].
  apply Couple_sound_right, SU.quad_congruent; assumption.
Qed.
Lemma node_injective k n G t T k' n' G' t' T' :
  EQ (node k n G t T) (node k' n' G' t' T') ->
  EQ k k' /\ EQ n n' /\ EQ G G' /\ EQ t t' /\ EQ T T'.
Proof.
  intro E; split; [exact (Couple_inj_left _ _ _ _ E) |].
  apply SU.quad_injective; exact (Couple_inj_right _ _ _ _ E).
Qed.
Definition recursive_node {q} (H k n G t T : Fin q) : BC.Rule q :=
  BC.some H (BC.both (BC.guard (nodeF v0 (fsucc k) (fsucc n) (fsucc G) (fsucc t) (fsucc T)))
    (BC.recursive v0)).
Lemma recursive_node_correct {q} (r : Fin q -> Ens) H k n G t T R :
  BC.rule_holds (recursive_node H k n G t T) r R <->
  IN (node (r k) (r n) (r G) (r t) (r T)) (r H) /\
  IN (node (r k) (r n) (r G) (r t) (r T)) R.
Proof.
  unfold recursive_node; cbn [BC.rule_holds]; setoid_rewrite node_formula_correct;
    cbn [fin_match]; split.
  - intros [j [Hj [E HR]]]; split; eapply IN_sound_left;
      [exact E |exact Hj |exact E |exact HR].
  - intros [HJ HR]; exists (node (r k) (r n) (r G) (r t) (r T)); split; [exact HJ |].
    split; [apply EQ_refl |exact HR].
Qed.
Definition node_memberF {q} (R k n G t T : Fin q) : Formula q :=
  ex R (nodeF v0 (fsucc k) (fsucc n) (fsucc G) (fsucc t) (fsucc T)).
Lemma node_member_correct {q} (r : Fin q -> Ens) R k n G t T :
  holds (node_memberF R k n G t T) r <-> IN (node (r k) (r n) (r G) (r t) (r T)) (r R).
Proof.
  unfold node_memberF; cbn [holds]; setoid_rewrite node_formula_correct; cbn [fin_match]; split.
  - intros [j [Hj E]]; eapply IN_sound_left; [exact E |exact Hj].
  - intro HX; exists (node (r k) (r n) (r G) (r t) (r T)); split; [exact HX |apply EQ_refl].
Qed.

(** Instantiate already checked formula certificates, keeping their internal
    least-relation certificates present in the resulting bounded syntax. *)
Definition scopedF {q} (p : Formula 7) (H O PO PH Z n t : Fin q) :=
  rename_formula (fin_match t (fin_match n (fin_match H (fin_match O
    (fin_match PO (fin_match PH (fin_match Z (fun z : Fin 0 => match z with end)))))))) p.
Lemma scoped_instance {q} p (r : Fin q -> Ens) H O PO PH Z n t :
  holds (scopedF p H O PO PH Z n t) r <->
  holds p (fin_match (r t) (fin_match (r n) (fin_match (r H) (fin_match (r O)
    (fin_match (r PO) (fin_match (r PH) (fin_match (r Z) (fun z : Fin 0 => match z with end)))))))).
Proof.
  unfold scopedF; rewrite holds_rename; apply holds_extensional; intro z.
  do 7 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Definition lookupF {q} (H O PH Z i G T : Fin q) :=
  rename_formula (fin_match T (fin_match G (fin_match i (fin_match H
    (fin_match O (fin_match PH (fin_match Z (fun z : Fin 0 => match z with end))))))))
    CL.context_lookup_formula.
Lemma lookup_instance {q} (r : Fin q -> Ens) H O PH Z i G T :
  holds (lookupF H O PH Z i G T) r <->
  holds CL.context_lookup_formula (fin_match (r T) (fin_match (r G) (fin_match (r i)
    (fin_match (r H) (fin_match (r O) (fin_match (r PH)
      (fin_match (r Z) (fun z : Fin 0 => match z with end)))))))).
Proof.
  unfold lookupF; rewrite holds_rename; apply holds_extensional; intro z.
  do 7 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Definition substF {q} (H O PH Z s t u : Fin q) :=
  rename_formula (fin_match u (fin_match t (fin_match s (fin_match Z (fin_match H
    (fin_match O (fin_match PH (fin_match Z (fun z : Fin 0 => match z with end)))))))))
    SU.substitution_formula.
Lemma subst_instance {q} (r : Fin q -> Ens) H O PH Z s t u :
  holds (substF H O PH Z s t u) r <->
  holds SU.substitution_formula (fin_match (r u) (fin_match (r t) (fin_match (r s)
    (fin_match (r Z) (fin_match (r H) (fin_match (r O) (fin_match (r PH)
      (fin_match (r Z) (fun z : Fin 0 => match z with end))))))))).
Proof.
  unfold substF; rewrite holds_rename; apply holds_extensional; intro z.
  do 8 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Definition conversionF {q} (H O PH Z t u : Fin q) :=
  rename_formula (fin_match u (fin_match t (fin_match H (fin_match O
    (fin_match PH (fin_match Z (fun z : Fin 0 => match z with end))))))) CV.conversion_formula.
Lemma conversion_instance {q} (r : Fin q -> Ens) H O PH Z t u :
  holds (conversionF H O PH Z t u) r <->
  holds CV.conversion_formula (fin_match (r u) (fin_match (r t) (fin_match (r H)
    (fin_match (r O) (fin_match (r PH) (fin_match (r Z) (fun z : Fin 0 => match z with end))))))).
Proof.
  unfold conversionF; rewrite holds_rename; apply holds_extensional; intro z.
  do 6 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Definition rank_env a b c := fin_match c (fin_match b (fin_match a
  (fin_match omega_codes (fin_match (Power omega_codes) (fun z : Fin 0 => match z with end))))).
Definition rank_codes a b c := holds (rankF v3 v4 v2 v1 v0) (rank_env a b c).
Definition rank_instanceF {q} (O P a b c : Fin q) :=
  rename_formula (fin_match c (fin_match b (fin_match a (fin_match O
    (fin_match P (fun z : Fin 0 => match z with end)))))) (rankF v3 v4 v2 v1 v0).
Lemma rank_instance {q} (r : Fin q -> Ens) O P a b c :
  holds (rank_instanceF O P a b c) r <->
  holds (rankF v3 v4 v2 v1 v0) (fin_match (r c) (fin_match (r b) (fin_match (r a)
    (fin_match (r O) (fin_match (r P) (fun z : Fin 0 => match z with end)))))).
Proof.
  unfold rank_instanceF; rewrite holds_rename; apply holds_extensional; intro z.
  do 5 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma rank_codes_correct a b c i j k :
  EQ a (numeral i) -> EQ b (numeral j) -> EQ c (numeral k) ->
  (rank_codes a b c <-> k = Nat.max (S i) j).
Proof. intros EA EB EC; apply rank_formula_correct; auto using EQ_refl. Qed.

(** Case environment: type, term, context, scope, predecessor height,
    H, omega, Power omega, Power H, zero. *)
Definition params H := SC.context_params H.
Definition cases_env H k n G t T := fin_match T (fin_match t (fin_match G
  (fin_match n (fin_match k (params H))))).
Definition sort_case : BC.Rule 10 := BC.some v6
  (BC.guard (conj (BW.unaryF 0 v2 v0) (BW.unaryF 0 v1 v10))).
Definition variable_case : BC.Rule 10 := BC.some v6
  (BC.guard (conj (BW.unaryF 2 v2 v0)
    (conj (SC.scoped_indexF v8 v4 v0) (lookupF v6 v7 v9 v10 v0 v3 v1)))).
Definition product_case : BC.Rule 10 :=
  BC.some v5 (BC.some v6 (BC.some v8 (BC.some v9 (BC.some v10
    (BC.some v10 (BC.some v11 (BC.some v12 (BC.some v14
      (BC.both
        (BC.guard (conj (singletonF v0 v12) (conj (coupleF v1 v11 v8)
          (conj (BW.unaryF 0 v3 v6) (conj (BW.unaryF 0 v2 v5)
            (conj (BW.unaryF 0 v9 v4) (conj (BW.binaryF 1 v10 v8 v7)
              (rank_instanceF v15 v16 v6 v5 v4))))))))
        (BC.both (recursive_node v14 v13 v12 v11 v8 v3)
          (recursive_node v14 v13 v0 v1 v7 v2))))))))))).
Definition lambda_case : BC.Rule 10 :=
  BC.some v5 (BC.some v6 (BC.some v7 (BC.some v9 (BC.some v9
    (BC.some v10 (BC.some v12
      (BC.both
        (BC.guard (conj (singletonF v0 v10) (conj (coupleF v1 v9 v6)
          (conj (BW.unaryF 0 v2 v3) (conj (BW.binaryF 3 v8 v6 v5)
            (BW.binaryF 1 v7 v6 v4))))))
        (BC.both (recursive_node v12 v11 v10 v9 v6 v2)
          (recursive_node v12 v11 v0 v1 v5 v4))))))))).
Definition application_case : BC.Rule 10 :=
  BC.some v5 (BC.some v6 (BC.some v7 (BC.some v8 (BC.some v9
    (BC.both
      (BC.guard (conj (BW.binaryF 4 v6 v4 v3) (conj (BW.binaryF 1 v0 v2 v1)
        (substF v10 v11 v13 v14 v3 v1 v5))))
      (BC.both (recursive_node v10 v9 v8 v7 v4 v0)
        (recursive_node v10 v9 v8 v7 v3 v2))))))).
Definition conversion_case : BC.Rule 10 :=
  BC.some v5 (BC.some v7 (BC.some v7
    (BC.both
      (BC.guard (conj (BW.unaryF 0 v0 v1) (conversionF v8 v9 v11 v12 v2 v3)))
      (BC.both (recursive_node v8 v7 v6 v5 v4 v2)
        (recursive_node v8 v7 v6 v5 v3 v0))))).
Definition body_cases : BC.Rule 10 := BC.either sort_case (BC.either variable_case
  (BC.either product_case (BC.either lambda_case (BC.either application_case conversion_case)))).

Definition premise H R k n G t T := IN (node k n G t T) H /\ IN (node k n G t T) R.
Definition product_step H R k n G t T :=
  exists a, IN a H /\ exists b, IN b H /\
  exists la, IN la omega_codes /\ exists lb, IN lb omega_codes /\ exists l, IN l omega_codes /\
  exists UA, IN UA H /\ exists UB, IN UB H /\ exists D, IN D H /\ exists s, IN s omega_codes /\
    (EQ s (Sing n) /\ EQ D (Couple G a) /\ EQ UA (Couple (numeral 0) la) /\
     EQ UB (Couple (numeral 0) lb) /\ EQ T (Couple (numeral 0) l) /\
     EQ t (BW.node (numeral 1) a b) /\ rank_codes la lb l) /\
    premise H R k n G a UA /\ premise H R k s D b UB.
Definition lambda_step H R k n G t T :=
  exists a, IN a H /\ exists b, IN b H /\ exists B, IN B H /\
  exists l, IN l omega_codes /\ exists U, IN U H /\ exists D, IN D H /\ exists s, IN s omega_codes /\
    (EQ s (Sing n) /\ EQ D (Couple G a) /\ EQ U (Couple (numeral 0) l) /\
      EQ t (BW.node (numeral 3) a b) /\ EQ T (BW.node (numeral 1) a B)) /\
    premise H R k n G a U /\ premise H R k s D b B.
Definition application_step H R k n G t T :=
  exists f, IN f H /\ exists u, IN u H /\ exists A, IN A H /\ exists B, IN B H /\
  exists P, IN P H /\
    (EQ t (BW.node (numeral 4) f u) /\ EQ P (BW.node (numeral 1) A B) /\
      holds SU.substitution_formula (SU.formula_env H Vide u B T)) /\
    premise H R k n G f P /\ premise H R k n G u A.
Definition conversion_step H R k n G t T :=
  exists A, IN A H /\ exists l, IN l omega_codes /\ exists U, IN U H /\
    (EQ U (Couple (numeral 0) l) /\
      holds CV.conversion_formula (CV.BR.cases_env H A T)) /\
    premise H R k n G t A /\ premise H R k n G T U.

Lemma sort_case_correct H k n G t T R :
  BC.rule_holds sort_case (cases_env H k n G t T) R <->
  exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l) /\ EQ T (Couple (numeral 0) Vide).
Proof.
  unfold sort_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct;
    cbv [cases_env params SC.context_params fin_match eq_rect]; reflexivity.
Qed.
Lemma variable_case_correct H k n G t T R :
  BC.rule_holds variable_case (cases_env H k (numeral n) G t T) R <->
  exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\
    IN i (finite_carrier n) /\ holds CL.context_lookup_formula (CL.formula_env H i G T).
Proof.
  unfold variable_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct;
    setoid_rewrite lookup_instance.
  assert (E : forall i,
    holds (SC.scoped_indexF v8 v4 v0) (fin_match i (cases_env H k (numeral n) G t T)) <->
    IN i (finite_carrier n)).
  { intro i; apply SC.scoped_index_formula_correct; apply EQ_refl. }
  setoid_rewrite E; cbv [cases_env params SC.context_params CL.formula_env fin_match eq_rect]; reflexivity.
Qed.
Lemma product_case_correct H k n G t T R :
  BC.rule_holds product_case (cases_env H k n G t T) R <-> product_step H R k n G t T.
Proof.
  unfold product_case; cbn [BC.rule_holds holds]; setoid_rewrite singleton_correct;
    setoid_rewrite couple_correct; setoid_rewrite BW.unary_formula_correct;
    setoid_rewrite BW.binary_formula_correct; setoid_rewrite rank_instance;
    setoid_rewrite recursive_node_correct.
  cbv [product_step premise rank_codes rank_env cases_env params SC.context_params fin_match eq_rect]; reflexivity.
Qed.
Lemma lambda_case_correct H k n G t T R :
  BC.rule_holds lambda_case (cases_env H k n G t T) R <-> lambda_step H R k n G t T.
Proof.
  unfold lambda_case; cbn [BC.rule_holds holds]; setoid_rewrite singleton_correct;
    setoid_rewrite couple_correct; setoid_rewrite BW.unary_formula_correct;
    setoid_rewrite BW.binary_formula_correct; setoid_rewrite recursive_node_correct.
  cbv [lambda_step premise cases_env params SC.context_params fin_match eq_rect]; reflexivity.
Qed.
Lemma application_case_correct H k n G t T R :
  BC.rule_holds application_case (cases_env H k n G t T) R <-> application_step H R k n G t T.
Proof.
  unfold application_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.binary_formula_correct;
    setoid_rewrite subst_instance; setoid_rewrite recursive_node_correct.
  cbv [application_step premise cases_env params SC.context_params SU.formula_env fin_match eq_rect]; reflexivity.
Qed.
Lemma conversion_case_correct H k n G t T R :
  BC.rule_holds conversion_case (cases_env H k n G t T) R <-> conversion_step H R k n G t T.
Proof.
  unfold conversion_case; cbn [BC.rule_holds holds]; setoid_rewrite BW.unary_formula_correct;
    setoid_rewrite conversion_instance; setoid_rewrite recursive_node_correct.
  cbv [conversion_step premise cases_env params SC.context_params CV.BR.cases_env
    fin_match eq_rect]; reflexivity.
Qed.
Theorem body_cases_correct H k n G t T R :
  BC.rule_holds body_cases (cases_env H k (numeral n) G t T) R <->
  (exists l, IN l omega_codes /\ EQ t (Couple (numeral 0) l) /\ EQ T (Couple (numeral 0) Vide)) \/
  (exists i, IN i omega_codes /\ EQ t (Couple (numeral 2) i) /\ IN i (finite_carrier n) /\
    holds CL.context_lookup_formula (CL.formula_env H i G T)) \/
  product_step H R k (numeral n) G t T \/ lambda_step H R k (numeral n) G t T \/
  application_step H R k (numeral n) G t T \/ conversion_step H R k (numeral n) G t T.
Proof.
  unfold body_cases; cbn [BC.rule_holds]; rewrite sort_case_correct, variable_case_correct,
    product_case_correct, lambda_case_correct, application_case_correct, conversion_case_correct; reflexivity.
Qed.

Print Assumptions lt_formula_correct.
Print Assumptions le_formula_correct.
Print Assumptions rank_formula_correct.
Print Assumptions node_formula_correct.
Print Assumptions recursive_node_correct.
Print Assumptions scoped_instance.
Print Assumptions rank_codes_correct.
Print Assumptions body_cases_correct.
End BoundedTypingRules.
