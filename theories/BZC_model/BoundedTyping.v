(** Positive bounded least closure agrees with ORIGINAL RankSorts typing.
    Finite height measures derivations, while the original annotated syntax,
    context lookup, substitution and beta conversion remain unchanged. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation DefEq.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding BoundedWeakening
  BoundedScoping BoundedSubstitution BoundedContextLookup BoundedConversion
  BoundedTypingRules.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedTyping.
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

Definition scope_guard : Formula 10 :=
  conj (scopedF SC.context_formula v5 v6 v7 v8 v9 v3 v2)
    (conj (scopedF SC.term_formula v5 v6 v7 v8 v9 v3 v1)
      (scopedF SC.term_formula v5 v6 v7 v8 v9 v3 v0)).
Definition typing_cases : BC.Rule 10 :=
  BC.both (BC.guard scope_guard)
    (BC.some v6 (BC.both (BC.guard (singletonF v5 v0))
      (BW.rename_rule (fin_match v1 (fin_match v2 (fin_match v3 (fin_match v4
        (fin_match v0 (fin_match v6 (fin_match v7 (fin_match v8 (fin_match v9
          (fin_match v10 (fun z : Fin 0 => match z with end))))))))))) body_cases))).
Definition typing_rule : BC.Rule 6 :=
  BC.some v2 (BC.some v3 (BC.some v3 (BC.some v4 (BC.some v5
    (BC.both (BC.guard (nodeF v5 v4 v3 v2 v1 v0))
      (BW.rename_rule (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v3
        (fin_match v4 (fin_match v6 (fin_match v7 (fin_match v8 (fin_match v9
          (fin_match v10 (fun z : Fin 0 => match z with end))))))))))) typing_cases)))))).
Definition typing_relation H := BC.least H typing_rule (params H).

Lemma scope_guard_correct H k n G t T :
  holds scope_guard (cases_env H k n G t T) <->
  holds SC.context_formula (SC.formula_env H n G) /\
  holds SC.term_formula (SC.formula_env H n t) /\ holds SC.term_formula (SC.formula_env H n T).
Proof.
  unfold scope_guard; cbn [holds]; rewrite !scoped_instance.
  cbv [cases_env params SC.context_params SC.formula_env fin_match eq_rect]; reflexivity.
Qed.
Lemma cases_ext p H k n G t T k' n' G' t' T' R :
  EQ k k' -> EQ n n' -> EQ G G' -> EQ t t' -> EQ T T' ->
  (BC.rule_holds p (cases_env H k n G t T) R <->
    BC.rule_holds p (cases_env H k' n' G' t' T') R).
Proof.
  intros Ek En EG Et ET; apply BC.rule_extensional; [|apply EQ_refl]. intro z.
  do 10 (dependent elimination z as [fzero |fsucc z];
    [cbv [cases_env params SC.context_params fin_match eq_rect]; auto using EQ_refl |]);
    dependent elimination z.
Qed.
Lemma typing_cases_correct H k n G t T R :
  BC.rule_holds typing_cases (cases_env H k n G t T) R <->
  (holds SC.context_formula (SC.formula_env H n G) /\
   holds SC.term_formula (SC.formula_env H n t) /\ holds SC.term_formula (SC.formula_env H n T)) /\
  exists p, IN p omega_codes /\ EQ k (Sing p) /\ BC.rule_holds body_cases (cases_env H p n G t T) R.
Proof.
  unfold typing_cases; cbn [BC.rule_holds]; rewrite scope_guard_correct;
    setoid_rewrite singleton_correct; setoid_rewrite BW.rename_rule_correct.
  assert (E : forall p,
    BC.rule_holds body_cases
      (fun i => fin_match p (cases_env H k n G t T)
        ((fin_match v1 (fin_match v2 (fin_match v3 (fin_match v4 (fin_match v0
          (fin_match v6 (fin_match v7 (fin_match v8 (fin_match v9
            (fin_match v10 (fun z : Fin 0 => match z with end))))))))))) i)) R <->
    BC.rule_holds body_cases (cases_env H p n G t T) R).
  { intro p; apply BC.rule_extensional; [|apply EQ_refl]; intro z.
    do 10 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z. }
  split.
  - intros [HS [p [Hp [Ek HC]]]]; split; [exact HS |].
    exists p; split; [exact Hp |]; split; [exact Ek |apply (proj1 (E p)); exact HC].
  - intros [HS [p [Hp [Ek HC]]]]; split; [exact HS |].
    exists p; split; [exact Hp |]; split; [exact Ek |apply (proj2 (E p)); exact HC].
Qed.
Lemma typing_step_correct H R k n G t T :
  BC.step typing_rule (params H) R (node k n G t T) <->
  IN k omega_codes /\ IN n omega_codes /\ IN G H /\ IN t H /\ IN T H /\
    BC.rule_holds typing_cases (cases_env H k n G t T) R.
Proof.
  unfold BC.step, typing_rule; cbn [BC.rule_holds]; setoid_rewrite node_formula_correct;
    setoid_rewrite BW.rename_rule_correct; cbv [params SC.context_params fin_match eq_rect]; split.
  - intros (k' & Hk & n' & Hn & G' & HG & t' & Ht & T' & HT & E & HC).
    destruct (node_injective _ _ _ _ _ _ _ _ _ _ E) as [Ek [En [EG [Et ET]]]].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Ek |exact Hk] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact En |exact Hn] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact EG |exact HG] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact Et |exact Ht] |].
    split; [eapply IN_sound_left; [apply EQ_sym; exact ET |exact HT] |].
    apply (proj2 (cases_ext typing_cases H k n G t T k' n' G' t' T' R Ek En EG Et ET)).
    refine (proj1 (BC.rule_extensional typing_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 10 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
  - intros [Hk [Hn [HG [Ht [HT HC]]]]]; exists k; split; [exact Hk |].
    exists n; split; [exact Hn |]. exists G; split; [exact HG |].
    exists t; split; [exact Ht |]. exists T; split; [exact HT |]. split; [apply EQ_refl |].
    refine (proj1 (BC.rule_extensional typing_cases _ _ R R _ (EQ_refl R)) HC).
    intro z; do 10 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Lemma typing_relation_unfold H k n G t T :
  IN (node k n G t T) (typing_relation H) <->
  IN (node k n G t T) H /\ IN k omega_codes /\ IN n omega_codes /\ IN G H /\ IN t H /\ IN T H /\
  (holds SC.context_formula (SC.formula_env H n G) /\
   holds SC.term_formula (SC.formula_env H n t) /\ holds SC.term_formula (SC.formula_env H n T)) /\
  exists p, IN p omega_codes /\ EQ k (Sing p) /\
    BC.rule_holds body_cases (cases_env H p n G t T) (typing_relation H).
Proof.
  unfold typing_relation at 1; rewrite BW.least_unfold, typing_step_correct, typing_cases_correct; reflexivity.
Qed.

(** A recursive induction hypothesis only concerns STRICTLY smaller heights. *)
Definition recursive_sound R k := forall n G t T,
  IN (node (numeral k) (numeral n) G t T) R ->
  exists D : Ctx nat n, exists x A : Term nat n,
    EQ G (DC.context_code D) /\ EQ t (DC.term_code x) /\ EQ T (DC.term_code A) /\
    @typ nat RankSorts n D x A.
Lemma recursive_in_context R k (IH : recursive_sound R k) n (G : Ctx nat n) s D t T :
  EQ s (numeral n) -> EQ D (DC.context_code G) ->
  IN (node (numeral k) s D t T) R ->
  exists x A : Term nat n, EQ t (DC.term_code x) /\ EQ T (DC.term_code A) /\ @typ nat RankSorts n G x A.
Proof.
  intros Es ED HX.
  assert (HX' : IN (node (numeral k) (numeral n) (DC.context_code G) t T) R).
  { eapply IN_sound_left; [apply node_congruent;
      [apply EQ_refl |exact Es |exact ED |apply EQ_refl |apply EQ_refl] |exact HX]. }
  destruct (IH n (DC.context_code G) t T HX') as (D' & x & A & EG & Et & EA & HD).
  apply DC.context_code_injective in EG; subst D'; exists x, A; auto.
Qed.
Lemma sort_code_agreement {n} (T : Term nat n) U l i :
  EQ U (DC.term_code T) -> EQ U (Couple (numeral 0) l) -> EQ l (numeral i) -> T = 𝓤 i.
Proof.
  intros ET EU Ei; apply DC.term_code_injective; eapply EQ_tran; [apply EQ_sym; exact ET |].
  eapply EQ_tran; [exact EU |apply Couple_sound_right; exact Ei].
Qed.
Lemma product_code_inversion {n} (P : Term nat n) a b :
  EQ (DC.term_code P) (BW.node (numeral 1) a b) ->
  exists A : Term nat n, exists B : Term nat (S n),
    P = Π A B /\ EQ a (DC.term_code A) /\ EQ b (DC.term_code B).
Proof.
  destruct P; cbn [DC.term_code]; intro E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate.
  exists P1, P2; split; [reflexivity |].
  pose proof (Couple_inj_right _ _ _ _ E) as Ep; split; apply EQ_sym;
    [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
Qed.

Section Soundness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma lookup_value {n} (G : Ctx nat n) (i : Fin n) j T :
  EQ j (numeral (DC.fin_index i)) ->
  holds CL.context_lookup_formula (CL.formula_env H j (DC.context_code G) T) ->
  EQ T (DC.term_code (Context.index G i)).
Proof.
  intros Ej HX; apply (CL.original_context_lookup_formula_correct W H HW HO HH G i T).
  refine (proj1 (holds_extensional CL.context_lookup_formula _ _ _) HX); intro z.
  do 7 (dependent elimination z as [fzero |fsucc z];
    [cbv [CL.formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma substitution_value {n} (B : Term nat (S n)) (u : Term nat n) b x T :
  EQ b (DC.term_code B) -> EQ x (DC.term_code u) ->
  holds SU.substitution_formula (SU.formula_env H Vide x b T) ->
  EQ T (DC.term_code (subst B u)).
Proof.
  intros EB Ex HX; apply (SU.original_subst_formula_correct W H HW HO HH B u T).
  refine (proj1 (holds_extensional SU.substitution_formula _ _ _) HX); intro z.
  do 8 (dependent elimination z as [fzero |fsucc z];
    [cbv [SU.formula_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.
Lemma conversion_value {n} (A B : Term nat n) a b :
  EQ a (DC.term_code A) -> EQ b (DC.term_code B) ->
  holds CV.conversion_formula (CV.BR.cases_env H a b) -> def_equiv nat n A B.
Proof.
  intros EA EB HX; apply (CV.original_conversion_formula_correct W H HW HO HH A B).
  refine (proj1 (holds_extensional CV.conversion_formula _ _ _) HX); intro z.
  do 6 (dependent elimination z as [fzero |fsucc z];
    [cbv [CV.BR.cases_env fin_match eq_rect]; auto using EQ_refl |]); dependent elimination z.
Qed.

Theorem body_cases_sound R k (IH : recursive_sound R k) n (G : Ctx nat n) t T :
  BC.rule_holds body_cases (cases_env H (numeral k) (numeral n) (DC.context_code G) t T) R ->
  exists x A : Term nat n, EQ t (DC.term_code x) /\ EQ T (DC.term_code A) /\ @typ nat RankSorts n G x A.
Proof.
  rewrite body_cases_correct; intros [HS|[HV|[HP|[HL|[HA|HC]]]]].
  - destruct HS as (l & Hl & Et & ET); apply omega_membership in Hl as [i Ei].
    exists (𝓤 i), (𝓤 0); split.
    + eapply EQ_tran; [exact Et |apply Couple_sound_right; exact Ei].
    + split; [exact ET |constructor; reflexivity].
  - destruct HV as (j & Hj & Et & Hjn & HT).
    apply finite_carrier_membership in Hjn as (v & Hv & Ej).
    destruct (SC.fin_index_exists n v Hv) as [i Ei].
    assert (Eji : EQ j (numeral (DC.fin_index i))) by (rewrite Ei; exact Ej).
    exists (var i), (Context.index G i); split.
    + eapply EQ_tran; [exact Et |apply Couple_sound_right; exact Eji].
    + split; [eapply lookup_value; eassumption |constructor].
  - destruct HP as (a & Ha & b & Hb & la & Hla & lb & Hlb & l & Hl & UA & HUA &
      UB & HUB & D & HD & s & Hs & HE & RA & RB).
    destruct HE as (Es & ED & EUa & EUb & ET & Et & HL).
    apply omega_membership in Hla as [i Ei]; apply omega_membership in Hlb as [j Ej];
      apply omega_membership in Hl as [h Eh].
    destruct (recursive_in_context R k IH n G _ _ a UA (EQ_refl _) (EQ_refl _) (proj2 RA))
      as (A & U & Ea & EUA & DA).
    pose proof (sort_code_agreement U UA la i EUA EUa Ei) as EU; subst U.
    assert (ED' : EQ D (DC.context_code (G & A))).
    { eapply EQ_tran; [exact ED |apply Couple_sound_right; exact Ea]. }
    destruct (recursive_in_context R k IH (S n) (G & A) s D b UB Es ED' (proj2 RB))
      as (B & V & Eb & EUB & DB).
    pose proof (sort_code_agreement V UB lb j EUB EUb Ej) as EV; subst V.
    exists (Π A B), (𝓤 h); split.
    + eapply EQ_tran; [exact Et |apply BW.node_congruent; [apply EQ_refl |exact Ea |exact Eb]].
    + split; [eapply EQ_tran; [exact ET |apply Couple_sound_right; exact Eh] |].
      eapply typ_Π; [exact DA |exact DB |].
      exact (proj1 (rank_codes_correct la lb l i j h Ei Ej Eh) HL).
  - destruct HL as (a & Ha & b & Hb & B & HB & l & Hl & U & HU & D & HD & s & Hs & HE & RA & RB).
    destruct HE as (Es & ED & EU & Et & ET); apply omega_membership in Hl as [i Ei].
    destruct (recursive_in_context R k IH n G _ _ a U (EQ_refl _) (EQ_refl _) (proj2 RA))
      as (A & V & Ea & EV & DA).
    pose proof (sort_code_agreement V U l i EV EU Ei) as EV'; subst V.
    assert (ED' : EQ D (DC.context_code (G & A))).
    { eapply EQ_tran; [exact ED |apply Couple_sound_right; exact Ea]. }
    destruct (recursive_in_context R k IH (S n) (G & A) s D b B Es ED' (proj2 RB))
      as (body & BT & Eb & EB & DB).
    exists (lam A body), (Π A BT); split.
    + eapply EQ_tran; [exact Et |apply BW.node_congruent; [apply EQ_refl |exact Ea |exact Eb]].
    + split; [eapply EQ_tran; [exact ET |apply BW.node_congruent; [apply EQ_refl |exact Ea |exact EB]] |].
      eapply typ_λ; eassumption.
  - destruct HA as (f & Hf & u & Hu & A & HA & B & HB & P & HP & HE & RF & RU).
    destruct HE as (Et & EP & HS).
    destruct (recursive_in_context R k IH n G _ _ f P (EQ_refl _) (EQ_refl _) (proj2 RF))
      as (f' & P' & Ef & EP' & DF).
    assert (EP'' : EQ (DC.term_code P') (BW.node (numeral 1) A B)).
    { eapply EQ_tran; [apply EQ_sym; exact EP' |exact EP]. }
    destruct (product_code_inversion P' A B EP'') as (A' & B' & EPP & EA & EB); subst P'.
    destruct (recursive_in_context R k IH n G _ _ u A (EQ_refl _) (EQ_refl _) (proj2 RU))
      as (u' & U & Eu & EU & DU).
    assert (EUA : U = A').
    { apply DC.term_code_injective; eapply EQ_tran; [apply EQ_sym; exact EU |exact EA]. }
    subst U; exists (app f' u'), (subst B' u'); split.
    + eapply EQ_tran; [exact Et |apply BW.node_congruent; [apply EQ_refl |exact Ef |exact Eu]].
    + split; [eapply substitution_value; eassumption |eapply typ_app; eassumption].
  - destruct HC as (A & HA & l & Hl & U & HU & HE & RT & RA).
    destruct HE as [EU HC]; apply omega_membership in Hl as [i Ei].
    destruct (recursive_in_context R k IH n G _ _ t A (EQ_refl _) (EQ_refl _) (proj2 RT))
      as (t' & A' & Et & EA & DT).
    destruct (recursive_in_context R k IH n G _ _ T U (EQ_refl _) (EQ_refl _) (proj2 RA))
      as (T' & U' & ET & EU' & DA).
    pose proof (sort_code_agreement U' U l i EU' EU Ei) as EUU; subst U'.
    exists t', T'; split; [exact Et |]; split; [exact ET |].
    eapply typ_conv; [exact DT |exact DA |eapply conversion_value; eassumption].
Qed.

Theorem typing_relation_reconstruct k : recursive_sound (typing_relation H) k.
Proof.
  induction k as [|k IH]; intros n G t T HX; apply typing_relation_unfold in HX;
    destruct HX as (_ & _ & _ & _ & _ & _ & HS & p & Hp & Ek & HC).
  - destruct (not_EQ_Vide_Sing p Ek).
  - apply EQ_Sing_EQ in Ek.
    destruct HS as [HG _]; destruct (SC.context_formula_sound H n G HG) as [D ED].
    assert (HC' : BC.rule_holds body_cases
      (cases_env H (numeral k) (numeral n) (DC.context_code D) t T) (typing_relation H)).
    { apply (proj1 (cases_ext body_cases H p (numeral n) G t T (numeral k) (numeral n)
        (DC.context_code D) t T (typing_relation H) (EQ_sym _ _ Ek) (EQ_refl _) ED (EQ_refl _) (EQ_refl _)));
        exact HC. }
    destruct (body_cases_sound (typing_relation H) k IH n D t T HC') as (x & A & Et & EA & HD).
    exists D, x, A; auto.
Qed.
Theorem typing_relation_sound k n (G : Ctx nat n) (t T : Term nat n) :
  IN (node (numeral k) (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T))
    (typing_relation H) -> @typ nat RankSorts n G t T.
Proof.
  intro HX; destruct (typing_relation_reconstruct k n _ _ _ HX) as (D & x & A & EG & Et & EA & HD).
  apply DC.context_code_injective in EG; apply DC.term_code_injective in Et;
    apply DC.term_code_injective in EA; now subst.
Qed.
End Soundness.

Section Completeness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma node_bound k n G t T :
  IN k H -> IN n H -> IN G H -> IN t H -> IN T H -> IN (node k n G t T) H.
Proof.
  intros; unfold node, SU.quad; repeat apply (DC.pair_bound W H HW HH); assumption.
Qed.
Lemma term_bound {n} (t : Term nat n) : IN (DC.term_code t) H.
Proof. apply (DC.term_code_bound W H HW HO HH). Qed.
Lemma context_bound {n} (G : Ctx nat n) : IN (DC.context_code G) H.
Proof. apply (DC.context_code_bound W H HW HO HH). Qed.
Lemma native_node_bound k n (G : Ctx nat n) (t T : Term nat n) :
  IN (node (numeral k) (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T)) H.
Proof.
  apply node_bound; auto using term_bound, context_bound;
    apply (DC.numeral_bound W H HO HH).
Qed.
Lemma typing_relation_intro k n (G : Ctx nat n) (t T : Term nat n) :
  BC.rule_holds body_cases
    (cases_env H (numeral k) (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T))
    (typing_relation H) ->
  IN (node (numeral (S k)) (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T))
    (typing_relation H).
Proof.
  intro HB; apply typing_relation_unfold; split; [apply native_node_bound |].
  split; [apply numeral_in_omega |]; split; [apply numeral_in_omega |].
  split; [apply context_bound |]; split; [apply term_bound |]; split; [apply term_bound |].
  split.
  - split.
    + apply (SC.original_context_formula_correct W H HW HO HH); exists G; apply EQ_refl.
    + split; apply (SC.original_term_formula_correct W H HW HO HH);
        [exists t |exists T]; apply EQ_refl.
  - exists (numeral k); split; [apply numeral_in_omega |]; split; [apply EQ_refl |exact HB].
Qed.

Local Ltac typed_witness x := exists x; split;
  [solve [auto using term_bound, context_bound, numeral_in_omega] |].

(** Completeness supplies a height and all larger heights, so the two premises
    of a rule can share a predecessor counter. No height bound is assumed. *)
Theorem typing_relation_complete n (G : Ctx nat n) (t T : Term nat n) :
  @typ nat RankSorts n G t T -> exists h, forall k, h <= k ->
  IN (node (numeral k) (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T))
    (typing_relation H).
Proof.
  intro DT; induction DT as
    [n G i j Hj
    |n G A B ia ib i DA IHA DB IHB HR
    |n G i
    |n G A body B i DA IHA DB IHB
    |n G f B u A DF IHF DU IHU
    |n G t T A i DT IHT DA IHA E].
  - change (j = 0) in Hj; subst j; exists 1; intros [|k] Hk; [lia |].
    apply typing_relation_intro, body_cases_correct; left.
    typed_witness (numeral i); split; apply EQ_refl.
  - destruct IHA as [hA IHA]; destruct IHB as [hB IHB].
    exists (S (Nat.max hA hB)); intros [|k] Hk; [lia |].
    assert (HA : hA <= k) by (pose proof (Nat.le_max_l hA hB); lia).
    assert (HB : hB <= k) by (pose proof (Nat.le_max_r hA hB); lia).
    apply typing_relation_intro, body_cases_correct; right; right; left.
    typed_witness (DC.term_code A); typed_witness (DC.term_code B).
    typed_witness (numeral ia); typed_witness (numeral ib); typed_witness (numeral i).
    typed_witness (@DC.term_code n (𝓤 ia)); typed_witness (@DC.term_code (S n) (𝓤 ib)).
    typed_witness (DC.context_code (G & A)); typed_witness (numeral (S n)).
    split.
    + split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |].
      split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |].
      apply (proj2 (rank_codes_correct _ _ _ ia ib i (EQ_refl _) (EQ_refl _) (EQ_refl _))); exact HR.
    + split; split; [apply native_node_bound |apply IHA; exact HA |
        apply native_node_bound |apply IHB; exact HB].
  - exists 1; intros [|k] Hk; [lia |]; apply typing_relation_intro, body_cases_correct; right; left.
    typed_witness (numeral (DC.fin_index i)); split; [apply EQ_refl |].
    split.
    + apply finite_carrier_membership; exists (DC.fin_index i); split;
        [apply SC.fin_index_bound |apply EQ_refl].
    + apply (CL.original_context_lookup_formula_correct W H HW HO HH G i); apply EQ_refl.
  - destruct IHA as [hA IHA]; destruct IHB as [hB IHB].
    exists (S (Nat.max hA hB)); intros [|k] Hk; [lia |].
    assert (HA : hA <= k) by (pose proof (Nat.le_max_l hA hB); lia).
    assert (HB : hB <= k) by (pose proof (Nat.le_max_r hA hB); lia).
    apply typing_relation_intro, body_cases_correct; right; right; right; left.
    typed_witness (DC.term_code A); typed_witness (DC.term_code body); typed_witness (DC.term_code B).
    typed_witness (numeral i); typed_witness (@DC.term_code n (𝓤 i)).
    typed_witness (DC.context_code (G & A)); typed_witness (numeral (S n)); split.
    + split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; [apply EQ_refl |]; split; apply EQ_refl.
    + split; split; [apply native_node_bound |apply IHA; exact HA |
        apply native_node_bound |apply IHB; exact HB].
  - destruct IHF as [hf IHF]; destruct IHU as [hu IHU].
    exists (S (Nat.max hf hu)); intros [|k] Hk; [lia |].
    assert (HF : hf <= k) by (pose proof (Nat.le_max_l hf hu); lia).
    assert (HU : hu <= k) by (pose proof (Nat.le_max_r hf hu); lia).
    apply typing_relation_intro, body_cases_correct; right; right; right; right; left.
    typed_witness (DC.term_code f); typed_witness (DC.term_code u).
    typed_witness (DC.term_code A); typed_witness (DC.term_code B); typed_witness (DC.term_code (Π A B)).
    split.
    + split; [apply EQ_refl |]; split; [apply EQ_refl |].
      apply (SU.original_subst_formula_correct W H HW HO HH B u); apply EQ_refl.
    + split; split; [apply native_node_bound |apply IHF; exact HF |
        apply native_node_bound |apply IHU; exact HU].
  - destruct IHT as [ht IHT]; destruct IHA as [ha IHA].
    exists (S (Nat.max ht ha)); intros [|k] Hk; [lia |].
    assert (HT : ht <= k) by (pose proof (Nat.le_max_l ht ha); lia).
    assert (HA : ha <= k) by (pose proof (Nat.le_max_r ht ha); lia).
    apply typing_relation_intro, body_cases_correct; right; right; right; right; right.
    typed_witness (DC.term_code A); typed_witness (numeral i); typed_witness (@DC.term_code n (𝓤 i)).
    split.
    + split; [apply EQ_refl |apply (CV.original_conversion_formula_correct W H HW HO HH A T); exact E].
    + split; split; [apply native_node_bound |apply IHT; exact HT |
        apply native_node_bound |apply IHA; exact HA].
Qed.
End Completeness.

Definition formula_env H n G t T := fin_match T (fin_match t (fin_match G
  (fin_match n (params H)))).
Definition typing_certificate : Formula 10 := BW.least_setF typing_rule
  (fin_match v5 (fin_match v6 (fin_match v7 (fin_match v8 (fin_match v9
    (fun z : Fin 0 => match z with end)))))) v5 v8 v0.
Definition typing_formula : Formula 9 := ex v7
  (conj typing_certificate (ex v6 (node_memberF v1 v0 v5 v4 v3 v2))).
Lemma typing_certificate_correct H n G t T D :
  holds typing_certificate (fin_match D (formula_env H n G t T)) <-> EQ D (typing_relation H).
Proof.
  apply BW.least_set_correct_params; [apply EQ_refl |]; intro z.
  do 5 (dependent elimination z as [fzero |fsucc z]; [apply EQ_refl |]); dependent elimination z.
Qed.
Theorem typing_formula_graph H n G t T :
  holds typing_formula (formula_env H n G t T) <->
  exists k, IN (node (numeral k) n G t T) (typing_relation H).
Proof.
  unfold typing_formula; cbn [holds]; split.
  - intros (D & _ & ED & k & Hk & HX); apply typing_certificate_correct in ED;
      apply node_member_correct in HX; apply omega_membership in Hk as [i Ei]; exists i.
    eapply IN_sound_left; [apply node_congruent;
      [exact Ei |apply EQ_refl |apply EQ_refl |apply EQ_refl |apply EQ_refl] |].
    eapply IN_sound_right; [exact ED |exact HX].
  - intros [k HX]; exists (typing_relation H); split; [apply INC_IN_Power, BC.least_bound |].
    split; [apply typing_certificate_correct, EQ_refl |]; exists (numeral k); split;
      [apply numeral_in_omega |apply node_member_correct; exact HX].
Qed.
Theorem original_typing_formula_correct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H)
  n (G : Ctx nat n) (t T : Term nat n) :
  holds typing_formula (formula_env H (numeral n) (DC.context_code G) (DC.term_code t) (DC.term_code T)) <->
  @typ nat RankSorts n G t T.
Proof.
  rewrite typing_formula_graph; split.
  - intros [k HX]; exact (typing_relation_sound W H HW HO HH k n G t T HX).
  - intro DT; destruct (typing_relation_complete W H HW HO HH n G t T DT) as [h HHt].
    exists h; apply HHt, Nat.le_refl.
Qed.
Theorem original_typing_formula_reconstruct W H
  (HW : transitive_set W) (HO : INC omega_codes W) (HH : tower_envelope W H) n G t T :
  holds typing_formula (formula_env H (numeral n) G t T) <->
  exists D : Ctx nat n, exists x A : Term nat n,
    EQ G (DC.context_code D) /\ EQ t (DC.term_code x) /\ EQ T (DC.term_code A) /\
    @typ nat RankSorts n D x A.
Proof.
  rewrite typing_formula_graph; split.
  - intros [k HX]; exact (typing_relation_reconstruct W H HW HO HH k n G t T HX).
  - intros (D & x & A & EG & Et & EA & DT).
    destruct (typing_relation_complete W H HW HO HH n D x A DT) as [h HHt]; exists h.
    eapply IN_sound_left; [apply node_congruent;
      [apply EQ_refl |apply EQ_refl |apply EQ_sym; exact EG |apply EQ_sym; exact Et |apply EQ_sym; exact EA] |].
    apply HHt, Nat.le_refl.
Qed.
Theorem typing_candidate_exists_in_BZC :
  MaterialSetTheory.MaterialSetTheory.derives MaterialZermelo.MaterialZermelo.BZC 7 nil
    (MaterialSetTheory.MaterialSetTheory.bounded_separation v0 (BC.least_formula typing_rule)).
Proof. apply BC.candidate_exists_in_BZC. Qed.

Print Assumptions typing_cases_correct.
Print Assumptions typing_step_correct.
Print Assumptions typing_relation_unfold.
Print Assumptions body_cases_sound.
Print Assumptions typing_relation_reconstruct.
Print Assumptions typing_relation_sound.
Print Assumptions typing_relation_complete.
Print Assumptions typing_formula_graph.
Print Assumptions original_typing_formula_correct.
Print Assumptions original_typing_formula_reconstruct.
Print Assumptions typing_candidate_exists_in_BZC.
End BoundedTyping.
