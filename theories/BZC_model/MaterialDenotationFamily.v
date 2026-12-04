(** Internal choice for the EXISTING denotation-family formula. Totality
    remains an explicit object-language premise, not a native soundness
    bridge. Selected lookups denote at the ORIGINAL extended valuation. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkBZCModel Require Import MaterialValidityConstructors
  MaterialSemanticValidity MaterialLogic MaterialPairs MaterialGraphs
  MaterialSelectedGraphs BoundedDenotationChoice.

Module MaterialDenotationFamily.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN.
Module F := BoundedDenotationChoice.BoundedDenotationChoice.
Module G := MaterialGraphs.MaterialGraphs.
Module SG := MaterialSelectedGraphs.MaterialSelectedGraphs.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation up := DR.up.

Definition parameters {n} (p : Fin 14 -> Fin n) (a D r t : Fin n) : Fin 18 -> Fin n :=
  fin_match t (fin_match r (fin_match D (fin_match a p))).
Definition familyF {n} (p : Fin 14 -> Fin n) a D r t x y :=
  G.relationF F.family_formula (parameters p a D r t) x y.

Lemma family_literal : embed_bounded F.family_formula =
  ex (conj (member v0 (up 7 DR.DG.hslot))
    (conj (Z.ordered_pairF v0 v2 (up 4 v0))
      (denotationF (fun i => up 7 i) (up 6 v0) (up 5 v0) v0 (up 3 v0) v1))).
Proof. reflexivity. Qed.
Lemma family_shape {n} (p : Fin 14 -> Fin n) a D r t x y :
  familyF p a D r t x y =
  ex (conj (member v0 (fsucc (p DR.DG.hslot)))
    (conj (Z.ordered_pairF v0 (fsucc x) (fsucc r))
      (denotationF (fun i => fsucc (p i)) (fsucc a) (fsucc D) v0 (fsucc t) (fsucc y)))).
Proof.
  unfold familyF, G.relationF; rewrite family_literal; cbn [rename].
  rewrite couple_rename, denotation_rename; reflexivity.
Qed.
Lemma family_rename {n m} (p : Fin 14 -> Fin n) a D r t x y (h : Fin n -> Fin m) :
  rename h (familyF p a D r t x y) =
  familyF (fun i => h (p i)) (h a) (h D) (h r) (h t) (h x) (h y).
Proof.
  rewrite !family_shape; cbn [rename]; rewrite couple_rename, denotation_rename; reflexivity.
Qed.

Lemma denotation_valuation_transport n C (p : Fin 14 -> Fin n) a D r r' t y :
  derives Z.BZC n C (equal r r') ->
  derives Z.BZC n C (denotationF p a D r t y) ->
  derives Z.BZC n C (denotationF p a D r' t y).
Proof.
  intros E H.
  replace (denotationF p a D r' t y) with
    (instantiate (denotationF (fun i => fsucc (p i))
      (fsucc a) (fsucc D) v0 (fsucc t) (fsucc y)) r')
    by (unfold instantiate; rewrite denotation_rename; reflexivity).
  eapply d_equality; [exact E |].
  unfold instantiate; rewrite denotation_rename; exact H.
Qed.

Lemma family_intro n C (p : Fin 14 -> Fin n) a D r t x y rho :
  derives Z.BZC n C (member rho (p DR.DG.hslot)) ->
  derives Z.BZC n C (Z.ordered_pairF rho x r) ->
  derives Z.BZC n C (denotationF p a D rho t y) ->
  derives Z.BZC n C (familyF p a D r t x y).
Proof.
  intros HB HP HD; rewrite family_shape; apply (d_exists _ _ _ _ rho).
  unfold instantiate; cbn [rename]; rewrite couple_rename, denotation_rename.
  apply d_and; [exact HB |apply d_and; assumption].
Qed.

Theorem family_denotation n (p : Fin 14 -> Fin n) a D r t x y rho :
  derives Z.BZC n nil (impl (Z.ordered_pairF rho x r)
    (impl (familyF p a D r t x y) (denotationF p a D rho t y))).
Proof.
  rewrite family_shape; apply d_impl, d_impl.
  eapply d_exists_elim; [mhead |].
  cbn [List.map]; unfold shift; rewrite denotation_rename.
  eapply denotation_valuation_transport with (r := v0); [|mhead].
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, ordered_pair_unique |mhead] |mget].
Qed.

Theorem family_equivalent n (p : Fin 14 -> Fin n) a D r t x y rho :
  derives Z.BZC n nil (impl (member rho (p DR.DG.hslot))
    (impl (Z.ordered_pairF rho x r)
      (iffF (familyF p a D r t x y) (denotationF p a D rho t y)))).
Proof.
  apply d_impl, d_impl, d_and; apply d_impl.
  - eapply d_apply; [eapply d_apply; [apply closed_in_context, family_denotation |mget] |mget].
  - eapply family_intro; mget.
Qed.

Print Assumptions denotation_valuation_transport.
Definition totalF {n} (p : Fin 14 -> Fin n) a D r t X Y :=
  G.relation_totalF F.family_formula (parameters p a D r t) X Y.
Definition chosenF {n} (p : Fin 14 -> Fin n) a D r t g X Y :=
  SG.chosenF F.family_formula (parameters p a D r t) g X Y.

Lemma relation_parameters {n m} (p : Fin 14 -> Fin n) a D r t
    (h : Fin n -> Fin m) x y :
  G.relationF F.family_formula (fun i => h (parameters p a D r t i)) x y =
  familyF (fun i => h (p i)) (h a) (h D) (h r) (h t) x y.
Proof.
  unfold familyF, G.relationF; apply rename_ext; intro i.
  do 6 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma chosen_parameters {n m} (p : Fin 14 -> Fin n) a D r t
    (h : Fin n -> Fin m) g X Y :
  SG.chosenF F.family_formula (fun i => h (parameters p a D r t i)) g X Y =
  chosenF (fun i => h (p i)) (h a) (h D) (h r) (h t) g X Y.
Proof.
  unfold chosenF, SG.chosenF.
  rewrite (relation_parameters p a D r t (fun i => fsucc (fsucc (h i))) v1 v0),
    (relation_parameters (fun i => h (p i)) (h a) (h D) (h r) (h t)
      (fun i => fsucc (fsucc i)) v1 v0).
  reflexivity.
Qed.
Lemma chosen_rename {n m} (p : Fin 14 -> Fin n) a D r t g X Y (h : Fin n -> Fin m) :
  rename h (chosenF p a D r t g X Y) =
  chosenF (fun i => h (p i)) (h a) (h D) (h r) (h t) (h g) (h X) (h Y).
Proof. unfold chosenF at 1; rewrite SG.chosen_rename, chosen_parameters; reflexivity. Qed.

(** This instantiates internal bounded choice with the literal original
    formula. It DOES NOT prove that denotation is total on typed inputs. *)
Theorem denotation_family_choice n (p : Fin 14 -> Fin n) a D r t X Y :
  derives Z.BZC n nil (impl (totalF p a D r t X Y)
    (ex (chosenF (fun i => fsucc (p i)) (fsucc a) (fsucc D) (fsucc r) (fsucc t)
      v0 (fsucc X) (fsucc Y)))).
Proof.
  pose proof (SG.bounded_formula_choice 18 n F.family_formula (parameters p a D r t) X Y) as H.
  rewrite chosen_parameters in H; exact H.
Qed.

Lemma chosen_family_lookup n C (p : Fin 14 -> Fin n) a D r t g X Y x y :
  derives Z.BZC n C (chosenF p a D r t g X Y) ->
  derives Z.BZC n C (Z.applicationF g x y) ->
  derives Z.BZC n C (familyF p a D r t x y).
Proof.
  intros HC HA.
  pose proof (d_specialize _ _ _ _ x (d_and_right _ _ _ _ _ HC)) as H1.
  unfold instantiate in H1; cbn [rename] in H1; rewrite G.relation_rename in H1.
  pose proof (d_specialize _ _ _ _ y H1) as H2.
  unfold instantiate in H2; cbn [rename] in H2; rewrite G.relation_rename in H2.
  exact (d_apply _ _ _ _ _ H2 HA).
Qed.

Theorem chosen_family_denotation n (p : Fin 14 -> Fin n) a D r t g X Y x y rho :
  derives Z.BZC n nil (impl (chosenF p a D r t g X Y)
    (impl (Z.applicationF g x y) (impl (Z.ordered_pairF rho x r)
      (denotationF p a D rho t y)))).
Proof.
  apply d_impl, d_impl, d_impl.
  eapply d_apply; [eapply d_apply; [apply closed_in_context, family_denotation |mget] |].
  eapply chosen_family_lookup; mget.
Qed.
Print Assumptions denotation_family_choice.
Lemma chosen_total_apply n C (p : Fin 14 -> Fin n) a D r t g X Y x :
  derives Z.BZC n C (chosenF p a D r t g X Y) ->
  derives Z.BZC n C (member x X) ->
  derives Z.BZC n C (ex (conj (member v0 (fsucc Y))
    (Z.applicationF (fsucc g) (fsucc x) v0))).
Proof.
  intros HC HX.
  assert (HT : derives Z.BZC n C (all (impl (member v0 (fsucc X))
    (ex (conj (member v0 (fsucc (fsucc Y)))
      (Z.applicationF (fsucc (fsucc g)) v1 v0)))))).
  { eapply d_and_left, d_and_right, d_and_left; exact HC. }
  pose proof (d_specialize _ _ _ _ x HT) as HS.
  unfold instantiate in HS; cbn [rename] in HS.
  exact (d_apply _ _ _ _ _ HS HX).
Qed.

Theorem chosen_family_inhabited n (p : Fin 14 -> Fin n) a D r t g X Y x rho :
  derives Z.BZC n nil (impl (chosenF p a D r t g X Y)
    (impl (member x X) (impl (Z.ordered_pairF rho x r)
      (ex (conj (member v0 (fsucc Y))
        (conj (Z.applicationF (fsucc g) (fsucc x) v0)
          (denotationF (fun i => fsucc (p i)) (fsucc a) (fsucc D)
            (fsucc rho) (fsucc t) v0))))))).
Proof.
  apply d_impl, d_impl, d_impl.
  eapply d_exists_elim; [eapply chosen_total_apply; mget |].
  cbn [List.map]; unfold shift; rewrite chosen_rename.
  apply (d_exists _ _ _ _ v0); unfold instantiate; cbn [rename]; rewrite !denotation_rename.
  apply d_and; [mhead |apply d_and; [mhead |]].
  eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (chosen_family_denotation _ (fun i => fsucc (p i))
      (fsucc a) (fsucc D) (fsucc r) (fsucc t) (fsucc g) (fsucc X) (fsucc Y)
      (fsucc x) v0 (fsucc rho)) |mnth 3] |mhead] |mnth 1].
Qed.
Print Assumptions chosen_family_inhabited.
Print Assumptions chosen_family_denotation.
Print Assumptions family_denotation.
Print Assumptions family_equivalent.
End MaterialDenotationFamily.
