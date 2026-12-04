(** Internal laws for the EXISTING semantic-validity formula. Native
    validity, reconstruction and ambient soundness are not used as proofs. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialNodes
  MaterialClosure MaterialModelClosure BoundedClosure BoundedWeakening
  BoundedDenotationRules BoundedSemanticValidity.

Module MaterialSemanticValidity.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module MN := MaterialNodes.MaterialNodes.
Module MC := MaterialClosure.MaterialClosure.
Module MM := MaterialModelClosure.MaterialModelClosure.
Module BC := BoundedClosure.BoundedClosure.
Module BV := BoundedSemanticValidity.BoundedSemanticValidity.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Module BW := BoundedWeakening.BoundedWeakening.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Definition up3 {n} (i : Fin n) := fsucc (fsucc (fsucc i)).

Definition scopedF {n} q (p : Fin 14 -> Fin n) (a t : Fin n) :=
  embed_bounded (DR.scopedF q p a t).
Lemma scoped_rename {n m} q (p : Fin 14 -> Fin n) a t (h : Fin n -> Fin m) :
  rename h (scopedF q p a t) = scopedF q (fun i => h (p i)) (h a) (h t).
Proof.
  unfold scopedF, DR.scopedF, BoundedTypingRules.BoundedTypingRules.scopedF.
  rewrite !embed_rename, rename_comp.
  apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); dependent elimination i.
Qed.
Definition scopesF {n} (p : Fin 14 -> Fin n) (a G r : Fin n) :=
  conj (scopedF BV.SC.context_formula p a G) (scopedF BV.SC.valuation_formula p a r).
Lemma scopes_literal {n} (p : Fin 14 -> Fin n) a G r :
  embed_bounded (BV.scopesF p a G r) = scopesF p a G r.
Proof. reflexivity. Qed.
Lemma scopes_rename {n m} (p : Fin 14 -> Fin n) a G r (h : Fin n -> Fin m) :
  rename h (scopesF p a G r) = scopesF (fun i => h (p i)) (h a) (h G) (h r).
Proof.
  unfold scopesF; cbn [rename]; rewrite !scoped_rename; reflexivity.
Qed.

Lemma scopes_transport n C (p : Fin 14 -> Fin n) (a a' G G' r r' : Fin n) :
  derives Z.BZC n C (equal a a') -> derives Z.BZC n C (equal G G') ->
  derives Z.BZC n C (equal r r') -> derives Z.BZC n C (scopesF p a G r) ->
  derives Z.BZC n C (scopesF p a' G' r').
Proof.
  intros EA EG ER HS.
  assert (HA : derives Z.BZC n C (scopesF p a' G r)).
  { replace (scopesF p a' G r) with
      (instantiate (scopesF (fun i => fsucc (p i)) v0 (fsucc G) (fsucc r)) a')
      by (unfold instantiate; rewrite scopes_rename; reflexivity).
    eapply d_equality; [exact EA |].
    unfold instantiate; rewrite scopes_rename; exact HS. }
  assert (HG : derives Z.BZC n C (scopesF p a' G' r)).
  { replace (scopesF p a' G' r) with
      (instantiate (scopesF (fun i => fsucc (p i)) (fsucc a') v0 (fsucc r)) G')
      by (unfold instantiate; rewrite scopes_rename; reflexivity).
    eapply d_equality; [exact EG |].
    unfold instantiate; rewrite scopes_rename; exact HA. }
  replace (scopesF p a' G' r') with
    (instantiate (scopesF (fun i => fsucc (p i)) (fsucc a') (fsucc G') v0) r')
    by (unfold instantiate; rewrite scopes_rename; reflexivity).
  eapply d_equality; [exact ER |].
  unfold instantiate; rewrite scopes_rename; exact HG.
Qed.

Lemma node_compiled_rename {n m} (j a b c : Fin n) (h : Fin n -> Fin m) :
  embed_bounded (rename_formula h (BW.nodeF j a b c)) =
    nodeF (h j) (h a) (h b) (h c).
Proof. rewrite embed_rename; apply node_rename. Qed.

Lemma cases_scopes q n (p : Fin 14 -> Fin q) a G r (f : Fin q -> Fin n) R :
  derives Z.BZC n nil (impl (ruleF (BV.cases p a G r) f R)
    (scopesF (fun i => f (p i)) (f a) (f G) (f r))).
Proof.
  unfold ruleF, BV.cases; cbn [BC.rule_formula embed_bounded].
  rewrite embed_rename, scopes_literal, scopes_rename.
  apply d_impl; mget.
Qed.

Definition fieldsF {n} (p : Fin 14 -> Fin n) (a G r : Fin n) :=
  conj (member a (p DR.DG.oslot)) (conj (member G (p DR.DG.hslot))
    (conj (member r (p DR.DG.hslot)) (scopesF p a G r))).
Lemma fields_rename {n m} (p : Fin 14 -> Fin n) a G r (h : Fin n -> Fin m) :
  rename h (fieldsF p a G r) = fieldsF (fun i => h (p i)) (h a) (h G) (h r).
Proof. unfold fieldsF; cbn [rename]; rewrite scopes_rename; reflexivity. Qed.

Theorem step_fields n (p : Fin 14 -> Fin n) (j a G r R : Fin n) :
  derives Z.BZC n nil (impl (ruleF BV.rule (fin_match j p) R)
    (impl (nodeF j a G r) (fieldsF p a G r))).
Proof.
  apply d_impl, d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HR : derives T s C (ruleF BV.rule (fin_match j p) R)) by mget
  end.
  unfold ruleF, BV.rule in HR; cbn [BC.rule_formula embed_bounded] in HR.
  eapply d_exists_elim; [exact HR |].
  do 2 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite !node_rename, !fields_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HN : derives T s C (nodeF (up3 j) v2 v1 v0));
    [let E := fresh "E" in
       pose proof (node_compiled_rename (fsucc v2) v2 v1 v0
         (weak (weak (weak (fin_match j p))))) as E;
       cbn [weak fin_match eq_rect] in E; unfold up3; rewrite <- E; mnth 0 |];
    assert (HS : derives T s C (scopesF (fun i => up3 (p i)) v2 v1 v0));
    [eapply d_apply; [apply closed_in_context,
       (cases_scopes 18 _ (fun i => DR.up 4 i) v2 v1 v0
         (weak (weak (weak (fin_match j p)))) (up3 R)) |mnth 0] |];
    assert (HI : derives T s C (conj (equal v2 (up3 a))
      (conj (equal v1 (up3 G)) (equal v0 (up3 r)))))
  end.
  { eapply d_apply.
    - eapply d_apply.
      + eapply d_apply; [apply closed_in_context, node_injective |exact HN].
      + mget.
    - apply d_reflexivity. }
  unfold fieldsF; apply d_and.
  - eapply member_element_transport; [mproject HI |mnth 2].
  - apply d_and.
    + eapply member_element_transport; [mproject HI |mnth 1].
    + apply d_and.
      * eapply member_element_transport; [mproject HI |mnth 0].
      * eapply scopes_transport; [mproject HI |mproject HI |mproject HI |exact HS].
Qed.

Theorem step_scopes n (p : Fin 14 -> Fin n) (j a G r R : Fin n) :
  derives Z.BZC n nil (impl (ruleF BV.rule (fin_match j p) R)
    (impl (nodeF j a G r) (scopesF p a G r))).
Proof.
  apply d_impl, d_impl; eapply d_and_right, d_and_right, d_and_right.
  eapply d_apply; [eapply d_apply; [apply closed_in_context, step_fields |mget] |mget].
Qed.

Definition certificateF {n} (p : Fin 14 -> Fin n) D :=
  embed_bounded (BW.least_setF BV.rule p (p DR.DG.hslot) (p DR.DG.phslot) D).
Lemma certificate_rename {n m} (p : Fin 14 -> Fin n) D (h : Fin n -> Fin m) :
  rename h (certificateF p D) = certificateF (fun i => h (p i)) (h D).
Proof.
  unfold certificateF; rewrite !MM.certificate_shape, MM.bounded_least_rename; reflexivity.
Qed.

(** Literal instantiation: output valuation, context and scope, followed by
    the fourteen existing model parameters. *)
Definition validF {n} (p : Fin 14 -> Fin n) a G r :=
  embed_bounded (rename_formula (fin_match r (fin_match G (fin_match a p)))
    BV.validity_formula).
Lemma valid_rename {n m} (p : Fin 14 -> Fin n) a G r (h : Fin n -> Fin m) :
  rename h (validF p a G r) = validF (fun i => h (p i)) (h a) (h G) (h r).
Proof.
  unfold validF; rewrite !embed_rename, rename_comp.
  apply rename_ext; intro i;
    do 3 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma valid_shape {n} (p : Fin 14 -> Fin n) a G r :
  validF p a G r = ex (conj (member v0 (fsucc (p DR.DG.phslot)))
    (conj (certificateF (fun i => fsucc (p i)) v0)
      (nodeMemberF v0 (fsucc a) (fsucc G) (fsucc r)))).
Proof.
  unfold validF; rewrite embed_rename.
  lazymatch goal with |- _ = ?rhs =>
  change (rename (fin_match r (fin_match G (fin_match a p)))
    (ex (conj (member v0 (DR.up 4 DR.DG.phslot))
      (conj (certificateF (fun i => DR.up 4 i) v0)
        (nodeMemberF v0 (fsucc v2) v2 v1)))) = rhs)
  end.
  cbn [rename]; rewrite certificate_rename, node_member_rename; reflexivity.
Qed.

Theorem validity_fields n (p : Fin 14 -> Fin n) (a G r : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (validF p a G r) (fieldsF p a G r))).
Proof.
  rewrite valid_shape; apply d_impl, d_impl.
  eapply d_exists_elim; [mhead |].
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HN : derives T s C (nodeMemberF v0 (fsucc a) (fsucc G) (fsucc r))) by mhead
  end.
  eapply d_exists_elim; [exact HN |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !certificate_rename, !fields_rename.
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context,
      (step_fields _ (fun i => fsucc (fsucc (p i))) v0
        (fsucc (fsucc a)) (fsucc (fsucc G)) (fsucc (fsucc r)) v1) |].
    eapply d_and_right, advance_member.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, MM.certificate_fixed_point |mget].
      * mget.
    + mhead.
  - mhead.
Qed.

Theorem validity_scopes n (p : Fin 14 -> Fin n) (a G r : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (validF p a G r) (scopesF p a G r))).
Proof.
  apply d_impl, d_impl; eapply d_and_right, d_and_right, d_and_right.
  eapply d_apply; [eapply d_apply; [apply closed_in_context, validity_fields |mget] |mget].
Qed.

Lemma valid_literal : validF (fun i => DR.up 3 i) v2 v1 v0 =
  embed_bounded BV.validity_formula.
Proof.
  unfold validF; apply (f_equal (@embed_bounded 17)).
  transitivity (rename_formula (fun i => i) BV.validity_formula);
    [apply bounded_rename_ext; intro i;
      do 3 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); reflexivity
    |apply bounded_rename_id].
Qed.

Theorem original_validity_scopes :
  derives Z.BZC 17 nil
    (impl (Z.powerF (DR.up 3 DR.DG.phslot) (DR.up 3 DR.DG.hslot))
      (impl (embed_bounded BV.validity_formula)
        (embed_bounded (BV.scopesF (fun i => DR.up 3 i) v2 v1 v0)))).
Proof.
  rewrite scopes_literal, <- valid_literal; apply validity_scopes.
Qed.

Theorem original_validity_fields :
  derives Z.BZC 17 nil
    (impl (Z.powerF (DR.up 3 DR.DG.phslot) (DR.up 3 DR.DG.hslot))
      (impl (embed_bounded BV.validity_formula)
        (fieldsF (fun i => DR.up 3 i) v2 v1 v0))).
Proof. rewrite <- valid_literal; apply validity_fields. Qed.

Print Assumptions scopes_transport.
Print Assumptions step_fields.
Print Assumptions step_scopes.
Print Assumptions validity_fields.
Print Assumptions validity_scopes.
Print Assumptions original_validity_scopes.
Print Assumptions original_validity_fields.
End MaterialSemanticValidity.
