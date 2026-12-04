(** Internal leaf constructors for the ORIGINAL bounded denotation relation.
    The least relation is constructed, not supplied. No native soundness,
    native agreement, or selection theorem is used in these deductions. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialValidityConstructors
  MaterialSemanticValidity MaterialLogic MaterialPairs MaterialModelClosure
  MaterialClosure BoundedDenotationRules DenotationCoding MaterialTypingBounds
  MaterialTypingScopes MaterialValuationScoping MaterialTuples.

Module MaterialDenotationConstructors.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MC.
Module DC := DenotationCoding.DenotationCoding.
Module TS := MaterialTypingScopes.MaterialTypingScopes.
Module TB := MaterialTypingBounds.MaterialTypingBounds.
Module MT := MaterialTuples.MaterialTuples.
Import MaterialValuationScoping.MaterialValuationScoping (model_parameters).
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).

Definition denotationNodeF {n} (H j a G r t v : Fin n) :=
  embed_bounded (DR.nodeF H j a G r t v).
Lemma denotation_node_rename {n m} (H j a G r t v : Fin n)
    (h : Fin n -> Fin m) :
  rename h (denotationNodeF H j a G r t v) =
  denotationNodeF (h H) (h j) (h a) (h G) (h r) (h t) (h v).
Proof.
  unfold denotationNodeF, DR.nodeF;
    cbn [DC.tuple_formula embed_bounded rename]; reflexivity.
Qed.
Definition denotationCertificateF {n} (p : Fin 14 -> Fin n) R :=
  embed_bounded (BW.least_setF DR.rule p (p DR.DG.hslot) (p DR.DG.phslot) R).
Lemma denotation_certificate_rename {n m} (p : Fin 14 -> Fin n) R
    (h : Fin n -> Fin m) :
  rename h (denotationCertificateF p R) =
  denotationCertificateF (fun i => h (p i)) (h R).
Proof.
  unfold denotationCertificateF; rewrite !MM.certificate_shape,
    MM.bounded_least_rename; reflexivity.
Qed.
Lemma judgment_shape {n} (p : Fin 14 -> Fin n) j :
  judgmentF p j = ex (conj (member v0 (fsucc (p DR.DG.phslot)))
    (conj (denotationCertificateF (fun i => fsucc (p i)) v0)
      (member (fsucc j) v0))).
Proof.
  unfold judgmentF, BV.DI.judgmentF; rewrite embed_rename.
  lazymatch goal with |- _ = ?rhs =>
    change (rename (fin_match j p)
      (ex (conj (member v0 (DR.up 2 DR.DG.phslot))
        (conj (denotationCertificateF (fun i => DR.up 2 i) v0)
          (member v1 v0)))) = rhs)
  end.
  cbn [rename]; rewrite denotation_certificate_rename; reflexivity.
Qed.
Lemma denotation_shape {n} (p : Fin 14 -> Fin n) a G r t v :
  denotationF p a G r t v =
  ex (conj (member v0 (fsucc (p DR.DG.hslot)))
    (conj (denotationNodeF (fsucc (p DR.DG.hslot)) v0 (fsucc a)
      (fsucc G) (fsucc r) (fsucc t) (fsucc v))
      (judgmentF (fun i => fsucc (p i)) v0))).
Proof. reflexivity. Qed.

Definition inputBoundsF {n} (p : Fin 14 -> Fin n) a G r t v :=
  conj (member a (p DR.DG.oslot)) (conj (member G (p DR.DG.hslot))
    (conj (member r (p DR.DG.hslot)) (conj (member t (p DR.DG.hslot))
      (member v (p DR.DG.hslot))))).
Definition inputScopesF {n} (p : Fin 14 -> Fin n) a G r t :=
  embed_bounded (DR.scopesF p a G r t).
Definition leafF {n} (p : Fin 14 -> Fin n) r t v :=
  disj (embed_bounded (DR.sortF p t v))
    (embed_bounded (DR.variableF p r t v)).
Lemma input_bounds_rename {n m} (p : Fin 14 -> Fin n) a G r t v
    (h : Fin n -> Fin m) :
  rename h (inputBoundsF p a G r t v) =
  inputBoundsF (fun i => h (p i)) (h a) (h G) (h r) (h t) (h v).
Proof. reflexivity. Qed.
Lemma input_scopes_rename {n m} (p : Fin 14 -> Fin n) a G r t
    (h : Fin n -> Fin m) :
  rename h (inputScopesF p a G r t) =
  inputScopesF (fun i => h (p i)) (h a) (h G) (h r) (h t).
Proof.
  lazymatch goal with |- _ = ?rhs =>
    change (rename h (conj (scopedF DR.SC.context_formula p a G)
      (conj (scopedF DR.SC.valuation_formula p a r)
        (scopedF DR.SC.term_formula p a t))) = rhs)
  end.
  cbn [rename]; rewrite !scoped_rename; reflexivity.
Qed.
Lemma leaf_rename {n m} (p : Fin 14 -> Fin n) r t v
    (h : Fin n -> Fin m) :
  rename h (leafF p r t v) =
  leafF (fun i => h (p i)) (h r) (h t) (h v).
Proof.
  unfold leafF, DR.sortF, DR.variableF; rewrite !embed_rename.
  cbn [rename]; rewrite !rename_comp; reflexivity.
Qed.

Theorem step_leaf n (p : Fin 14 -> Fin n) j a G r t v R :
  derives Z.BZC n nil (impl (inputBoundsF p a G r t v)
    (impl (inputScopesF p a G r t) (impl (leafF p r t v)
      (impl (denotationNodeF (p DR.DG.hslot) j a G r t v)
        (ruleF DR.rule (fin_match j p) R))))).
Proof.
  do 4 apply d_impl.
  eapply rule_some_intro with (x := a); [mget |].
  eapply rule_some_intro with (x := G); [mget |].
  eapply rule_some_intro with (x := r); [mget |].
  eapply rule_some_intro with (x := t); [mget |].
  eapply rule_some_intro with (x := v); [mget |].
  apply d_and.
  - unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
    lazymatch goal with |- derives ?Th ?s ?C _ =>
    change (derives Th s C
      (rename (fin_match v (fin_match t (fin_match r (fin_match G
        (fin_match a (fin_match j p))))))
        (denotationNodeF (DR.up 6 DR.DG.hslot) (DR.up 5 v0)
          (DR.up 4 v0) (DR.up 3 v0) (DR.up 2 v0) v1 v0)))
    end.
    rewrite denotation_node_rename; mhead.
  - unfold ruleF, DR.cases; cbn [BC.rule_formula embed_bounded];
      rewrite !embed_rename; cbn [rename].
    lazymatch goal with |- derives ?Th ?s ?C (conj _ ?rhs) =>
    change (derives Th s C (conj
      (rename (fin_match v (fin_match t (fin_match r (fin_match G
        (fin_match a (fin_match j p))))))
        (inputScopesF (fun i => DR.up 6 i) (DR.up 4 v0) (DR.up 3 v0)
          (DR.up 2 v0) v1)) rhs))
    end.
    rewrite input_scopes_rename; apply d_and; [mget |].
    eapply d_or_elim with (p := embed_bounded (DR.sortF p t v))
      (q := embed_bounded (DR.variableF p r t v)); [mget | |].
    + apply d_or_left; mhead.
    + apply d_or_right, d_or_left; mhead.
Qed.

Lemma denotation_intro n C (p : Fin 14 -> Fin n) j a G r t v R :
  derives Z.BZC n C (member j (p DR.DG.hslot)) ->
  derives Z.BZC n C (denotationNodeF (p DR.DG.hslot) j a G r t v) ->
  derives Z.BZC n C (member R (p DR.DG.phslot)) ->
  derives Z.BZC n C (denotationCertificateF p R) ->
  derives Z.BZC n C (member j R) ->
  derives Z.BZC n C (denotationF p a G r t v).
Proof.
  intros HJ HN HR HC HM; rewrite denotation_shape.
  apply (d_exists _ _ _ _ j); unfold instantiate; cbn [rename];
    rewrite denotation_node_rename, judgment_rename.
  apply d_and; [exact HJ |apply d_and; [exact HN |]].
  rewrite judgment_shape; apply (d_exists _ _ _ _ R).
  unfold instantiate; cbn [rename]; rewrite denotation_certificate_rename.
  apply d_and; [exact HR |apply d_and; assumption].
Qed.

(** Internal base cases of denotation totality. Node and semantic-data
    bounds remain explicit until the material hierarchy bridge is proved. *)
Theorem denotation_leaf n (p : Fin 14 -> Fin n) j a G r t v :
  derives Z.BZC n nil
    (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
      (impl (inputBoundsF p a G r t v)
        (impl (inputScopesF p a G r t) (impl (leafF p r t v)
          (impl (member j (p DR.DG.hslot))
            (impl (denotationNodeF (p DR.DG.hslot) j a G r t v)
              (denotationF p a G r t v))))))).
Proof.
  do 6 apply d_impl.
  eapply d_exists_elim.
  - eapply d_apply; [apply closed_in_context,
      (MM.certificate_exists 14 n DR.rule p (p DR.DG.hslot) (p DR.DG.phslot)) |mget].
  - cbn [List.map]; unfold shift; rewrite !denotation_rename,
      !denotation_node_rename, !input_bounds_rename, !input_scopes_rename,
      !leaf_rename.
    fold (denotationCertificateF (fun i => fsucc (p i)) v0).
    eapply denotation_intro with (R := v0) (j := fsucc j);
      [mget |mget |mhead |mhead |].
    eapply advance_intro; [mhead |mget |].
    eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, step_leaf |mget] |mget] |mget] |mget].
Qed.

Print Assumptions step_leaf.
Print Assumptions denotation_intro.
Print Assumptions denotation_leaf.

Theorem typed_valid_inputs n (p : Fin 14 -> Fin n) a G r t T v :
  derives Z.BZC n nil
    (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
      (impl (TS.typingF (model_parameters p) a G t T)
        (impl (validF p a G r) (impl (member v (p DR.DG.hslot))
          (conj (inputBoundsF p a G r t v) (inputScopesF p a G r t)))))).
Proof.
  do 4 apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HV : derives Th s C (fieldsF p a G r));
    [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, validity_fields |mget] |mget] |];
    assert (HT : derives Th s C (TB.typingBoundsF (model_parameters p) a G t T));
    [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, TB.typing_input_bounds |mget] |mget] |];
    assert (HS : derives Th s C (scopedF DR.SC.term_formula p a t));
    [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (TS.typed_declaration_scope _ p a G t T)
      |mget] |mget] |]
  end.
  apply d_and.
  - unfold inputBoundsF; repeat apply d_and;
      first [mproject HV |mproject HT |mget].
  - change (derives Z.BZC n
      (member v (p DR.DG.hslot) :: validF p a G r ::
        TS.typingF (model_parameters p) a G t T ::
          Z.powerF (p DR.DG.phslot) (p DR.DG.hslot) :: nil)
      (conj (scopedF DR.SC.context_formula p a G)
        (conj (scopedF DR.SC.valuation_formula p a r)
          (scopedF DR.SC.term_formula p a t)))).
    repeat apply d_and; first [mproject HV |exact HS].
Qed.

(** Neither scope nor syntax/context/valuation bounds are premises here:
    they follow from the literal original typing and validity formulas. *)
Theorem typed_valid_leaf n (p : Fin 14 -> Fin n) j a G r t T v :
  derives Z.BZC n nil
    (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
      (impl (TS.typingF (model_parameters p) a G t T)
        (impl (validF p a G r) (impl (member v (p DR.DG.hslot))
          (impl (leafF p r t v) (impl (member j (p DR.DG.hslot))
            (impl (denotationNodeF (p DR.DG.hslot) j a G r t v)
              (denotationF p a G r t v)))))))).
Proof.
  do 7 apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HI : derives Th s C
      (conj (inputBoundsF p a G r t v) (inputScopesF p a G r t)))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (typed_valid_inputs _ p a G r t T v)
      |mget] |mget] |mget] |mget]. }
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (denotation_leaf _ p j a G r t v)
      |mget] |mproject HI] |mproject HI] |mget] |mget] |mget].
Qed.

Print Assumptions typed_valid_inputs.
Print Assumptions typed_valid_leaf.

Lemma typing_model_rename {n m} (p : Fin 14 -> Fin n) a G t T
    (h : Fin n -> Fin m) :
  rename h (TS.typingF (model_parameters p) a G t T) =
  TS.typingF (model_parameters (fun i => h (p i))) (h a) (h G) (h t) (h T).
Proof.
  rewrite TS.typing_rename; unfold TS.typingF; apply rename_ext; intro i.
  do 9 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.

Theorem denotation_node_exists n (p : Fin 14 -> Fin n) a G r t v :
  derives Z.BZC n nil (impl (MT.emptyMemberF (p DR.DG.hslot))
    (impl (MT.pairClosedF (p DR.DG.hslot))
      (impl (Z.subsetF (p DR.DG.oslot) (p DR.DG.hslot))
        (impl (inputBoundsF p a G r t v)
          (ex (conj (member v0 (fsucc (p DR.DG.hslot)))
            (denotationNodeF (fsucc (p DR.DG.hslot)) v0 (fsucc a)
              (fsucc G) (fsucc r) (fsucc t) (fsucc v)))))))).
Proof.
  do 4 apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    change (derives Th s C
      (MT.boundedTupleF (a :: G :: r :: t :: v :: nil) (fun i => i) (p DR.DG.hslot)))
  end.
  eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, MT.bounded_tuple_exists |mget] |mget] |].
  cbn [MT.tupleInputsF]; repeat apply d_and.
  - eapply subset_member; mget.
  - mget.
  - mget.
  - mget.
  - mget.
  - apply d_reflexivity.
Qed.

(** The original judgment node is now constructed. The remaining bounds
    concern the supplied envelope, not an assumed denotation relation. *)
Theorem typed_valid_leaf_from_closure n (p : Fin 14 -> Fin n) a G r t T v :
  derives Z.BZC n nil
    (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
      (impl (MT.emptyMemberF (p DR.DG.hslot))
        (impl (MT.pairClosedF (p DR.DG.hslot))
          (impl (Z.subsetF (p DR.DG.oslot) (p DR.DG.hslot))
            (impl (TS.typingF (model_parameters p) a G t T)
              (impl (validF p a G r) (impl (member v (p DR.DG.hslot))
                (impl (leafF p r t v) (denotationF p a G r t v))))))))).
Proof.
  do 8 apply d_impl.
  eapply d_exists_elim.
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (denotation_node_exists _ p a G r t v)
      |mget] |mget] |mget] |].
    eapply d_and_left.
    eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (typed_valid_inputs _ p a G r t T v)
      |mget] |mget] |mget] |mget].
  - cbn [List.map]; unfold shift; rewrite denotation_rename,
      typing_model_rename, valid_rename, leaf_rename.
    eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (typed_valid_leaf _ (fun i => fsucc (p i))
          v0 (fsucc a) (fsucc G) (fsucc r) (fsucc t) (fsucc T) (fsucc v))
        |mnth 8] |mnth 4] |mnth 3] |mnth 2] |mnth 1] |mhead] |mhead].
Qed.

Print Assumptions denotation_node_exists.
Print Assumptions typed_valid_leaf_from_closure.
End MaterialDenotationConstructors.
