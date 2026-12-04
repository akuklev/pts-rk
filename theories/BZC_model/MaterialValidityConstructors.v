(** Internal constructor laws for the EXISTING semantic-validity formula.
    The original bounded guards and node bounds remain explicit. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas.
From PTSrkBZCModel Require Import MaterialSemanticValidity MaterialLogic
  MaterialPairs.

Module MaterialValidityConstructors.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).

Lemma rule_some_intro k n C b (q : BC.Rule (S k)) (f : Fin k -> Fin n) R x :
  derives Z.BZC n C (member x (f b)) ->
  derives Z.BZC n C (ruleF q (fin_match x f) R) ->
  derives Z.BZC n C (ruleF (BC.some b q) f R).
Proof.
  intros HB HQ.
  change (derives Z.BZC n C (ex (conj (member v0 (fsucc (f b)))
    (ruleF q (weak f) (fsucc R))))).
  apply (d_exists _ _ _ _ x).
  change (derives Z.BZC n C (conj (member x (f b))
    (instantiate (ruleF q (weak f) (fsucc R)) x))).
  rewrite rule_instantiate; apply d_and; assumption.
Qed.

Definition emptyFieldsF {n} (a G r : Fin n) :=
  conj (Z.emptyF a) (conj (Z.emptyF G) (Z.emptyF r)).
Lemma empty_fields_rename {n m} (a G r : Fin n) (h : Fin n -> Fin m) :
  rename h (emptyFieldsF a G r) = emptyFieldsF (h a) (h G) (h r).
Proof. reflexivity. Qed.

Theorem step_empty n (p : Fin 14 -> Fin n) (j a G r R : Fin n) :
  derives Z.BZC n nil (impl (fieldsF p a G r)
    (impl (emptyFieldsF a G r) (impl (nodeF j a G r)
      (ruleF BV.rule (fin_match j p) R)))).
Proof.
  apply d_impl, d_impl, d_impl.
  eapply rule_some_intro with (x := a); [mget |].
  eapply rule_some_intro with (x := G); [mget |].
  eapply rule_some_intro with (x := r); [mget |].
  apply d_and.
  - unfold ruleF; cbn [BC.rule_formula]; rewrite node_compiled_rename; mget.
  - unfold ruleF, BV.cases; cbn [BC.rule_formula embed_bounded]; apply d_and.
    + rewrite embed_rename, scopes_literal, scopes_rename; mget.
    + apply d_or_left.
      lazymatch goal with |- derives ?T ?s ?C _ =>
        change (derives T s C (emptyFieldsF a G r))
      end; mget.
Qed.

Lemma node_member_intro n C (R j a G r : Fin n) :
  derives Z.BZC n C (member j R) -> derives Z.BZC n C (nodeF j a G r) ->
  derives Z.BZC n C (nodeMemberF R a G r).
Proof.
  intros HJ HN.
  change (derives Z.BZC n C
    (ex (conj (member v0 (fsucc R)) (nodeF v0 (fsucc a) (fsucc G) (fsucc r))))).
  apply (d_exists _ _ _ _ j); unfold instantiate; cbn [rename]; rewrite node_rename.
  apply d_and; assumption.
Qed.

Lemma valid_intro n C (p : Fin 14 -> Fin n) (a G r D : Fin n) :
  derives Z.BZC n C (member D (p DR.DG.phslot)) ->
  derives Z.BZC n C (certificateF p D) ->
  derives Z.BZC n C (nodeMemberF D a G r) -> derives Z.BZC n C (validF p a G r).
Proof.
  intros HD HC HN; rewrite valid_shape.
  apply (d_exists _ _ _ _ D); unfold instantiate; cbn [rename];
    rewrite certificate_rename, node_member_rename.
  apply d_and; [exact HD |apply d_and; assumption].
Qed.

Theorem validity_empty n (p : Fin 14 -> Fin n) (a G r : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (fieldsF p a G r) (impl (emptyFieldsF a G r)
      (impl (nodeMemberF (p DR.DG.hslot) a G r) (validF p a G r))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl.
  eapply d_exists_elim.
  - eapply d_apply; [apply closed_in_context,
      (MM.certificate_exists 14 n BV.rule p (p DR.DG.hslot) (p DR.DG.phslot)) |mget].
  - cbn [List.map]; unfold shift; rewrite !valid_rename, !fields_rename,
      !empty_fields_rename, !node_member_rename.
    fold (certificateF (fun i => fsucc (p i)) v0).
    lazymatch goal with |- derives ?T ?s ?C _ =>
      assert (HN : derives T s C
        (nodeMemberF (fsucc (p DR.DG.hslot)) (fsucc a) (fsucc G) (fsucc r))) by mget
    end.
    eapply d_exists_elim; [exact HN |].
    cbn [List.map]; unfold shift; cbn [rename];
      rewrite !valid_rename, !fields_rename, !empty_fields_rename,
        !certificate_rename, !advance_rename.
    eapply valid_intro with (D := v1); [mnth 1 |mnth 1 |].
    eapply node_member_intro with (j := v0); [|mhead].
    eapply advance_intro; [mget |mhead |].
    eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, step_empty |mget].
      * mget.
    + mhead.
Qed.

Definition judgmentF {n} (p : Fin 14 -> Fin n) j :=
  embed_bounded (BV.DI.judgmentF p j).
Lemma judgment_rename {n m} (p : Fin 14 -> Fin n) j (h : Fin n -> Fin m) :
  rename h (judgmentF p j) = judgmentF (fun i => h (p i)) (h j).
Proof.
  unfold judgmentF, BV.DI.judgmentF; rewrite !embed_rename, rename_comp.
  apply rename_ext; intro i; dependent elimination i; reflexivity.
Qed.
Definition denotationF {n} (p : Fin 14 -> Fin n) a G r t v :=
  embed_bounded (BV.DI.denotationF p a G r t v).
Lemma denotation_rename {n m} (p : Fin 14 -> Fin n) a G r t v (h : Fin n -> Fin m) :
  rename h (denotationF p a G r t v) =
  denotationF (fun i => h (p i)) (h a) (h G) (h r) (h t) (h v).
Proof.
  unfold denotationF, BV.DI.denotationF; cbn [embed_bounded].
  fold (judgmentF (fun i => fsucc (p i)) v0).
  fold (judgmentF (fun i => fsucc (h (p i))) v0).
  cbn [rename]; rewrite judgment_rename; reflexivity.
Qed.
Definition decodedMemberF {n} (p : Fin 14 -> Fin n) a x :=
  embed_bounded (BV.DI.decodedMemberF p a x).
Lemma decoded_member_rename {n m} (p : Fin 14 -> Fin n) a x (h : Fin n -> Fin m) :
  rename h (decodedMemberF p a x) = decodedMemberF (fun i => h (p i)) (h a) (h x).
Proof. unfold decodedMemberF, BV.DI.decodedMemberF; cbn [embed_bounded rename]; reflexivity. Qed.

Definition extensionDataF {n} (p : Fin 14 -> Fin n) (a G r b D A s x c : Fin n) :=
  conj (singletonF a b) (conj (Z.ordered_pairF G D A)
    (conj (Z.ordered_pairF r x s)
      (conj (denotationF p b D s A c) (decodedMemberF p c x)))).
Lemma extension_literal {n} (p : Fin 14 -> Fin n) a G r b D A s x c :
  embed_bounded (Bounded.conj (Bounded.singletonF a b)
    (Bounded.conj (Bounded.coupleF G D A) (Bounded.conj (Bounded.coupleF r x s)
      (Bounded.conj (BV.DI.denotationF p b D s A c) (BV.DI.decodedMemberF p c x))))) =
  extensionDataF p a G r b D A s x c.
Proof. reflexivity. Qed.
Lemma extension_data_rename {n m} (p : Fin 14 -> Fin n) a G r b D A s x c
    (h : Fin n -> Fin m) :
  rename h (extensionDataF p a G r b D A s x c) =
  extensionDataF (fun i => h (p i)) (h a) (h G) (h r) (h b) (h D) (h A) (h s) (h x) (h c).
Proof.
  unfold extensionDataF; cbn [rename]; rewrite !couple_rename, denotation_rename, decoded_member_rename.
  reflexivity.
Qed.
Definition extraBoundsF {n} (p : Fin 14 -> Fin n) (A x c : Fin n) :=
  conj (member A (p DR.DG.hslot))
    (conj (member x (p DR.DG.hslot)) (member c (p DR.DG.oslot))).
Lemma extra_bounds_rename {n m} (p : Fin 14 -> Fin n) A x c (h : Fin n -> Fin m) :
  rename h (extraBoundsF p A x c) = extraBoundsF (fun i => h (p i)) (h A) (h x) (h c).
Proof. reflexivity. Qed.

Print Assumptions step_empty.
Theorem step_extension n (p : Fin 14 -> Fin n)
    (j a G r b D A s x c k R : Fin n) :
  derives Z.BZC n nil (impl (fieldsF p a G r)
    (impl (fieldsF p b D s) (impl (extraBoundsF p A x c)
    (impl (extensionDataF p a G r b D A s x c)
    (impl (nodeF j a G r) (impl (member k (p DR.DG.hslot))
    (impl (member k R) (impl (nodeF k b D s)
      (ruleF BV.rule (fin_match j p) R))))))))).
Proof.
  do 8 apply d_impl.
  eapply rule_some_intro with (x := a); [mget |].
  eapply rule_some_intro with (x := G); [mget |].
  eapply rule_some_intro with (x := r); [mget |].
  apply d_and.
  - unfold ruleF; cbn [BC.rule_formula]; rewrite node_compiled_rename; mget.
  - unfold BV.cases; apply d_and.
    + unfold ruleF; cbn [BC.rule_formula];
        rewrite embed_rename, scopes_literal, scopes_rename; mget.
    + apply d_or_right.
      eapply rule_some_intro with (x := b); [mget |].
      eapply rule_some_intro with (x := D); [mget |].
      eapply rule_some_intro with (x := A); [mget |].
      eapply rule_some_intro with (x := s); [mget |].
      eapply rule_some_intro with (x := x); [mget |].
      eapply rule_some_intro with (x := c); [mget |].
      apply d_and.
      * unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
        rewrite extension_literal, extension_data_rename; mget.
      * eapply rule_some_intro with (x := k); [mget |].
        apply d_and.
        -- unfold ruleF; cbn [BC.rule_formula]; rewrite node_compiled_rename; mget.
        -- mget.
Qed.
Print Assumptions step_extension.
Lemma valid_witness n C (p : Fin 14 -> Fin n) a G r :
  derives Z.BZC n C (validF p a G r) ->
  derives Z.BZC n C (ex (conj (member v0 (fsucc (p DR.DG.phslot)))
    (conj (certificateF (fun i => fsucc (p i)) v0)
      (nodeMemberF v0 (fsucc a) (fsucc G) (fsucc r))))).
Proof. intro HV; rewrite <- valid_shape; exact HV. Qed.

Theorem validity_extension n (p : Fin 14 -> Fin n) (a G r b D A s x c : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (fieldsF p a G r) (impl (nodeMemberF (p DR.DG.hslot) a G r)
    (impl (validF p b D s) (impl (extraBoundsF p A x c)
    (impl (extensionDataF p a G r b D A s x c) (validF p a G r))))))).
Proof.
  do 6 apply d_impl.
  eapply cut with (p := fieldsF p b D s).
  { eapply d_apply; [eapply d_apply; [apply closed_in_context, validity_fields |mget] |mget]. }
  lazymatch goal with |- derives ?T ?q ?C _ =>
    assert (HV : derives T q C (validF p b D s)) by mget
  end.
  eapply d_exists_elim; [eapply valid_witness; exact HV |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !fields_rename, !node_member_rename, !valid_rename,
      !extra_bounds_rename, !extension_data_rename.
  lazymatch goal with |- derives ?T ?q ?C _ =>
    assert (HN : derives T q C (nodeMemberF v0 (fsucc b) (fsucc D) (fsucc s))) by mhead
  end.
  eapply d_exists_elim; [exact HN |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !fields_rename, !node_member_rename, !valid_rename,
      !extra_bounds_rename, !extension_data_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?q ?C _ =>
    assert (HC : derives T q C (nodeMemberF (fsucc (fsucc (p DR.DG.hslot)))
      (fsucc (fsucc a)) (fsucc (fsucc G)) (fsucc (fsucc r)))) by mget
  end.
  eapply d_exists_elim; [exact HC |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !fields_rename, !node_member_rename, !valid_rename,
      !extra_bounds_rename, !extension_data_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?q ?C _ =>
    assert (HF : derives T q C (advanceF BV.rule
      (fun i => fsucc (fsucc (fsucc (p i))))
      (fsucc (fsucc (fsucc (p DR.DG.hslot)))) v2 v2))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MM.certificate_fixed_point |mget] |mnth 2]. }
  eapply valid_intro with (D := v2); [mnth 2 |mnth 2 |].
  eapply node_member_intro with (j := v0); [|mhead].
  eapply advance_intro; [exact HF |mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (step_extension _ (fun i => DR.up 3 (p i))
        v0 (DR.up 3 a) (DR.up 3 G) (DR.up 3 r) (DR.up 3 b) (DR.up 3 D)
        (DR.up 3 A) (DR.up 3 s) (DR.up 3 x) (DR.up 3 c) v1 v2)
      |mget] |mget] |mget] |mget] |mhead] |] |mnth 1] |mnth 1].
  eapply d_and_left, advance_member; [exact HF |mnth 1].
Qed.
Print Assumptions validity_extension.
Print Assumptions validity_empty.
End MaterialValidityConstructors.
