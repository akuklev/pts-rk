(** Internal scoping consequences of the ORIGINAL bounded typing certificate.
    No native syntax reconstruction or typing agreement is used. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialContextScoping MaterialValuationScoping
  MaterialSemanticValidity MaterialValidityConstructors MaterialLogic MaterialPairs
  MaterialNodes MaterialClosure MaterialModelClosure BoundedTyping
  BoundedTypingRules BoundedSubstitution.

Module MaterialTypingScopes.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import MaterialValuationScoping.MaterialValuationScoping.
Import MaterialContextScoping.MaterialContextScoping.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Module BT := BoundedTyping.BoundedTyping.
Module TR := BoundedTypingRules.BoundedTypingRules.
Module SU := BoundedSubstitution.BoundedSubstitution.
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

Definition quadF {n} (j a b c d : Fin n) := embed_bounded (SU.quadF j a b c d).
Lemma quad_rename {n m} (j a b c d : Fin n) (h : Fin n -> Fin m) :
  rename h (quadF j a b c d) = quadF (h j) (h a) (h b) (h c) (h d).
Proof. unfold quadF, SU.quadF, BW.nodeF; cbn [embed_bounded rename]; reflexivity. Qed.

Theorem quad_injective n (j j' a a' b b' c c' d d' : Fin n) :
  derives Z.BZC n nil (impl (quadF j a b c d) (impl (quadF j' a' b' c' d')
    (impl (equal j j') (conj (equal a a') (conj (equal b b')
      (conj (equal c c') (equal d d'))))))).
Proof.
  do 3 apply d_impl.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HQ : derives T s C (quadF j a b c d)) by mnth 2
  end.
  eapply d_exists_elim; [exact HQ |].
  eapply d_exists_elim; [mhead |].
  cbn [List.map]; unfold shift; rewrite !quad_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HQ' : derives T s C (quadF (DR.up 2 j') (DR.up 2 a')
      (DR.up 2 b') (DR.up 2 c') (DR.up 2 d'))) by mget
  end.
  eapply d_exists_elim; [exact HQ' |].
  eapply d_exists_elim; [mhead |].
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (EN : derives T s C (conj (equal v2 v0)
      (conj (equal (DR.up 4 c) (DR.up 4 c'))
        (equal (DR.up 4 d) (DR.up 4 d')))))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MN.node_injective |mnth 2] |mhead] |mget]. }
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (EP : derives T s C (conj (equal (DR.up 4 a) (DR.up 4 a'))
      (equal (DR.up 4 b) (DR.up 4 b'))))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, ordered_pair_injective |mnth 2] |mhead] |mproject EN]. }
  apply d_and; [mproject EP |apply d_and; [mproject EP |mproject EN]].
Qed.
Print Assumptions quad_injective.

Definition typingNodeF {n} (j k a G t T : Fin n) :=
  embed_bounded (TR.nodeF j k a G t T).
Definition typingNodeMemberF {n} (R k a G t T : Fin n) :=
  embed_bounded (TR.node_memberF R k a G t T).
Lemma typing_node_rename {n m} (j k a G t T : Fin n) (h : Fin n -> Fin m) :
  rename h (typingNodeF j k a G t T) =
    typingNodeF (h j) (h k) (h a) (h G) (h t) (h T).
Proof.
  unfold typingNodeF, TR.nodeF; cbn [embed_bounded rename]; reflexivity.
Qed.
Lemma typing_node_member_rename {n m} (R k a G t T : Fin n) (h : Fin n -> Fin m) :
  rename h (typingNodeMemberF R k a G t T) =
    typingNodeMemberF (h R) (h k) (h a) (h G) (h t) (h T).
Proof.
  unfold typingNodeMemberF, TR.node_memberF; cbn [embed_bounded rename]; reflexivity.
Qed.

Theorem typing_node_injective n (j j' k k' a a' G G' t t' T T' : Fin n) :
  derives Z.BZC n nil (impl (typingNodeF j k a G t T)
    (impl (typingNodeF j' k' a' G' t' T') (impl (equal j j')
      (conj (equal k k') (conj (equal a a') (conj (equal G G')
        (conj (equal t t') (equal T T')))))))).
Proof.
  do 3 apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HN : derives Th s C (typingNodeF j k a G t T)) by mnth 2
  end.
  eapply d_exists_elim; [exact HN |].
  do 2 (eapply d_exists_elim; [mhead |]).
  cbn [List.map]; unfold shift; rewrite !typing_node_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HN' : derives Th s C (typingNodeF (DR.up 3 j') (DR.up 3 k')
      (DR.up 3 a') (DR.up 3 G') (DR.up 3 t') (DR.up 3 T'))) by mget
  end.
  eapply d_exists_elim; [exact HN' |].
  do 2 (eapply d_exists_elim; [mhead |]).
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (EP : derives Th s C (conj (equal (DR.up 6 k) (DR.up 6 k'))
      (equal v3 v0)))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, ordered_pair_injective |mnth 3] |mhead] |mget]. }
  apply d_and; [mproject EP |].
  eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, quad_injective |mnth 3] |mhead] |mproject EP].
Qed.
Print Assumptions typing_node_injective.

Definition scopeAtomF {n} q (f : Fin 5 -> Fin n) a t :=
  rename (fin_match t (fin_match a f)) (embed_bounded q).
Lemma scope_atom_rename {n m} q (f : Fin 5 -> Fin n) a t (h : Fin n -> Fin m) :
  rename h (scopeAtomF q f a t) =
    scopeAtomF q (fun i => h (f i)) (h a) (h t).
Proof.
  unfold scopeAtomF; rewrite rename_comp; apply rename_ext; intro i;
    do 2 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma scope_atom_transport n C q (f : Fin 5 -> Fin n) a a' t t' :
  derives Z.BZC n C (equal a a') -> derives Z.BZC n C (equal t t') ->
  derives Z.BZC n C (scopeAtomF q f a t) ->
  derives Z.BZC n C (scopeAtomF q f a' t').
Proof.
  intros EA ET HS.
  assert (HA : derives Z.BZC n C (scopeAtomF q f a' t)).
  { replace (scopeAtomF q f a' t) with
      (instantiate (scopeAtomF q (fun i => fsucc (f i)) v0 (fsucc t)) a')
      by (unfold instantiate; rewrite scope_atom_rename; reflexivity).
    eapply d_equality; [exact EA |].
    unfold instantiate; rewrite scope_atom_rename; exact HS. }
  replace (scopeAtomF q f a' t') with
    (instantiate (scopeAtomF q (fun i => fsucc (f i)) (fsucc a') v0) t')
    by (unfold instantiate; rewrite scope_atom_rename; reflexivity).
  eapply d_equality; [exact ET |].
  unfold instantiate; rewrite scope_atom_rename; exact HA.
Qed.
Definition typingScopesF {n} (f : Fin 5 -> Fin n) a G t T :=
  conj (scopeAtomF SC.context_formula f a G)
    (conj (scopeAtomF SC.term_formula f a t) (scopeAtomF SC.term_formula f a T)).
Lemma typing_scopes_rename {n m} (f : Fin 5 -> Fin n) a G t T (h : Fin n -> Fin m) :
  rename h (typingScopesF f a G t T) =
    typingScopesF (fun i => h (f i)) (h a) (h G) (h t) (h T).
Proof. unfold typingScopesF; cbn [rename]; rewrite !scope_atom_rename; reflexivity. Qed.
Lemma typing_scopes_transport n C (f : Fin 5 -> Fin n) a a' G G' t t' T T' :
  derives Z.BZC n C (equal a a') -> derives Z.BZC n C (equal G G') ->
  derives Z.BZC n C (equal t t') -> derives Z.BZC n C (equal T T') ->
  derives Z.BZC n C (typingScopesF f a G t T) ->
  derives Z.BZC n C (typingScopesF f a' G' t' T').
Proof.
  intros EA EG Et ET HS; unfold typingScopesF in *.
  apply d_and; [eapply scope_atom_transport; [exact EA |exact EG |mproject HS] |].
  apply d_and; eapply scope_atom_transport;
    [exact EA |exact Et |mproject HS |exact EA |exact ET |mproject HS].
Qed.

Lemma typing_guard_literal {n} (f : Fin 10 -> Fin n) :
  embed_bounded (rename_formula f BT.scope_guard) =
    typingScopesF (fun i => f (DR.up 5 i)) (f v3) (f v2) (f v1) (f v0).
Proof.
  rewrite embed_rename; unfold BT.scope_guard, TR.scopedF;
    cbn [embed_bounded rename]; rewrite !embed_rename, !rename_comp.
  unfold typingScopesF, scopeAtomF.
  apply (f_equal2 (@conj n)); [|apply (f_equal2 (@conj n))];
    apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.
Lemma typing_cases_scopes n (f : Fin 10 -> Fin n) R :
  derives Z.BZC n nil (impl (ruleF BT.typing_cases f R)
    (typingScopesF (fun i => f (DR.up 5 i)) (f v3) (f v2) (f v1) (f v0))).
Proof.
  apply d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HG : derives Th s C (embed_bounded (rename_formula f BT.scope_guard)))
  end.
  { eapply d_and_left; mhead. }
  rewrite typing_guard_literal in HG; exact HG.
Qed.

Lemma rule_some_witness {k n C b} {q : BC.Rule (S k)} {f : Fin k -> Fin n} {R} :
  derives Z.BZC n C (ruleF (BC.some b q) f R) ->
  derives Z.BZC n C (ex (conj (member v0 (fsucc (f b)))
    (ruleF q (weak f) (fsucc R)))).
Proof. exact (fun H => H). Qed.

Theorem typing_step_scopes n (f : Fin 5 -> Fin n) j k a G t T R :
  derives Z.BZC n nil (impl (ruleF BT.typing_rule (fin_match j f) R)
    (impl (typingNodeF j k a G t T) (typingScopesF f a G t T))).
Proof.
  apply d_impl, d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HR : derives Th s C (ruleF BT.typing_rule (fin_match j f) R)) by mnth 1
  end.
  eapply d_exists_elim; [exact (rule_some_witness HR) |].
  do 4 (eapply d_exists_elim; [eapply rule_some_witness; mhead |]).
  cbn [List.map]; unfold shift; rewrite !typing_node_rename, !typing_scopes_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HN : derives Th s C (typingNodeF (DR.up 5 j) v4 v3 v2 v1 v0));
    [mhead |];
    assert (HS : derives Th s C (typingScopesF (fun i => DR.up 5 (f i)) v3 v2 v1 v0));
    [eapply d_apply; [apply closed_in_context,
      (typing_cases_scopes _
        (fin_match v0 (fin_match v1 (fin_match v2 (fin_match v3
          (fin_match v4 (fun i => DR.up 5 (f i))))))) (DR.up 5 R)) |mhead] |];
    assert (HI : derives Th s C (conj (equal v4 (DR.up 5 k))
      (conj (equal v3 (DR.up 5 a)) (conj (equal v2 (DR.up 5 G))
        (conj (equal v1 (DR.up 5 t)) (equal v0 (DR.up 5 T)))))))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, typing_node_injective |exact HN] |mnth 5] |apply d_reflexivity]. }
  eapply typing_scopes_transport;
    [mproject HI |mproject HI |mproject HI |mproject HI |exact HS].
Qed.
Print Assumptions typing_step_scopes.

Definition typingCertificateF {n} (f : Fin 5 -> Fin n) R :=
  embed_bounded (BW.least_setF BT.typing_rule f (f v0) (f v3) R).
Lemma typing_certificate_rename {n m} (f : Fin 5 -> Fin n) R (h : Fin n -> Fin m) :
  rename h (typingCertificateF f R) = typingCertificateF (fun i => h (f i)) (h R).
Proof.
  unfold typingCertificateF; rewrite !MM.certificate_shape, MM.bounded_least_rename;
    reflexivity.
Qed.
Lemma typing_certificate_parameters {n} (f g : Fin 5 -> Fin n) R :
  (forall i, f i = g i) -> typingCertificateF f R = typingCertificateF g R.
Proof.
  intro E; unfold typingCertificateF; apply f_equal.
  unfold BW.least_setF, BW.least_atF; rewrite (E v0), (E v3).
  assert (ER : forall x H Q,
    rename_formula (fin_match x (fin_match H (fin_match Q (fun i => fsucc (f i)))))
      (BC.least_formula BT.typing_rule) =
    rename_formula (fin_match x (fin_match H (fin_match Q (fun i => fsucc (g i)))))
      (BC.least_formula BT.typing_rule)).
  { intros; apply bounded_rename_ext; intro i;
      do 3 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
      cbv [fin_match eq_rect]; rewrite E; reflexivity. }
  rewrite !ER; reflexivity.
Qed.

Definition typingF {n} (f : Fin 5 -> Fin n) a G t T :=
  rename (fin_match T (fin_match t (fin_match G (fin_match a f))))
    (embed_bounded BT.typing_formula).
Lemma typing_rename {n m} (f : Fin 5 -> Fin n) a G t T (h : Fin n -> Fin m) :
  rename h (typingF f a G t T) =
    typingF (fun i => h (f i)) (h a) (h G) (h t) (h T).
Proof.
  unfold typingF; rewrite rename_comp; apply rename_ext; intro i;
    do 4 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma typing_shape {n} (f : Fin 5 -> Fin n) a G t T :
  typingF f a G t T = ex (conj (member v0 (fsucc (f v3)))
    (conj (typingCertificateF (fun i => fsucc (f i)) v0)
      (ex (conj (member v0 (DR.up 2 (f v1)))
        (typingNodeMemberF v1 v0 (DR.up 2 a) (DR.up 2 G) (DR.up 2 t) (DR.up 2 T)))))).
Proof.
  unfold typingF.
  lazymatch goal with |- _ = ?rhs =>
    change (rename (fin_match T (fin_match t (fin_match G (fin_match a f))))
      (ex (conj (member v0 v8)
        (conj (typingCertificateF (fin_match v5 (fin_match v6 (fin_match v7
          (fin_match v8 (fin_match v9 (fun z : Fin 0 => match z with end)))))) v0)
          (ex (conj (member v0 v7) (typingNodeMemberF v1 v0 v5 v4 v3 v2)))))) = rhs)
  end.
  cbn [rename]; rewrite typing_certificate_rename, typing_node_member_rename.
  erewrite typing_certificate_parameters with (g := fun i => fsucc (f i));
    [reflexivity |intro i;
      do 5 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
      dependent elimination i].
Qed.

Theorem typing_scopes n (f : Fin 5 -> Fin n) a G t T :
  derives Z.BZC n nil (impl (Z.powerF (f v3) (f v0))
    (impl (typingF f a G t T) (typingScopesF f a G t T))).
Proof.
  rewrite typing_shape; apply d_impl, d_impl.
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [mhead |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !typing_certificate_rename, !typing_scopes_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HF : derives Th s C (advanceF BT.typing_rule
      (fun i => DR.up 3 (f i)) (DR.up 3 (f v0)) v2 v2))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MM.certificate_fixed_point |mnth 4] |mnth 2]. }
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (typing_step_scopes _ (fun i => DR.up 3 (f i))
      v0 v1 (DR.up 3 a) (DR.up 3 G) (DR.up 3 t) (DR.up 3 T) v2) |] |mhead].
  eapply d_and_right, advance_member; [exact HF |mhead].
Qed.
Print Assumptions typing_scopes.

Lemma typing_literal : typingF (fun i => DR.up 4 i) v3 v2 v1 v0 =
  embed_bounded BT.typing_formula.
Proof.
  unfold typingF.
  transitivity (rename (fun i => i) (embed_bounded BT.typing_formula));
    [apply rename_ext; intro i;
      do 4 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]); reflexivity
    |apply rename_id].
Qed.
Theorem original_typing_scopes :
  derives Z.BZC 9 nil (impl (Z.powerF v7 v4)
    (impl (embed_bounded BT.typing_formula)
      (typingScopesF (fun i => DR.up 4 i) v3 v2 v1 v0))).
Proof.
  rewrite <- typing_literal; exact (typing_scopes 9 (fun i => DR.up 4 i) v3 v2 v1 v0).
Qed.
Print Assumptions original_typing_scopes.

Theorem typed_declaration_scope n (p : Fin 14 -> Fin n) a G A U :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (typingF (model_parameters p) a G A U)
      (scopedF SC.term_formula p a A))).
Proof.
  apply d_impl, d_impl; rewrite term_guard_literal.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    change (derives Th s C (scopeAtomF SC.term_formula (model_parameters p) a A))
  end.
  eapply d_and_left, d_and_right.
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (typing_scopes n (model_parameters p) a G A U)
    |mnth 1] |mhead].
Qed.
Print Assumptions typed_declaration_scope.

(** Declaration scope now comes from the ORIGINAL typing formula. The
    semantic and hierarchy-bound premises are deliberately still explicit. *)
Theorem validity_extension_typed n (p : Fin 14 -> Fin n) a G r b D A U s x c :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (childBoundsF p a G r) (impl (scopePairBoundsF p a G r)
    (impl (nodeMemberF (p DR.DG.hslot) a G r)
    (impl (typingF (model_parameters p) b D A U) (impl (extraBoundsF p A x c)
    (impl (extensionDataF p a G r b D A s x c) (impl (validF p b D s)
      (validF p a G r))))))))).
Proof.
  do 8 apply d_impl.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (validity_extension_scoped _ p a G r b D A s x c)
      |mnth 7] |mnth 6] |mnth 5] |mnth 4] |] |mnth 2] |mnth 1] |mhead].
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (typed_declaration_scope _ p b D A U)
    |mnth 7] |mnth 3].
Qed.
Print Assumptions validity_extension_typed.

End MaterialTypingScopes.
