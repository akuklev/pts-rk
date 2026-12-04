(** Input bounds derived INSIDE material BZC from the ORIGINAL typing
    certificate. No native typing reconstruction or semantic soundness is used. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialTypingScopes MaterialContextScoping
  MaterialValuationScoping MaterialSemanticValidity MaterialValidityConstructors
  MaterialLogic MaterialPairs MaterialNodes MaterialClosure MaterialModelClosure
  BoundedTyping BoundedTypingRules BoundedSubstitution.

Module MaterialTypingBounds.
Module TS := MaterialTypingScopes.MaterialTypingScopes.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import MaterialValuationScoping.MaterialValuationScoping.
Import MaterialContextScoping.MaterialContextScoping.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC TS.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).

Definition typingBoundsF {n} (f : Fin 5 -> Fin n) a G t T :=
  conj (member a (f v1)) (conj (member G (f v0))
    (conj (member t (f v0)) (member T (f v0)))).
Lemma typing_bounds_rename {n m} (f : Fin 5 -> Fin n) a G t T (h : Fin n -> Fin m) :
  rename h (typingBoundsF f a G t T) =
    typingBoundsF (fun i => h (f i)) (h a) (h G) (h t) (h T).
Proof. reflexivity. Qed.
Lemma typing_bounds_transport n C (f : Fin 5 -> Fin n) a a' G G' t t' T T' :
  derives Z.BZC n C (equal a a') ->
  derives Z.BZC n C (equal G G') ->
  derives Z.BZC n C (equal t t') ->
  derives Z.BZC n C (equal T T') ->
  derives Z.BZC n C (typingBoundsF f a G t T) ->
  derives Z.BZC n C (typingBoundsF f a' G' t' T').
Proof.
  intros EA EG Et ET HB; unfold typingBoundsF in *.
  apply d_and.
  - eapply member_element_transport; [exact EA |mproject HB].
  - apply d_and.
    + eapply member_element_transport; [exact EG |mproject HB].
    + apply d_and; eapply member_element_transport;
        [exact Et |mproject HB |exact ET |mproject HB].
Qed.

Theorem typing_step_bounds n (f : Fin 5 -> Fin n) j k a G t T R :
  derives Z.BZC n nil (impl (ruleF BT.typing_rule (fin_match j f) R)
    (impl (typingNodeF j k a G t T) (typingBoundsF f a G t T))).
Proof.
  apply d_impl, d_impl.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HR : derives Th s C (ruleF BT.typing_rule (fin_match j f) R)) by mnth 1
  end.
  eapply d_exists_elim; [exact (rule_some_witness HR) |].
  do 4 (eapply d_exists_elim; [eapply rule_some_witness; mhead |]).
  cbn [List.map]; unfold shift; rewrite !typing_node_rename, !typing_bounds_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HN : derives Th s C (typingNodeF (DR.up 5 j) v4 v3 v2 v1 v0));
    [mhead |];
    assert (HB : derives Th s C
      (typingBoundsF (fun i => DR.up 5 (f i)) v3 v2 v1 v0));
    [unfold typingBoundsF; repeat apply d_and; mget |];
    assert (HI : derives Th s C (conj (equal v4 (DR.up 5 k))
      (conj (equal v3 (DR.up 5 a)) (conj (equal v2 (DR.up 5 G))
        (conj (equal v1 (DR.up 5 t)) (equal v0 (DR.up 5 T)))))))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, typing_node_injective |exact HN] |mnth 5] |apply d_reflexivity]. }
  eapply typing_bounds_transport;
    [mproject HI |mproject HI |mproject HI |mproject HI |exact HB].
Qed.
Print Assumptions typing_step_bounds.

Theorem typing_input_bounds n (f : Fin 5 -> Fin n) a G t T :
  derives Z.BZC n nil (impl (Z.powerF (f v3) (f v0))
    (impl (typingF f a G t T) (typingBoundsF f a G t T))).
Proof.
  rewrite typing_shape; apply d_impl, d_impl.
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [mhead |].
  eapply d_exists_elim; [mhead |].
  cbn [List.map]; unfold shift; cbn [rename];
    rewrite !typing_certificate_rename, !typing_bounds_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HF : derives Th s C (advanceF BT.typing_rule
      (fun i => DR.up 3 (f i)) (DR.up 3 (f v0)) v2 v2))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MM.certificate_fixed_point |mnth 4] |mnth 2]. }
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (typing_step_bounds _ (fun i => DR.up 3 (f i))
      v0 v1 (DR.up 3 a) (DR.up 3 G) (DR.up 3 t) (DR.up 3 T) v2) |] |mhead].
  eapply d_and_right, advance_member; [exact HF |mhead].
Qed.
Print Assumptions typing_input_bounds.

Theorem original_typing_input_bounds :
  derives Z.BZC 9 nil (impl (Z.powerF (DR.up 7 v0) (DR.up 4 v0))
    (impl (embed_bounded BT.typing_formula)
      (typingBoundsF (fun i => DR.up 4 i) v3 v2 v1 v0))).
Proof.
  rewrite <- typing_literal;
    exact (typing_input_bounds 9 (fun i => DR.up 4 i) v3 v2 v1 v0).
Qed.
Print Assumptions original_typing_input_bounds.

Theorem typed_declaration_bound n (p : Fin 14 -> Fin n) a G A U :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (typingF (model_parameters p) a G A U) (member A (p DR.DG.hslot)))).
Proof.
  apply d_impl, d_impl.
  eapply d_and_left, d_and_right, d_and_right.
  eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (typing_input_bounds n (model_parameters p) a G A U)
    |mnth 1] |mhead].
Qed.
Print Assumptions typed_declaration_bound.

(** The declaration's H-bound is now derived. Only the actual semantic
    value/code bounds, and the hierarchy guards already present, remain. *)
Definition semanticBoundsF {n} (p : Fin 14 -> Fin n) x c :=
  conj (member x (p DR.DG.hslot)) (member c (p DR.DG.oslot)).

Theorem validity_extension_bounded n (p : Fin 14 -> Fin n) a G r b D A U s x c :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (childBoundsF p a G r) (impl (scopePairBoundsF p a G r)
    (impl (nodeMemberF (p DR.DG.hslot) a G r)
    (impl (typingF (model_parameters p) b D A U) (impl (semanticBoundsF p x c)
    (impl (extensionDataF p a G r b D A s x c) (impl (validF p b D s)
      (validF p a G r))))))))).
Proof.
  do 8 apply d_impl.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (validity_extension_typed _ p a G r b D A U s x c)
      |mnth 7] |mnth 6] |mnth 5] |mnth 4] |mnth 3] |] |mnth 1] |mhead].
  unfold extraBoundsF; apply d_and.
  - eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (typed_declaration_bound _ p b D A U)
      |mnth 7] |mnth 3].
  - unfold semanticBoundsF in *; mnth 2.
Qed.
Print Assumptions validity_extension_bounded.

End MaterialTypingBounds.
