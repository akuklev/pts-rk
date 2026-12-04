(** Internal extension of the ORIGINAL context-scope certificate.
    The declaration's original term-scope guard remains explicit here. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialValuationScoping
  MaterialValidityConstructors MaterialSemanticValidity MaterialLogic MaterialPairs
  MaterialClosure MaterialModelClosure BoundedScoping.

Module MaterialContextScoping.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import MaterialValuationScoping.MaterialValuationScoping.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).

(** The five parameters are H, omega, Power omega, Power H, zero. *)
Definition certificateF {n} (f : Fin 5 -> Fin n) R :=
  embed_bounded (BW.least_setF SC.context_rule f (f v0) (f v3) R).
Lemma certificate_parameters {n} (f g : Fin 5 -> Fin n) R :
  (forall i, f i = g i) -> certificateF f R = certificateF g R.
Proof.
  intro E; unfold certificateF; apply f_equal.
  unfold BW.least_setF, BW.least_atF; rewrite (E v0), (E v3).
  assert (ER : forall x H Q,
    rename_formula (fin_match x (fin_match H (fin_match Q (fun i => fsucc (f i)))))
      (BC.least_formula SC.context_rule) =
    rename_formula (fin_match x (fin_match H (fin_match Q (fun i => fsucc (g i)))))
      (BC.least_formula SC.context_rule)).
  { intros; apply bounded_rename_ext; intro i;
      do 3 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
      cbv [fin_match eq_rect]; rewrite E; reflexivity. }
  rewrite !ER; reflexivity.
Qed.
Lemma certificate_rename {n m} (f : Fin 5 -> Fin n) R (h : Fin n -> Fin m) :
  rename h (certificateF f R) = certificateF (fun i => h (f i)) (h R).
Proof. unfold certificateF; rewrite !MM.certificate_shape, MM.bounded_least_rename; reflexivity. Qed.
Definition contextF {n} (f : Fin 5 -> Fin n) a r :=
  rename (fin_match r (fin_match a f)) (embed_bounded SC.context_formula).
Lemma context_rename {n m} (f : Fin 5 -> Fin n) a r (h : Fin n -> Fin m) :
  rename h (contextF f a r) = contextF (fun i => h (f i)) (h a) (h r).
Proof.
  unfold contextF; rewrite rename_comp; apply rename_ext; intro i;
    do 2 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma context_shape {n} (f : Fin 5 -> Fin n) a r :
  contextF f a r = ex (conj (member v0 (fsucc (f v3)))
    (conj (certificateF (fun i => fsucc (f i)) v0)
      (pairMemberF v0 (fsucc a) (fsucc r)))).
Proof.
  unfold contextF.
  lazymatch goal with |- _ = ?rhs =>
    change (rename (fin_match r (fin_match a f))
      (ex (conj (member v0 (DR.up 3 v3))
        (conj (certificateF
          (fin_match v3 (fin_match v4 (fin_match v5 (fin_match v6
            (fin_match v7 (fun z : Fin 0 => match z with end)))))) v0)
          (pairMemberF v0 v2 v1)))) = rhs)
  end.
  cbn [rename]; rewrite certificate_rename, pair_member_rename.
  erewrite certificate_parameters with (g := fun i => fsucc (f i));
    [reflexivity |intro i;
      do 5 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
      dependent elimination i].
Qed.

Definition termF {n} (f : Fin 5 -> Fin n) a t :=
  rename (fin_match t (fin_match a f)) (embed_bounded SC.term_formula).
Lemma term_rename {n m} (f : Fin 5 -> Fin n) a t (h : Fin n -> Fin m) :
  rename h (termF f a t) = termF (fun i => h (f i)) (h a) (h t).
Proof.
  unfold termF; rewrite rename_comp; apply rename_ext; intro i;
    do 2 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma context_term_literal {n} (f : Fin 5 -> Fin n) a r b x tail :
  rename (fin_match tail (fin_match x (fin_match b (fin_match r (fin_match a f)))))
    (embed_bounded SC.context_termF) = termF f b tail.
Proof.
  unfold SC.context_termF, termF; rewrite embed_rename, rename_comp.
  apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.

Theorem context_step_extension n (f : Fin 5 -> Fin n) j a r b x tail k R :
  derives Z.BZC n nil (impl (member a (f v1)) (impl (member r (f v0))
    (impl (member b (f v1)) (impl (member x (f v0)) (impl (member tail (f v0))
    (impl (singletonF a b) (impl (Z.ordered_pairF r x tail)
    (impl (Z.ordered_pairF j a r) (impl (member k (f v0))
    (impl (member k R) (impl (Z.ordered_pairF k b x)
      (impl (termF f b tail) (ruleF SC.context_rule (fin_match j f) R))))))))))))).
Proof.
  do 12 apply d_impl.
  eapply rule_some_intro with (x := a); [mget |].
  eapply rule_some_intro with (x := r); [mget |].
  apply d_and.
  - unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
    rewrite couple_literal, couple_rename; mget.
  - lazymatch goal with |- derives ?T ?s ?C _ =>
      change (derives T s C (ruleF
        (BW.rename_rule
          (fin_match v0 (fin_match v1 (fin_match v3 (fin_match v4
            (fin_match v5 (fin_match v6 (fin_match v7
              (fun z : Fin 0 => match z with end))))))))
          SC.context_cases)
        (fin_match r (fin_match a (fin_match j f))) R))
    end.
    rewrite rule_renamed.
    erewrite rule_parameter_ext with (g := fin_match r (fin_match a f));
      [|intro i; do 7 (dependent elimination i as [fzero | fsucc i];
        [reflexivity |]); dependent elimination i].
    apply d_or_right.
    eapply rule_some_intro with (x := b) (b := v3) (R := R)
      (q := BC.both (BC.guard (Bounded.singletonF v2 v0))
        (BC.some v3 (BC.some v4 (BC.both
          (BC.guard (Bounded.conj (Bounded.coupleF v3 v1 v0) SC.context_termF)) (SC.recursive_pair v5 v2 v1)))))
      (f := fin_match r (fin_match a f)); [mget |].
    apply d_and.
    + unfold ruleF; cbn [BC.rule_formula]; mget.
    + eapply rule_some_intro with (x := x) (b := v3) (R := R)
        (q := BC.some v4 (BC.both (BC.guard (Bounded.conj (Bounded.coupleF v3 v1 v0) SC.context_termF))
          (SC.recursive_pair v5 v2 v1)))
        (f := fin_match b (fin_match r (fin_match a f))); [mget |].
      eapply rule_some_intro with (x := tail) (b := v4) (R := R)
        (q := BC.both (BC.guard (Bounded.conj (Bounded.coupleF v3 v1 v0) SC.context_termF)) (SC.recursive_pair v5 v2 v1))
        (f := fin_match x (fin_match b (fin_match r (fin_match a f)))); [mget |].
      apply d_and.
      * unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
        lazymatch goal with |- derives ?T ?s ?C _ =>
        change (derives T s C
          (conj (Z.ordered_pairF r x tail)
            (rename (fin_match tail (fin_match x (fin_match b (fin_match r (fin_match a f)))))
              (embed_bounded SC.context_termF))))
        end.
        rewrite context_term_literal; apply d_and; mget.
      * eapply rule_some_intro with (x := k) (b := v5) (R := R)
          (q := BC.both (BC.guard (Bounded.coupleF v0 (fsucc v2) (fsucc v1)))
            (BC.recursive v0))
          (f := fin_match tail (fin_match x (fin_match b (fin_match r (fin_match a f))))); [mget |].
        apply d_and.
        -- unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
           rewrite couple_literal, couple_rename; mget.
        -- mget.
Qed.
Print Assumptions context_step_extension.
Lemma context_witness n C (f : Fin 5 -> Fin n) a r :
  derives Z.BZC n C (contextF f a r) ->
  derives Z.BZC n C (ex (conj (member v0 (fsucc (f v3)))
    (conj (certificateF (fun i => fsucc (f i)) v0)
      (pairMemberF v0 (fsucc a) (fsucc r))))).
Proof. intro HV; rewrite <- context_shape; exact HV. Qed.
Lemma context_intro n C (f : Fin 5 -> Fin n) a r R :
  derives Z.BZC n C (member R (f v3)) ->
  derives Z.BZC n C (certificateF f R) ->
  derives Z.BZC n C (pairMemberF R a r) -> derives Z.BZC n C (contextF f a r).
Proof.
  intros HR HC HN; rewrite context_shape; apply (d_exists _ _ _ _ R).
  unfold instantiate; cbn [rename]; rewrite certificate_rename, pair_member_rename.
  apply d_and; [exact HR |apply d_and; assumption].
Qed.

Theorem context_extension n (f : Fin 5 -> Fin n) a r b x tail :
  derives Z.BZC n nil (impl (Z.powerF (f v3) (f v0))
    (impl (boundsF f a r b x tail) (impl (extensionF a b r x tail)
    (impl (pairMemberF (f v0) a r) (impl (termF f b tail)
      (impl (contextF f b x) (contextF f a r))))))).
Proof.
  do 6 apply d_impl.
  eapply d_exists_elim; [eapply context_witness; mhead |].
  cbn [List.map]; unfold shift; rewrite !context_rename, !term_rename, !bounds_rename,
    !extension_rename, !pair_member_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HP : derives T s C (pairMemberF v0 (fsucc b) (fsucc x))) by mhead
  end.
  eapply d_exists_elim; [exact HP |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite !context_rename, !term_rename,
    !bounds_rename, !extension_rename, !pair_member_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HC : derives T s C (pairMemberF (DR.up 2 (f v0)) (DR.up 2 a) (DR.up 2 r))) by mget
  end.
  eapply d_exists_elim; [exact HC |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite !context_rename, !term_rename,
    !bounds_rename, !extension_rename, !pair_member_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HF : derives T s C (advanceF SC.context_rule
      (fun i => DR.up 3 (f i)) (DR.up 3 (f v0)) v2 v2))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MM.certificate_fixed_point |mget] |mnth 2]. }
  eapply context_intro with (R := v2); [mnth 2 |mnth 2 |].
  eapply pair_member_intro with (j := v0); [|mhead].
  eapply advance_intro; [exact HF |mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (context_step_extension _ (fun i => DR.up 3 (f i))
        v0 (DR.up 3 a) (DR.up 3 r) (DR.up 3 b) (DR.up 3 x) (DR.up 3 tail) v1 v2)
      |mget] |mget] |mget] |mget] |mget] |mget] |mget] |mhead] |] |mnth 1] |mnth 1] |mget].
  eapply d_and_left, advance_member; [exact HF |mnth 1].
Qed.
Print Assumptions context_extension.

Lemma context_guard_literal {n} (p : Fin 14 -> Fin n) a G :
  scopedF SC.context_formula p a G = contextF (model_parameters p) a G.
Proof.
  unfold scopedF, DR.scopedF, BoundedTypingRules.BoundedTypingRules.scopedF,
    contextF; rewrite embed_rename.
  apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.
Lemma term_guard_literal {n} (p : Fin 14 -> Fin n) a t :
  scopedF SC.term_formula p a t = termF (model_parameters p) a t.
Proof.
  unfold scopedF, DR.scopedF, BoundedTypingRules.BoundedTypingRules.scopedF,
    termF; rewrite embed_rename.
  apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.

Theorem original_context_scope_extension n (p : Fin 14 -> Fin n) a G b D A :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (boundsF (model_parameters p) a G b D A)
    (impl (extensionF a b G D A)
    (impl (pairMemberF (p DR.DG.hslot) a G)
    (impl (scopedF SC.term_formula p b A)
    (impl (scopedF SC.context_formula p b D)
      (scopedF SC.context_formula p a G))))))).
Proof.
  rewrite !context_guard_literal, term_guard_literal;
    exact (context_extension n (model_parameters p) a G b D A).
Qed.
Print Assumptions original_context_scope_extension.

Theorem valid_parent_context_scope_extension n (p : Fin 14 -> Fin n) a G b D A s :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (member a (p DR.DG.oslot)) (impl (member G (p DR.DG.hslot))
    (impl (member A (p DR.DG.hslot)) (impl (extensionF a b G D A)
    (impl (pairMemberF (p DR.DG.hslot) a G)
    (impl (scopedF SC.term_formula p b A) (impl (validF p b D s)
      (scopedF SC.context_formula p a G))))))))).
Proof.
  do 8 apply d_impl.
  eapply cut with (p := fieldsF p b D s).
  - eapply d_apply; [eapply d_apply;
      [apply closed_in_context, validity_fields |mget] |mhead].
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (original_context_scope_extension _ p a G b D A)
        |mget] |] |mget] |mget] |mnth 2] |].
    + unfold boundsF; repeat apply d_and; mget.
    + unfold fieldsF, scopesF in *; mhead.
Qed.
Print Assumptions valid_parent_context_scope_extension.

Definition childBoundsF {n} (p : Fin 14 -> Fin n) a G r :=
  conj (member a (p DR.DG.oslot))
    (conj (member G (p DR.DG.hslot)) (member r (p DR.DG.hslot))).
Definition scopePairBoundsF {n} (p : Fin 14 -> Fin n) a G r :=
  conj (pairMemberF (p DR.DG.hslot) a G) (pairMemberF (p DR.DG.hslot) a r).

(** Both child scope certificates are now derived, not assumed as fields. *)
Theorem extension_fields n (p : Fin 14 -> Fin n) a G r b D A s x c :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (childBoundsF p a G r) (impl (scopePairBoundsF p a G r)
    (impl (scopedF SC.term_formula p b A) (impl (extraBoundsF p A x c)
    (impl (extensionDataF p a G r b D A s x c) (impl (validF p b D s)
      (fieldsF p a G r)))))))).
Proof.
  do 7 apply d_impl.
  unfold fieldsF; apply d_and; [mnth 5 |apply d_and; [mnth 5 |apply d_and; [mnth 5 |]]].
  unfold scopesF; apply d_and.
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context,
          (valid_parent_context_scope_extension _ p a G b D A s)
        |mnth 6] |mnth 5] |mnth 5] |mnth 2] |] |mnth 4] |mnth 3] |mhead].
    unfold extensionF; apply d_and; mnth 1.
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context,
          (valid_parent_valuation_scope_extension _ p a r b D x s)
        |mnth 6] |mnth 5] |mnth 5] |mnth 2] |] |mnth 4] |mhead].
    unfold extensionF; apply d_and; mnth 1.
Qed.
Print Assumptions extension_fields.

Theorem validity_extension_scoped n (p : Fin 14 -> Fin n) a G r b D A s x c :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (childBoundsF p a G r) (impl (scopePairBoundsF p a G r)
    (impl (nodeMemberF (p DR.DG.hslot) a G r)
    (impl (scopedF SC.term_formula p b A) (impl (extraBoundsF p A x c)
    (impl (extensionDataF p a G r b D A s x c) (impl (validF p b D s)
      (validF p a G r))))))))).
Proof.
  do 8 apply d_impl.
  eapply cut with (p := fieldsF p a G r).
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (extension_fields _ p a G r b D A s x c)
        |mnth 7] |mnth 6] |mnth 5] |mnth 3] |mnth 2] |mnth 1] |mhead].
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply; [eapply d_apply;
        [apply closed_in_context, (validity_extension _ p a G r b D A s x c)
        |mnth 8] |mhead] |mnth 5] |mnth 1] |mnth 3] |mnth 2].
Qed.
Print Assumptions validity_extension_scoped.

End MaterialContextScoping.
