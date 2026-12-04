(** Internal extension of the ORIGINAL valuation-scope certificate.
    No native tuple reconstruction or semantic soundness is used. The
    explicit ambient bounds are not a claim of a hierarchy construction. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import BoundedFormulas BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialValidityConstructors
  MaterialSemanticValidity MaterialLogic MaterialPairs MaterialClosure
  MaterialModelClosure BoundedScoping.

Module MaterialValuationScoping.
Import MaterialSemanticValidity.MaterialSemanticValidity.
Import MaterialValidityConstructors.MaterialValidityConstructors.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MN MC.
Module SC := BoundedScoping.BoundedScoping.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).

Lemma couple_literal {n} (e x y : Fin n) :
  embed_bounded (Bounded.coupleF e x y) = Z.ordered_pairF e x y.
Proof. reflexivity. Qed.

Lemma rule_renamed {k} (q : BC.Rule k) : forall m n (h : Fin k -> Fin m)
    (f : Fin m -> Fin n) R,
  ruleF (BW.rename_rule h q) f R = ruleF q (fun i => f (h i)) R.
Proof.
  induction q; intros m l h f R; unfold ruleF in *;
    cbn [BW.rename_rule BC.rule_formula embed_bounded].
  - rewrite !embed_rename, rename_comp; reflexivity.
  - reflexivity.
  - rewrite IHq1, IHq2; reflexivity.
  - rewrite IHq1, IHq2; reflexivity.
  - rewrite !embed_rename, rename_comp, IHq; reflexivity.
  - rewrite IHq; f_equal; f_equal; apply rule_parameter_ext;
      intro i; dependent elimination i; reflexivity.
  - rewrite IHq; f_equal; f_equal; apply rule_parameter_ext;
      intro i; dependent elimination i; reflexivity.
Qed.

Definition pairMemberF {n} (R a r : Fin n) := embed_bounded (SC.pair_memberF R a r).
Lemma pair_member_rename {n m} R a r (h : Fin n -> Fin m) :
  rename h (pairMemberF R a r) = pairMemberF (h R) (h a) (h r).
Proof. unfold pairMemberF, SC.pair_memberF; cbn [embed_bounded rename]; reflexivity. Qed.
Lemma pair_member_intro n C (R j a r : Fin n) :
  derives Z.BZC n C (member j R) -> derives Z.BZC n C (Z.ordered_pairF j a r) ->
  derives Z.BZC n C (pairMemberF R a r).
Proof.
  intros HJ HP; unfold pairMemberF, SC.pair_memberF; cbn [embed_bounded].
  apply (d_exists _ _ _ _ j); cbn [instantiate rename]; apply d_and; assumption.
Qed.

(** The five parameters are H, omega, Power omega, Power H, zero. *)
Definition certificateF {n} (f : Fin 5 -> Fin n) R :=
  embed_bounded (BW.least_setF SC.valuation_rule f (f v0) (f v3) R).
Lemma certificate_rename {n m} (f : Fin 5 -> Fin n) R (h : Fin n -> Fin m) :
  rename h (certificateF f R) = certificateF (fun i => h (f i)) (h R).
Proof. unfold certificateF; rewrite !MM.certificate_shape, MM.bounded_least_rename; reflexivity. Qed.
Definition valuationF {n} (f : Fin 5 -> Fin n) a r :=
  rename (fin_match r (fin_match a f)) (embed_bounded SC.valuation_formula).
Lemma valuation_rename {n m} (f : Fin 5 -> Fin n) a r (h : Fin n -> Fin m) :
  rename h (valuationF f a r) = valuationF (fun i => h (f i)) (h a) (h r).
Proof.
  unfold valuationF; rewrite rename_comp; apply rename_ext; intro i;
    do 2 (dependent elimination i as [fzero |fsucc i]; [reflexivity |]); reflexivity.
Qed.
Lemma valuation_shape {n} (f : Fin 5 -> Fin n) a r :
  valuationF f a r = ex (conj (member v0 (fsucc (f v3)))
    (conj (certificateF (fun i => fsucc (f i)) v0)
      (pairMemberF v0 (fsucc a) (fsucc r)))).
Proof.
  unfold valuationF.
  lazymatch goal with |- _ = ?rhs =>
    change (rename (fin_match r (fin_match a f))
      (ex (conj (member v0 (DR.up 3 v3))
        (conj (certificateF (fun i => DR.up 3 i) v0)
          (pairMemberF v0 v2 v1)))) = rhs)
  end.
  cbn [rename]; rewrite certificate_rename, pair_member_rename; reflexivity.
Qed.

Theorem valuation_step_extension n (f : Fin 5 -> Fin n) j a r b x tail k R :
  derives Z.BZC n nil (impl (member a (f v1)) (impl (member r (f v0))
    (impl (member b (f v1)) (impl (member x (f v0)) (impl (member tail (f v0))
    (impl (singletonF a b) (impl (Z.ordered_pairF r x tail)
    (impl (Z.ordered_pairF j a r) (impl (member k (f v0))
    (impl (member k R) (impl (Z.ordered_pairF k b tail)
      (ruleF SC.valuation_rule (fin_match j f) R)))))))))))).
Proof.
  do 11 apply d_impl.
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
          SC.valuation_cases)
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
          (BC.guard (Bounded.coupleF v3 v1 v0)) (SC.recursive_pair v5 v2 v0)))))
      (f := fin_match r (fin_match a f)); [mget |].
    apply d_and.
    + unfold ruleF; cbn [BC.rule_formula]; mget.
    + eapply rule_some_intro with (x := x) (b := v3) (R := R)
        (q := BC.some v4 (BC.both (BC.guard (Bounded.coupleF v3 v1 v0))
          (SC.recursive_pair v5 v2 v0)))
        (f := fin_match b (fin_match r (fin_match a f))); [mget |].
      eapply rule_some_intro with (x := tail) (b := v4) (R := R)
        (q := BC.both (BC.guard (Bounded.coupleF v3 v1 v0)) (SC.recursive_pair v5 v2 v0))
        (f := fin_match x (fin_match b (fin_match r (fin_match a f)))); [mget |].
      apply d_and.
      * unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
        rewrite couple_literal, couple_rename; mget.
      * eapply rule_some_intro with (x := k) (b := v5) (R := R)
          (q := BC.both (BC.guard (Bounded.coupleF v0 (fsucc v2) (fsucc v0)))
            (BC.recursive v0))
          (f := fin_match tail (fin_match x (fin_match b (fin_match r (fin_match a f))))); [mget |].
        apply d_and.
        -- unfold ruleF; cbn [BC.rule_formula]; rewrite embed_rename.
           rewrite couple_literal, couple_rename; mget.
        -- mget.
Qed.
Print Assumptions valuation_step_extension.
Definition boundsF {n} (f : Fin 5 -> Fin n) a r b x tail :=
  conj (member a (f v1)) (conj (member r (f v0)) (conj (member b (f v1))
    (conj (member x (f v0)) (member tail (f v0))))).
Lemma bounds_rename {n m} (f : Fin 5 -> Fin n) a r b x tail (h : Fin n -> Fin m) :
  rename h (boundsF f a r b x tail) =
  boundsF (fun i => h (f i)) (h a) (h r) (h b) (h x) (h tail).
Proof. reflexivity. Qed.
Definition extensionF {n} (a b r x tail : Fin n) :=
  conj (singletonF a b) (Z.ordered_pairF r x tail).
Lemma extension_rename {n m} (a b r x tail : Fin n) (h : Fin n -> Fin m) :
  rename h (extensionF a b r x tail) = extensionF (h a) (h b) (h r) (h x) (h tail).
Proof. unfold extensionF; cbn [rename]; rewrite couple_rename; reflexivity. Qed.

Lemma valuation_witness n C (f : Fin 5 -> Fin n) a r :
  derives Z.BZC n C (valuationF f a r) ->
  derives Z.BZC n C (ex (conj (member v0 (fsucc (f v3)))
    (conj (certificateF (fun i => fsucc (f i)) v0)
      (pairMemberF v0 (fsucc a) (fsucc r))))).
Proof. intro HV; rewrite <- valuation_shape; exact HV. Qed.
Lemma valuation_intro n C (f : Fin 5 -> Fin n) a r R :
  derives Z.BZC n C (member R (f v3)) ->
  derives Z.BZC n C (certificateF f R) ->
  derives Z.BZC n C (pairMemberF R a r) -> derives Z.BZC n C (valuationF f a r).
Proof.
  intros HR HC HN; rewrite valuation_shape; apply (d_exists _ _ _ _ R).
  unfold instantiate; cbn [rename]; rewrite certificate_rename, pair_member_rename.
  apply d_and; [exact HR |apply d_and; assumption].
Qed.

Theorem valuation_extension n (f : Fin 5 -> Fin n) a r b x tail :
  derives Z.BZC n nil (impl (Z.powerF (f v3) (f v0))
    (impl (boundsF f a r b x tail) (impl (extensionF a b r x tail)
    (impl (pairMemberF (f v0) a r) (impl (valuationF f b tail)
      (valuationF f a r)))))).
Proof.
  do 5 apply d_impl.
  eapply d_exists_elim; [eapply valuation_witness; mhead |].
  cbn [List.map]; unfold shift; rewrite !valuation_rename, !bounds_rename,
    !extension_rename, !pair_member_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HP : derives T s C (pairMemberF v0 (fsucc b) (fsucc tail))) by mhead
  end.
  eapply d_exists_elim; [exact HP |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite !valuation_rename,
    !bounds_rename, !extension_rename, !pair_member_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HC : derives T s C (pairMemberF (DR.up 2 (f v0)) (DR.up 2 a) (DR.up 2 r))) by mget
  end.
  eapply d_exists_elim; [exact HC |].
  cbn [List.map]; unfold shift; cbn [rename]; rewrite !valuation_rename,
    !bounds_rename, !extension_rename, !pair_member_rename, !certificate_rename.
  lazymatch goal with |- derives ?T ?s ?C _ =>
    assert (HF : derives T s C (advanceF SC.valuation_rule
      (fun i => DR.up 3 (f i)) (DR.up 3 (f v0)) v2 v2))
  end.
  { eapply d_apply; [eapply d_apply;
      [apply closed_in_context, MM.certificate_fixed_point |mget] |mnth 2]. }
  eapply valuation_intro with (R := v2); [mnth 2 |mnth 2 |].
  eapply pair_member_intro with (j := v0); [|mhead].
  eapply advance_intro; [exact HF |mhead |].
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (valuation_step_extension _ (fun i => DR.up 3 (f i))
        v0 (DR.up 3 a) (DR.up 3 r) (DR.up 3 b) (DR.up 3 x) (DR.up 3 tail) v1 v2)
      |mget] |mget] |mget] |mget] |mget] |mget] |mget] |mhead] |] |mnth 1] |mnth 1].
  eapply d_and_left, advance_member; [exact HF |mnth 1].
Qed.
Print Assumptions valuation_extension.

Definition model_parameters {n} (p : Fin 14 -> Fin n) : Fin 5 -> Fin n :=
  fin_match (p DR.DG.hslot) (fin_match (p DR.DG.oslot)
    (fin_match (p DR.DG.poslot) (fin_match (p DR.DG.phslot)
      (fin_match (p DR.DG.zslot) (fun z : Fin 0 => match z with end))))).

Lemma valuation_guard_literal {n} (p : Fin 14 -> Fin n) a r :
  scopedF SC.valuation_formula p a r = valuationF (model_parameters p) a r.
Proof.
  unfold scopedF, DR.scopedF, BoundedTypingRules.BoundedTypingRules.scopedF,
    valuationF; rewrite embed_rename.
  apply rename_ext; intro i;
    do 7 (dependent elimination i as [fzero | fsucc i]; [reflexivity |]);
    dependent elimination i.
Qed.

Theorem original_valuation_scope_extension n (p : Fin 14 -> Fin n) a r b x tail :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (boundsF (model_parameters p) a r b x tail)
    (impl (extensionF a b r x tail)
    (impl (pairMemberF (p DR.DG.hslot) a r)
    (impl (scopedF SC.valuation_formula p b tail)
      (scopedF SC.valuation_formula p a r)))))).
Proof.
  rewrite !valuation_guard_literal;
    exact (valuation_extension n (model_parameters p) a r b x tail).
Qed.
Print Assumptions original_valuation_scope_extension.

(** Parent bounds and parent scope are extracted from the actual validity
    formula, rather than supplied as independent semantic premises. *)
Theorem valid_parent_valuation_scope_extension n (p : Fin 14 -> Fin n) a r b G x tail :
  derives Z.BZC n nil (impl (Z.powerF (p DR.DG.phslot) (p DR.DG.hslot))
    (impl (member a (p DR.DG.oslot)) (impl (member r (p DR.DG.hslot))
    (impl (member x (p DR.DG.hslot)) (impl (extensionF a b r x tail)
    (impl (pairMemberF (p DR.DG.hslot) a r) (impl (validF p b G tail)
      (scopedF SC.valuation_formula p a r)))))))).
Proof.
  do 7 apply d_impl.
  eapply cut with (p := fieldsF p b G tail).
  - eapply d_apply; [eapply d_apply;
      [apply closed_in_context, validity_fields |mget] |mhead].
  - eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [eapply d_apply;
        [apply closed_in_context, (original_valuation_scope_extension _ p a r b x tail)
        |mget] |] |mget] |mget] |].
    + unfold boundsF; repeat apply d_and; mget.
    + unfold fieldsF, scopesF in *; mhead.
Qed.
Print Assumptions valid_parent_valuation_scope_extension.
End MaterialValuationScoping.
