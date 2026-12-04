(** Internal laws for the LITERAL bounded least-set certificates used by
    the original denotation and validity definitions. Native agreement and
    model soundness are not used as internal proofs. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialClosure
  MaterialClosureInduction BoundedClosure BoundedWeakening BoundedDenotationRules
  BoundedSemanticValidity.

Module MaterialModelClosure.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module MC := MaterialClosure.MaterialClosure.
Module MI := MaterialClosureInduction.MaterialClosureInduction.
Module BC := BoundedClosure.BoundedClosure.
Module BW := BoundedWeakening.BoundedWeakening.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Module BV := BoundedSemanticValidity.BoundedSemanticValidity.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MC.
Local Abbreviation v0 := fzero.

Lemma least_at_embeds {k n} p (f : Fin k -> Fin n) J Q j :
  embed_bounded (BW.least_atF p f J Q j) = least_testF p f J Q j.
Proof.
  unfold BW.least_atF; rewrite embed_rename.
  unfold BC.least_formula, least_testF; cbn [embed_bounded rename].
  fold (closedF p (fun i => fsucc (fsucc (fsucc (fsucc i))))
    (fsucc (fsucc v0)) v0).
  rewrite closed_rename; reflexivity.
Qed.

Definition bounded_leastF {k n} p (f : Fin k -> Fin n) (J Q D : Fin n) :=
  conj (Z.subsetF D J) (all (impl (member v0 (fsucc J))
    (iffF (member v0 (fsucc D))
      (least_testF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) v0)))).
Lemma certificate_shape {k n} p (f : Fin k -> Fin n) J Q D :
  embed_bounded (BW.least_setF p f J Q D) = bounded_leastF p f J Q D.
Proof.
  cbn [BW.least_setF embed_bounded]; rewrite !least_at_embeds; reflexivity.
Qed.
Lemma bounded_least_rename {k n m} p (f : Fin k -> Fin n) J Q D (h : Fin n -> Fin m) :
  rename h (bounded_leastF p f J Q D) =
  bounded_leastF p (fun i => h (f i)) (h J) (h Q) (h D).
Proof. unfold bounded_leastF; cbn [rename iffF]; rewrite least_test_rename; reflexivity. Qed.

Theorem certificate_equivalent k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil
    (iffF (embed_bounded (BW.least_setF p f J Q D)) (leastF p f J Q D)).
Proof.
  rewrite certificate_shape; apply d_and; apply d_impl.
  - apply d_all, d_and; apply d_impl.
    all: cbn [List.map]; unfold shift; rewrite bounded_least_rename.
    all: lazymatch goal with |- derives ?Th ?s ?C _ =>
      assert (HB : derives Th s C
        (bounded_leastF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) (fsucc D))) by mget
    end.
    + apply d_and.
      * eapply subset_member; [exact (d_and_left _ _ _ _ _ HB) |mget].
      * pose proof (d_specialize _ _ _ _ v0 (d_and_right _ _ _ _ _ HB)) as HS.
        unfold instantiate in HS; cbn [rename iffF] in HS; rewrite !least_test_rename in HS.
        eapply d_apply; [eapply d_and_left, d_apply; [exact HS |] |mget].
        eapply subset_member; [exact (d_and_left _ _ _ _ _ HB) |mget].
    + pose proof (d_specialize _ _ _ _ v0 (d_and_right _ _ _ _ _ HB)) as HS.
      unfold instantiate in HS; cbn [rename iffF] in HS; rewrite !least_test_rename in HS.
      eapply d_apply; [eapply d_and_right, d_apply; [exact HS |mget] |mget].
  - apply d_and.
    + eapply d_apply; [apply closed_in_context, least_bound |mget].
    + apply d_all, d_impl, d_and; apply d_impl.
      all: cbn [List.map]; unfold shift; rewrite least_rename.
      * eapply d_and_right, least_member; mget.
      * eapply least_intro; mget.
Qed.

Theorem certificate_closed k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J)
    (impl (embed_bounded (BW.least_setF p f J Q D)) (closedF p f J D))).
Proof.
  apply d_impl, d_impl; eapply d_apply.
  - eapply d_apply; [apply closed_in_context, least_closed |mget].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, certificate_equivalent |mget].
Qed.
Theorem certificate_fixed_point k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J)
    (impl (embed_bounded (BW.least_setF p f J Q D)) (advanceF p f J D D))).
Proof.
  apply d_impl, d_impl; eapply d_apply.
  - eapply d_apply; [apply closed_in_context, least_fixed_point |mget].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, certificate_equivalent |mget].
Qed.

Theorem certificate_induction k n p (f : Fin k -> Fin n) (J Q D : Fin n) q :
  derives Z.BZC n nil (impl (Z.powerF Q J)
    (impl (embed_bounded (BW.least_setF p f J Q D))
      (impl (MI.invariantF p f J q) (MI.propertyF q D)))).
Proof.
  apply d_impl, d_impl; eapply d_apply.
  - eapply d_apply; [apply closed_in_context, MI.bounded_induction |mget].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, certificate_equivalent |mget].
Qed.

(** The witness belongs to Q = Power J, just as required by the EXISTING
    final relation certificates. No closure table is a premise. *)
Theorem certificate_exists k n p (f : Fin k -> Fin n) (J Q : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J)
    (ex (conj (member v0 (fsucc Q))
      (conj (embed_bounded (BW.least_setF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) v0))
        (advanceF p (fun i => fsucc (f i)) (fsucc J) v0 v0))))).
Proof.
  rewrite certificate_shape; apply d_impl.
  eapply d_exists_elim; [apply closed_in_context, (least_exists k n p f J Q) |].
  apply exists_shift_intro.
  unfold instantiate; cbn [rename].
  apply d_and.
  - eapply MaterialCartesian.MaterialCartesian.power_intro; [mget |].
    eapply d_apply; [apply closed_in_context, least_bound |mget].
  - apply d_and.
    + rewrite <- certificate_shape; eapply d_apply.
      * eapply d_and_right; apply closed_in_context, certificate_equivalent.
      * mget.
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, least_fixed_point |mget] |mget].
Qed.

Theorem denotation_certificate_fixed_point :
  derives Z.BZC 16 nil
    (impl (Z.powerF (fsucc (fsucc DR.DG.phslot)) (fsucc (fsucc DR.DG.hslot)))
      (impl (embed_bounded DR.relation_certificate)
        (advanceF DR.rule (fun i => fsucc (fsucc i))
          (fsucc (fsucc DR.DG.hslot)) v0 v0))).
Proof. apply certificate_fixed_point. Qed.

Theorem validity_certificate_fixed_point :
  derives Z.BZC 18 nil
    (impl (Z.powerF (fsucc (fsucc (fsucc (fsucc DR.DG.phslot))))
      (fsucc (fsucc (fsucc (fsucc DR.DG.hslot)))))
      (impl (embed_bounded BV.certificate)
        (advanceF BV.rule (fun i => fsucc (fsucc (fsucc (fsucc i))))
          (fsucc (fsucc (fsucc (fsucc DR.DG.hslot)))) v0 v0))).
Proof. apply certificate_fixed_point. Qed.

Theorem denotation_closed_relation_exists :
  derives Z.BZC 15 nil
    (impl (Z.powerF (fsucc DR.DG.phslot) (fsucc DR.DG.hslot))
      (ex (conj (member v0 (fsucc (fsucc DR.DG.phslot)))
        (conj (embed_bounded DR.relation_certificate)
          (advanceF DR.rule (fun i => fsucc (fsucc i))
            (fsucc (fsucc DR.DG.hslot)) v0 v0))))).
Proof. apply certificate_exists. Qed.

Theorem validity_closed_relation_exists :
  derives Z.BZC 17 nil
    (impl (Z.powerF (fsucc (fsucc (fsucc DR.DG.phslot)))
      (fsucc (fsucc (fsucc DR.DG.hslot))))
      (ex (conj (member v0 (fsucc (fsucc (fsucc (fsucc DR.DG.phslot)))))
        (conj (embed_bounded BV.certificate)
          (advanceF BV.rule (fun i => fsucc (fsucc (fsucc (fsucc i))))
            (fsucc (fsucc (fsucc (fsucc DR.DG.hslot)))) v0 v0))))).
Proof. apply certificate_exists. Qed.

Print Assumptions certificate_equivalent.
Print Assumptions certificate_closed.
Print Assumptions certificate_fixed_point.
Print Assumptions certificate_induction.
Print Assumptions certificate_exists.
Print Assumptions denotation_certificate_fixed_point.
Print Assumptions validity_certificate_fixed_point.
Print Assumptions denotation_closed_relation_exists.
Print Assumptions validity_closed_relation_exists.
End MaterialModelClosure.
