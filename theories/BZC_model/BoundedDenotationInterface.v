(** Composable bounded formulas for denotation fields and decoded membership.
    The denotation relation is certified internally, never supplied as data. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import CodeUniverses CountableCodes CardinalHierarchy
  HierarchyBounds SuppliedHierarchy BoundedFormulas BoundedFormulaTransport
  BoundedApplication BoundedDecoder.
From PTSrkBZCModel Require Import BoundedDenotationRules.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationInterface.
Module DR := BoundedDenotationRules.BoundedDenotationRules.
Import DR.DG.

Definition judgmentF {q} (p : Fin 14 -> Fin q) j :=
  rename_formula (fin_match j p) DR.judgment_formula.
Lemma judgment_instance {q} H s (r : Fin q -> Ens) p j :
  model_parameters H s r p ->
  (holds (judgmentF p j) r <-> IN (r j) (DR.relation H s)).
Proof.
  intro EP; unfold judgmentF; rewrite holds_rename, <- DR.judgment_formula_correct.
  apply holds_extensional; intro i; dependent elimination i as [fzero |fsucc i];
    cbn [DR.judgment_env fin_match]; [apply EQ_refl |rewrite EP; apply EQ_refl].
Qed.

Definition denotationF {q} (p : Fin 14 -> Fin q) n G rho t v :=
  ex (p hslot) (conj
    (DR.nodeF (fsucc (p hslot)) fzero (fsucc n) (fsucc G)
      (fsucc rho) (fsucc t) (fsucc v))
    (judgmentF (fun i => fsucc (p i)) fzero)).

Definition decodedMemberF {q} (p : Fin 14 -> Fin q) a x :=
  ex (p hslot) (conj (Bounded.applicationF (fsucc (p dslot)) (fsucc a) fzero)
    (member (fsucc x) fzero)).

Section Correctness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem denotation_formula_correct {q} s (r : Fin q -> Ens) p n G rho t v :
  model_parameters H s r p -> IN (r n) H -> IN (r G) H -> IN (r rho) H ->
  IN (r t) H -> IN (r v) H ->
  (holds (denotationF p n G rho t v) r <->
    IN (BF.node (r n) (r G) (r rho) (r t) (r v)) (DR.relation H s)).
Proof.
  intros EP Hn HG Hr Ht Hv; unfold denotationF; cbn [holds].
  assert (EH : r (p hslot) = H) by exact (EP hslot).
  assert (EN : forall j, holds (DR.nodeF (fsucc (p hslot)) fzero (fsucc n)
    (fsucc G) (fsucc rho) (fsucc t) (fsucc v)) (fin_match j r) <->
    EQ j (BF.node (r n) (r G) (r rho) (r t) (r v))).
  { intro j; refine (DR.node_formula_correct W H HW HO HH (fin_match j r)
      (fsucc (p hslot)) fzero (fsucc n) (fsucc G) (fsucc rho) (fsucc t) (fsucc v)
      _ Hn HG Hr Ht Hv); change (EQ (r (p hslot)) H); rewrite EH; apply EQ_refl. }
  assert (EJ : forall j, holds (judgmentF (fun i => fsucc (p i)) fzero)
    (fin_match j r) <-> IN j (DR.relation H s)).
  { intro j; apply judgment_instance; exact EP. }
  setoid_rewrite EN; setoid_rewrite EJ; rewrite EH; split.
  - intros (j & _ & Ej & Hj); eapply IN_sound_left; eassumption.
  - intro Hj; exists (BF.node (r n) (r G) (r rho) (r t) (r v)); split.
    + apply (BF.node_bound W H HW HO HH); assumption.
    + split; [apply EQ_refl |exact Hj].
Qed.

Theorem decoded_member_correct {q} s (r : Fin q -> Ens) p a x :
  model_parameters H s r p ->
  (holds (decodedMemberF p a x) r <-> IN (r a) omega_codes /\ IN (r x) (decode (r a))).
Proof.
  intro EP; unfold decodedMemberF; cbn [holds]; setoid_rewrite application_correct.
  cbv [fin_match eq_rect]; rewrite (EP hslot), (EP dslot).
  setoid_rewrite (bounded_decoder_application W H HW HO HH); split.
  - intros (D & _ & [Ha ED] & Hx); split; [exact Ha |].
    eapply IN_sound_right; eassumption.
  - intros [Ha Hx]; exists (decode (r a)); split.
    + exact (decoder_value_bound W H HO HH (r a) Ha).
    + split; [split; [exact Ha |apply EQ_refl] |exact Hx].
Qed.
End Correctness.

Print Assumptions judgment_instance.
Print Assumptions denotation_formula_correct.
Print Assumptions decoded_member_correct.
End BoundedDenotationInterface.
