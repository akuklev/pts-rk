(** Inspect the actual native target and the classifier of its finite-level
    PTS witness. The WF body stays arbitrary throughout this test. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require DirectRFirstOrder.
From NativeTransfer Require PTSTransfer.
From AtLevel Require AtFiniteLevel.
From Robinson Require ModelDiagram.
From ClassifierTest Require Comparison Admission.
Unset Implicit Arguments.
Module FO := DirectRFirstOrder.FirstOrder.

Definition diagram m rho := ModelDiagram.sentence m rho PTSTransfer.target.
Definition matrix m rho : FO.formula 1 :=
  match diagram m rho with FO.universal b => b | _ => FO.falsity end.

Lemma outer_binder m rho : diagram m rho = FO.universal (matrix m rho).
Proof. reflexivity. Qed.

Theorem classifiers_apart m rho body :
  ~ def_equiv nat 0 (Admission.at_all body) (FO.sentence_translation (diagram m rho)).
Proof. rewrite outer_binder. apply Comparison.universal_classifiers_apart. Qed.

Theorem witness_cannot_retype classic step2 m rho body :
  ~ Core.Typed ε (proj1_sig (@AtFiniteLevel.step2_at_finite_level classic step2 m rho))
      (Admission.at_all body).
Proof.
  intros old. apply (classifiers_apart m rho body).
  eapply Inversions.uniqueness_of_typing; [exact old|].
  exact (proj2_sig (@AtFiniteLevel.step2_at_finite_level classic step2 m rho)).
Qed.
Print Assumptions outer_binder.
Print Assumptions classifiers_apart.
Print Assumptions witness_cannot_retype.
