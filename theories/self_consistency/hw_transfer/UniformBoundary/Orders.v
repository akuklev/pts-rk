(** Compare the primitive order in the project's functional R with the
    additive definition in Visser, section 4. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require DirectRCountermodel.
From Interpretation_of_R.functional Require Import DirectRFirstOrder
  DirectRFunctionalSyntax DirectRFunctionalCountermodel.
Import ListNotations FirstOrder FunctionalSyntax.
Module CM := FunctionalCountermodel.
Module Points := DirectRCountermodel.SourceCountermodel.

Definition additive_le {n} (x y : term n) :=
  existential (equal (addition (variable fzero) (trename fsucc x)) (trename fsucc y)).
Definition additive_R5_zero : formula 0 :=
  universal (implication (additive_le (variable fzero) zero) (equal (variable fzero) zero)).
Definition additive_refl : formula 0 :=
  universal (additive_le (variable fzero) (variable fzero)).
Definition primitive_comparison : formula 0 :=
  universal (universal (disjunction
    (less_equal (variable fzero) (variable (fsucc fzero)))
    (less_equal (variable (fsucc fzero)) (variable fzero)))).

Local Lemma closed_sound (A : formula 0) : derives [] A ->
  CM.holds A (fun i : Fin 0 => match i with end).
Proof. intro proof; apply CM.soundness with (Ξ := []); [exact proof|intros B H; inversion H]. Qed.

Theorem additive_R5_zero_fails : ~ derives [] additive_R5_zero.
Proof.
  intro proof. pose proof (closed_sound _ proof None) as H.
  assert (w : ~ (forall z, Points.addition z None <> Points.zero)).
  { intro none; exact (none (Some 0) eq_refl). }
  specialize (H w). discriminate.
Qed.

Theorem additive_reflexivity_fails : ~ derives [] additive_refl.
Proof.
  intro proof. apply (closed_sound _ proof None).
  intros [z|]; discriminate.
Qed.

Theorem primitive_comparison_fails : ~ derives [] primitive_comparison.
Proof.
  intro proof. pose proof (closed_sound _ proof None None) as H.
  cbn in H. tauto.
Qed.

Print Assumptions additive_R5_zero_fails.
Print Assumptions additive_reflexivity_fails.
Print Assumptions primitive_comparison_fails.
