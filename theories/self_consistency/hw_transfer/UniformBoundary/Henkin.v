(** External compactness for the literal H signature. The same model
    realizes every numeral and the actual zero-margin PTS consistency image. *)
From Stdlib Require Import Lists.List PeanoNat.
From Hw Require Import Syntax Theories HSetoidSemantics HSetoidScopedSemantics
  HModelCompactness FullNATInterpretation.
From PTSHw Require Import HWFormulaC.
From AppendixA Require FiniteModel.
From UniformBoundary Require Carrier.
From UniformTarget Require Actual.

Theorem finite_prefix N :
  hs_model (FiniteModel.model N) /\
  forall n, n <= N -> forall rho,
    hs_formula_denote (FiniteModel.model N) rho (Ex (numeral n)).
Proof.
  split; [apply FiniteModel.base_model|].
  intros n within rho.
  exact (FiniteModel.axiom_valid N (HNumeral n) (Ex (numeral n)) within
           (numeral_axiom_accepted n) rho).
Qed.

Local Lemma avoids_finite_cover M (classic : forall P : Prop, ~ ~ P -> P)
    (base : hs_model M) rho
    (all_numerals : forall n, hs_formula_denote M rho (Ex (numeral n)))
    (reps : list (hs_carrier M)) :
  exists x, forall y, In y reps -> ~ hs_equality M x y.
Proof.
  apply classic. intro none.
  assert (cover : forall x, exists y, In y reps /\ hs_equality M x y).
  { intro x. apply classic. intro missing. apply none. exists x.
    intros y present same. apply missing. now exists y. }
  exact (proj2 (Carrier.missed_literal_axiom M classic base reps cover rho)
               (all_numerals (length reps))).
Qed.

Theorem compact_model (classic : forall P : Prop, ~ ~ P -> P) :
  exists M : h_setoid_structure,
    hs_model M /\
    (forall n rho, hs_formula_denote M rho (Ex (numeral n))) /\
    (forall rho, hs_formula_denote M rho (full_nat_translation 0 encoded_C)) /\
    (forall reps : list (hs_carrier M),
       exists x, forall y, In y reps -> ~ hs_equality M x y).
Proof.
  destruct (@h_model_compactness_sequence classic (fun n => Ex (numeral n)))
    as (M & base & valuation & numerals).
  - intro n. change (formula_wf TH (numeral n) = true).
    apply numeral_language_TH.
  - intro N. destruct (finite_prefix N) as [base prefix].
    exists (FiniteModel.model N). split; [exact base|].
    exists (fun _ => FiniteModel.base N). intros n within. apply prefix, within.
  - exists M. split; [exact base|]. split.
    + intros n rho.
      apply (proj1 (hs_formula_denote_ext_scoped M 0 valuation rho _
        (numeral_sentence n) (fun i h => False_rect _ (Nat.nlt_0_r i h)))).
      exact (numerals n).
    + split.
      * exact (hs_provable_sound M base _ (Actual.deduction classic)).
      * exact (@avoids_finite_cover M classic base valuation numerals).
Qed.

Print Assumptions finite_prefix.
Print Assumptions compact_model.
