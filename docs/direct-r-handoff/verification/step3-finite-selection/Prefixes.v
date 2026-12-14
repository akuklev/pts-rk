From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From ModelChoice Require Virtual Selected Readback.
From SelectedModel Require Certificate Statement.
Import ListNotations FirstOrder FunctionalSyntax.

(** Both query numerals are outside the fixed choice of the ten physical fields. *)
Lemma two_prefixes (m n : nat) :
 @derives 0 [] (implication (Virtual.stopped Certificate.limit)
   (Statement.assertion Certificate.check 10
     (Both Certificate.check (Both (Le (N (S m)) (V 0)) (Le (N (S n)) (V 0)))))).
Proof.
 apply (Statement.from_stopped Certificate.check _ 0 (Certificate.fields 0) (Certificate.seed 0)).
 intros ar G b xs selected.
 apply conjunction_intro; [exact (Readback.checker _ _ _ _ _ selected) |].
 apply conjunction_intro; apply (Certificate.cofinal G b xs selected).
Qed.

Print Assumptions two_prefixes.

From Robinson Require Import FiniteFold.
Lemma excludes_zero :
 @derives 0 [] (implication (Virtual.stopped Certificate.limit)
   (Statement.assertion Certificate.check 10 (Not (Eq (V 0) (N 0))))).
Proof.
 apply (Statement.from_stopped Certificate.check _ 0 (Certificate.fields 0) (Certificate.seed 0)).
 intros ar G b xs selected.
 apply implication_intro.
 eapply implication_elim; [exact (above_bound _ 1 0 (Nat.lt_0_succ 0)) |].
 exact (equality_replace _ _ (less_equal (numeral 1) (variable fzero))
   (Selected.registers xs 0) zero (here_rule _ _) (under _ _ _ (Certificate.cofinal G b xs selected 1))).
Qed.
Print Assumptions excludes_zero.
