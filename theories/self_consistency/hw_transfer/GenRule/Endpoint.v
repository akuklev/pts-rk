(** The strengthened successor branch uses the same fixed arithmetic cut at
    every formula. All newly quantified values are object-language variables. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual Choice.
From Algebraic Require Selection.
From ClosedCut Require Stopped Carrier Pair.
From ClosedGen Require Physical.
From GenRule Require Environment Binder Rule.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation L := Selection.law.

Theorem generalization I d p :
 @derives 0 [] (implication(Virtual.closed Stopped.law)
   (implication(Rule.valid L I empty (S d) p)(Rule.valid L I empty d (Hw.Syntax.All p)))).
Proof. apply implication_intro,Rule.generalize,here_rule. Qed.

Theorem empty_word {n} G : @derives n G (Environment.word L 0 zero).
Proof. apply conjunction_intro;[apply Carrier.zero_member,Choice.standard|apply equality_refl]. Qed.

Theorem two_values {n} G (x y:term n) (cl:derives G(Virtual.closed Stopped.law))
 (first:derives G(Physical.guard L x))(second:derives G(Physical.guard L y)) :
 derives G(Environment.word L 2 (Pair.cons y(Pair.cons x zero))).
Proof. apply Environment.push;[exact cl|exact second|].
 apply Environment.push;[exact cl|exact first|apply empty_word]. Qed.

Print Assumptions generalization.
Print Assumptions two_values.
