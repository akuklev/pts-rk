From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From RankCountermodel Require Split Cofinal Eventual Certificate.
From ModelChoice Require Virtual Choice.
From TableHierarchy Require Language.
From ModelPacking Require Registers.
From SelectedModel Require Certificate Statement Selection Endpoint Arithmetic.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Local Abbreviation stop := (Virtual.stopped (Choice.law C.check 10)).
Local Abbreviation hv := (Hw.Syntax.All (Hw.Syntax.All
  (Theories.hierarchy_formula (Hw.Syntax.Var 0) (Hw.Syntax.Var 1)))).
Local Abbreviation ext := (Hw.Syntax.All (Hw.Syntax.All
  (Theories.extensionality_formula (Hw.Syntax.Var 0) (Hw.Syntax.Var 1)))).
Local Abbreviation interpret p := (Registers.later (TableHierarchy.Language.sentence p)).
Local Abbreviation at_choice p := (Statement.assertion C.check 10 p).

Lemma all_on_one_tuple k :
 @derives 0 [] (implication stop
   (at_choice (fold_right Both (Eq (N 0) (N 0))
      (map (fun p => interpret p)
        (hv :: ext :: map (fun i => Hw.Syntax.Ex (Theories.numeral i)) (seq 0 (S k))))))).
Proof. exact (Endpoint.shared k). Qed.

Lemma hierarchy_closed :
 @derives 0 [] (implication stop (at_choice (interpret hv))).
Proof. exact Endpoint.hierarchy. Qed.

Lemma exercised_at_actual_split :
 exists K, forall k, K < k -> Eventual.dne ->
  ~ Split.sat (Cofinal.code k) Split.origin RankCountermodel.Certificate.translated /\
  Split.sat (Cofinal.code k) Split.origin stop /\
  Split.sat (Cofinal.code k) Split.origin (at_choice (interpret hv)).
Proof. exact (proj2 (proj2 Endpoint.signed_retest)). Qed.

Lemma successor_side A : In A (Arithmetic.axioms C.limit) ->
  derives [] (implication (Virtual.closed (Choice.law C.check 10)) A).
Proof. exact (Selection.closed_arithmetic A). Qed.

Print Assumptions all_on_one_tuple.
Print Assumptions hierarchy_closed.
Print Assumptions exercised_at_actual_split.
Print Assumptions successor_side.
