(** The exact remaining original rules at the guarded EA endpoint. *)
From Stdlib Require Import List.
From ManuscriptFinalCompletion Require Endpoint.
From ManuscriptFinalBeta Require Endpoint.
From ManuscriptAnnotatedEquality Require Fold.
From ManuscriptFormationGraph Require RuleGraph.
From PTSrk.SelfConsistency Require Import ArithmeticCutCheckerTrace.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic.
Theorem consistency_from_three
 (transitivity:Fold.branch RuleGraph.transitivity_rule)
 (product:Fold.branch RuleGraph.product_eq)
 (abstraction:Fold.branch RuleGraph.lambda_eq):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact(ManuscriptFinalCompletion.Endpoint.from_cases
 (ManuscriptFinalCompletion.Endpoint.Cases transitivity ManuscriptFinalBeta.Endpoint.beta product abstraction)). Qed.
Print Assumptions consistency_from_three.
