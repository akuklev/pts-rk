(** The literal 53-register EA sentence for a firing application. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes ArithmeticLogicalDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedOutcome Require Outcome.
From ManuscriptPricedDiagnostic Require Diagnostic.
From ManuscriptPricedReturn Require Judgment.
From ManuscriptPricedFireClosed Require Matrix Registers.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition inference (z:env):=let e:=Registers.banks z in let a:=Registers.application z in let t:=Registers.wires z in
 Imp(Matrix.input e a t)(Outcome.result e a t).
Definition sentence:=ArithmeticQuantifierBlocks.alls Registers.arity(inference Var).
Theorem matrix z:bounded(inference z).
Proof. apply bounded_imp;[apply Matrix.small|apply bounded_or;[apply Judgment.small|apply Diagnostic.small]]. Qed.
Theorem universal:derives nil sentence.
Proof. do 53 apply all_intro;apply imp_intro;apply Outcome.from_hit,Matrix.unpack,here. Qed.
Theorem scoped:ArithmeticFormulaScopes.formula_scope 0 sentence.
Proof.
 apply(Registers.block_scope 53 0);apply(Registers.support _ 53(Registers.bump 53));[apply Registers.bump_fixed|].
 unfold inference;cbn [rename_formula];rewrite Matrix.input_ren,Outcome.result_ren;reflexivity.
Qed.
Print Assumptions matrix.
Print Assumptions universal.
Print Assumptions scoped.
