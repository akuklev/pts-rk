(** The 53-register conclusion on the literal firing frame. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes ArithmeticLogicalDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptRetainedDispatch Require Site Dispatch.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition inference (z:env):=let e:=Registers.banks z in let a:=Registers.application z in let t:=Registers.wires z in
 Imp(Matrix.input e a t)(Dispatch.result e a t).
Definition sentence:=ArithmeticQuantifierBlocks.alls Registers.arity(inference Var).
Theorem matrix z:bounded(inference z).
Proof. apply bounded_imp;[apply Matrix.small|apply Site.small]. Qed.
Theorem universal:derives nil sentence.
Proof. do 53 apply all_intro;apply imp_intro;apply Dispatch.from_hit,Matrix.unpack,here. Qed.
Theorem scoped:ArithmeticFormulaScopes.formula_scope 0 sentence.
Proof.
 apply(Registers.block_scope 53 0);apply(Registers.support _ 53(Registers.bump 53));[apply Registers.bump_fixed|].
 unfold inference;cbn [rename_formula];rewrite Matrix.input_ren,Site.result_ren;reflexivity.
Qed.
Print Assumptions matrix.
Print Assumptions universal.
Print Assumptions scoped.
