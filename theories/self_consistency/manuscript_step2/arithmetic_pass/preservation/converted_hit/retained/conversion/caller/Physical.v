(** Only the physical pass input and the optional paid operator equation enter the universal sentences. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptPricedPositive Require Guards.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition step signed e a (t d:env) :=
 Imp (Matrix.input e a t) (Guards.conclusion signed e a t d).
Definition extra (z:env) (i:nat) :=
 match i with 9 => z 53 | 10 => z 54 | 11 => z 55 | _ => Zero end.
Definition arity(signed:bool) := if signed then 56 else Registers.arity.
Definition inference signed(z:env) := step signed (Registers.banks z)(Registers.application z)(Registers.wires z)(extra z).
Definition sentence signed := ArithmeticQuantifierBlocks.alls (arity signed) (inference signed Var).
Lemma step_ren signed e a t d f : rename_formula f(step signed e a t d) =
 step signed (act f e)(act f a)(act f t)(act f d).
Proof. unfold step;cbn [rename_formula];rewrite Matrix.input_ren,Guards.conclusion_ren;reflexivity. Qed.
Theorem matrix signed z : bounded(inference signed z).
Proof. apply bounded_imp;[apply Matrix.small|apply Guards.conclusion_small]. Qed.
Theorem scoped signed : ArithmeticFormulaScopes.formula_scope 0(sentence signed).
Proof.
 apply(Registers.block_scope (arity signed) 0);rewrite Nat.add_0_r.
 apply(Registers.support _ (arity signed)(Registers.bump(arity signed)));[apply Registers.bump_fixed|].
 unfold inference;rewrite step_ren;destruct signed;reflexivity.
Qed.
Print Assumptions matrix.
Print Assumptions scoped.
