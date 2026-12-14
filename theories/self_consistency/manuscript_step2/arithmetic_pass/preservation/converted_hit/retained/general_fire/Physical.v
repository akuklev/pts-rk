(** The old abstraction's body belongs to a bounded class of input keys.
    No register counts the retained binders. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptPricedPositive Require Guards Endpoint.
From ManuscriptRetainedDomain Require Domain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition step signed e a t d :=
 Imp (Matrix.input e a t) (Imp (Guards.layout a t d)
  (Imp (Domain.good (d 8) (d 6)) (Guards.conclusion signed e a t d))).
Definition inference signed z := step signed (Registers.banks z) (Registers.application z) (Registers.wires z)
 (ManuscriptPricedPositive.Endpoint.extra z).
Definition sentence signed := ArithmeticQuantifierBlocks.alls (ManuscriptPricedPositive.Endpoint.arity signed) (inference signed Var).

Lemma step_ren signed e a t d f :
 rename_formula f (step signed e a t d) = step signed (act f e) (act f a) (act f t) (act f d).
Proof.
 change (Imp (rename_formula f (Matrix.input e a t)) (Imp (rename_formula f (Guards.layout a t d))
  (Imp (rename_formula f (Domain.good (d 8) (d 6))) (rename_formula f (Guards.conclusion signed e a t d)))) =
  step signed (act f e) (act f a) (act f t) (act f d)).
 rewrite Matrix.input_ren,Guards.layout_ren,Domain.good_ren,Guards.conclusion_ren; reflexivity.
Qed.
Theorem matrix signed z : bounded (inference signed z).
Proof.
 apply bounded_imp; [apply Matrix.small|]. apply bounded_imp; [apply bounded_eq|].
 apply bounded_imp; [apply Domain.small|apply Guards.conclusion_small].
Qed.
Theorem scoped signed : ArithmeticFormulaScopes.formula_scope 0 (sentence signed).
Proof.
 apply (Registers.block_scope (ManuscriptPricedPositive.Endpoint.arity signed) 0); rewrite Nat.add_0_r.
 apply (Registers.support _ (ManuscriptPricedPositive.Endpoint.arity signed)
  (Registers.bump (ManuscriptPricedPositive.Endpoint.arity signed))); [apply Registers.bump_fixed|].
 unfold inference; rewrite step_ren; destruct signed; reflexivity.
Qed.
Print Assumptions matrix.
Print Assumptions scoped.
