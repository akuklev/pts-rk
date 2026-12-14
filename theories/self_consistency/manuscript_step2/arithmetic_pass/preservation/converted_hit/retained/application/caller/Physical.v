(** The operator test follows conversions to the principal abstraction.
    The body test follows the abstraction child and both application children.
    The two tests share the body key and the processed operator carrier. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes
 ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptPricedPositive Require Guards.
From ManuscriptRetainedOperator Require Ends.
From ManuscriptApplicationDomain Require Domain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation sh := shift_term.

Definition eligible c := BEx c (And (Ends.at_ (sh c) (sh c) (Var 0))
                                    (Domain.good (sh c) (Var 0))).
Lemma eligible_ren c f:rename_formula f(eligible c)=eligible(rn f c).
Proof. unfold eligible,BEx;cbn [rename_formula];rewrite Ends.at_ren,Domain.good_ren,ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma open_body G c Z (body:derives G(eligible c))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall k,
   derives J(Ends.at_(rn f c)(rn f c)k)->derives J(Domain.good(rn f c)k)->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact body|].
 apply(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0));
 [eapply and_left|eapply and_right];eapply and_right;apply here.
Qed.

Definition step signed e a (t d:env) :=
 Imp (Matrix.input e a t) (Imp (eligible(t 11)) (Guards.conclusion signed e a t d)).
(** The shared signed conclusion reads only slots 9, 10 and 11. *)
Definition extra (z:env) := fields (repeat Zero 9 ++ [z 53;z 54;z 55]) (fun _=>Zero).
Definition arity(signed:bool) := if signed then 56 else 53.
Definition inference signed(z:env) := step signed (Registers.banks z)(Registers.application z)(Registers.wires z)(extra z).
Definition sentence signed := ArithmeticQuantifierBlocks.alls (arity signed) (inference signed Var).
Lemma step_ren signed e a t d f : rename_formula f(step signed e a t d) =
 step signed (act f e)(act f a)(act f t)(act f d).
Proof. unfold step;cbn [rename_formula];rewrite Matrix.input_ren,eligible_ren,Guards.conclusion_ren;reflexivity. Qed.
Theorem matrix signed z : bounded(inference signed z).
Proof. apply bounded_imp;[apply Matrix.small|apply bounded_imp;[apply bounded_ex,bounded_and;[apply Ends.small|apply Domain.small]|apply Guards.conclusion_small]]. Qed.
Theorem scoped signed : ArithmeticFormulaScopes.formula_scope 0(sentence signed).
Proof.
 apply(Registers.block_scope (arity signed) 0);rewrite Nat.add_0_r.
 apply(Registers.support _ (arity signed)(Registers.bump(arity signed)));[apply Registers.bump_fixed|].
 unfold inference;rewrite step_ren;destruct signed;reflexivity.
Qed.
Print Assumptions open_body.
Print Assumptions matrix.
Print Assumptions scoped.
