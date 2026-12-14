(** Keep every field of the positive sentence in its original slot.
    Append the body's conversion source classifier and signed witness. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptPricedFireOne Require Leaf.
From ManuscriptPricedPositive Require Guards Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition layout (a t d:env) C cp:=Leaf.literal a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)
 (Shell.key C(d 5)(d 6)cp)(d 7).
Definition step signed e a t d C cp:=Imp(Matrix.input e a t)(Imp(layout a t d C cp)
 (Imp(Guards.leaves(d 6)(d 8))(Guards.conclusion signed e a t d))).
Definition start:=ManuscriptPricedPositive.Endpoint.arity.
Definition arity signed:=S(S(start signed)).
Definition inference signed(z:env):=step signed(Registers.banks z)(Registers.application z)(Registers.wires z)
 (ManuscriptPricedPositive.Endpoint.extra z)(z(start signed))(z(S(start signed))).
Definition sentence signed:=ArithmeticQuantifierBlocks.alls(arity signed)(inference signed Var).
Lemma layout_ren a t d C cp f:rename_formula f(layout a t d C cp)=layout(act f a)(act f t)(act f d)(rn f C)(rn f cp).
Proof. unfold layout;rewrite Leaf.literal_ren,Shell.key_ren;reflexivity. Qed.
Lemma step_ren signed e a t d C cp f:rename_formula f(step signed e a t d C cp)=
 step signed(act f e)(act f a)(act f t)(act f d)(rn f C)(rn f cp).
Proof.
 change(Imp(rename_formula f(Matrix.input e a t))(Imp(rename_formula f(layout a t d C cp))
 (Imp(rename_formula f(Guards.leaves(d 6)(d 8)))(rename_formula f(Guards.conclusion signed e a t d))))=
 step signed(act f e)(act f a)(act f t)(act f d)(rn f C)(rn f cp)).
 rewrite Matrix.input_ren,layout_ren,Guards.leaves_ren,Guards.conclusion_ren;reflexivity.
Qed.
Theorem matrix signed z:bounded(inference signed z).
Proof.
 apply bounded_imp;[apply Matrix.small|]. apply bounded_imp;[apply bounded_eq|].
 apply bounded_imp;[apply bounded_or;[apply bounded_eq|apply bounded_or;apply bounded_eq]|apply Guards.conclusion_small].
Qed.
Theorem scoped signed:ArithmeticFormulaScopes.formula_scope 0(sentence signed).
Proof.
 apply(Registers.block_scope(arity signed)0);rewrite Nat.add_0_r.
 apply(Registers.support _ (arity signed)(Registers.bump(arity signed)));[apply Registers.bump_fixed|].
 unfold inference;rewrite step_ren;destruct signed;reflexivity.
Qed.
Print Assumptions matrix.
Print Assumptions scoped.
