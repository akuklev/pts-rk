(** The local positive firing sentence. Both arities use the same physical
    application and the same literal one-conversion operator layout. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticFormulaScopes.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedFireClosed Require Matrix Registers.
From ManuscriptPricedFireOne Require Leaf Strong.
From ManuscriptPricedPositive Require Guards.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition extra(z:env)i:=z(Registers.arity+i).
Definition arity(signed:bool):=if signed then 65 else 62.
Definition step signed e a t d:=
 Imp(Matrix.input e a t)(Imp(Guards.layout a t d)(Imp(Guards.leaves(d 6)(d 8))(Guards.conclusion signed e a t d))).
Definition inference signed z:=step signed(Registers.banks z)(Registers.application z)(Registers.wires z)(extra z).
Definition sentence signed:=ArithmeticQuantifierBlocks.alls(arity signed)(inference signed Var).

Lemma apply_leaf G signed e a t d kind (input:derives G(Matrix.input e a t))(key:derives G(Guards.layout a t d))
 (tag:derives G(Leaf.leaf(d 6)kind(d 8))):derives G(Guards.conclusion signed e a t d).
Proof.
 destruct signed.
 - apply imp_intro.
   pose(edge:=here G(Guards.operator_input e a t d)).
   exact(Strong.from_hit _ e a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)(d 6)(d 7)kind(d 8)(d 9)(d 10)(d 11)
    (Matrix.unpack _ _ _ _(under _ _ _ input))(under _ _ _ key)(under _ _ _ tag)(and_left _ _ _ edge)(and_right _ _ _ edge)).
 - exact(Leaf.from_hit G e a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)(d 6)(d 7)kind(d 8)(Matrix.unpack _ _ _ _ input)key tag).
Qed.
Theorem construct G signed e a t d (input:derives G(Matrix.input e a t))(key:derives G(Guards.layout a t d))
 (tags:derives G(Guards.leaves(d 6)(d 8))):derives G(Guards.conclusion signed e a t d).
Proof.
 eapply(Guards.select _ _ _ _ tags);intros J lift kind actual.
 exact(apply_leaf J signed e a t d kind(lift _ input)(lift _ key)actual).
Qed.
Lemma deduction G signed z:derives G(inference signed z).
Proof.
 do 3 apply imp_intro;eapply construct;[apply under,under,here|apply under,here|apply here].
Qed.
Theorem universal signed:derives [] (sentence signed).
Proof. destruct signed;[do 65 apply all_intro|do 62 apply all_intro];apply deduction. Qed.
Theorem matrix signed z:bounded(inference signed z).
Proof.
 apply bounded_imp;[apply Matrix.small|]. apply bounded_imp;[apply bounded_eq|].
 apply bounded_imp;[apply bounded_or;[apply bounded_eq|apply bounded_or;apply bounded_eq]|apply Guards.conclusion_small].
Qed.
Lemma step_ren signed e a t d f:rename_formula f(step signed e a t d)=
 step signed(act f e)(act f a)(act f t)(act f d).
Proof. unfold step;change(Imp(rename_formula f(Matrix.input e a t))(Imp(rename_formula f(Guards.layout a t d))
 (Imp(rename_formula f(Guards.leaves(d 6)(d 8)))(rename_formula f(Guards.conclusion signed e a t d))))=
 Imp(Matrix.input(act f e)(act f a)(act f t))(Imp(Guards.layout(act f a)(act f t)(act f d))
 (Imp(Guards.leaves(act f d 6)(act f d 8))(Guards.conclusion signed(act f e)(act f a)(act f t)(act f d))))).
 rewrite Matrix.input_ren,Guards.layout_ren,Guards.leaves_ren,Guards.conclusion_ren;reflexivity.
Qed.
Theorem scoped signed:ArithmeticFormulaScopes.formula_scope 0(sentence signed).
Proof.
 apply(Registers.block_scope (arity signed) 0);rewrite Nat.add_0_r.
 apply(Registers.support _ (arity signed)(Registers.bump(arity signed)));[apply Registers.bump_fixed|].
 unfold inference;rewrite step_ren;destruct signed;reflexivity.
Qed.
Print Assumptions construct.
Print Assumptions universal.
Print Assumptions matrix.
Print Assumptions scoped.
