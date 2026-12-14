(** The currently shifted operand has its own raw and six-rule tables. Both
    have the width at the current cutoff in the sampled tower. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticBoundedHornOperator
 ArithmeticRelativeHornSyntax ArithmeticBoundedDigits.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require OperandDonor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition state z F n k u w b r h :=
 And(selected OperandDonor.stride z k b)(And(Le b(maximum z))(And(Le F b)
 (And(model b r(Succ b))(And(TypingProgram.model b r(Succ b)h)(erases b h n u w))))).
Lemma state_ren z F n k u w b r h f:rename_formula f(state z F n k u w b r h)=
 state(map_window(rn f)z)(rn f F)(rn f n)(rn f k)(rn f u)(rn f w)(rn f b)(rn f r)(rn f h).
Proof. unfold state;cbn [rename_formula];rewrite selected_ren,model_rename,model_ren,erases_ren;reflexivity. Qed.
Lemma state_sub z F n k u w b r h s:subst_formula s(state z F n k u w b r h)=
 state(map_window(st s)z)(st s F)(st s n)(st s k)(st s u)(st s w)(st s b)(st s r)(st s h).
Proof. unfold state,TypingProgram.model,model,erases;cbn [subst_formula];rewrite selected_sub,!ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,ArithmeticHornModelSubstitution.original_operator_subst,fact_subst;reflexivity. Qed.
Definition current G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_left _ _ _ d.
Definition below G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_left _ _ _ (and_right _ _ _ d).
Definition include_raw G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_left _ _ _(and_right _ _ _(and_right _ _ _ d)).
Definition raw G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ d))).
Definition six G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ d)))).
Definition operand G z F n k u w b r h (d:derives G(state z F n k u w b r h)):=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ d)))).

Lemma small z F n k u w b r h : bounded(state z F n k u w b r h).
Proof.
 apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|].
 apply bounded_and;[constructor|]. apply bounded_and;[constructor|].
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|apply fact_bounded].
Qed.
Print Assumptions small.
