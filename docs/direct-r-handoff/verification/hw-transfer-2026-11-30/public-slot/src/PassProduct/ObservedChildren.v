From SubstitutionBinders Require Import Ops.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassNodeAgreement ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax ArithmeticFormulaActions ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation pi := (binary TPi).
Local Abbreviation rn := rename_term.
Lemma replace_output G p n t u u' (e:derives G (Eq u u')) (h:derives G (obs p n t u)):
 derives G (obs p n t u').
Proof.
 pose proof (eq_subst G u u' (obs (ren Datatypes.S p) (shift_term n) (shift_term t) (Var 0))) as move.
 unfold inst in move; rewrite !obs_subst in move; cbn [subst_term replace_zero] in move;
 rewrite !instantiate_shift_term in move.
 rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext _ p _ _ _ (fun j => instantiate_shift_term u (p j))),
         (ArithmeticParallelPassUniquenessSyntax.obs_ext _ p _ _ _ (fun j => instantiate_shift_term u' (p j))) in move.
 exact (move e h).
Qed.

Theorem product G p n A B A' B'
 (view:derives G (ArithmeticParallelPassViewSyntax.view p ArithmeticBinaryConstructors.PiNode n A B (pi A' B'))):
 derives G (And (obs p n A A') (obs p (Succ n) B B')).
Proof.
 eapply ArithmeticParallelPassNodeAgreement.open_view; [exact view|].
 intros J f mv x y details.
 pose proof (and_right _ _ _ (and_right _ _ _ details)) as out.
 change (derives J (Eq (rn f (pi A' B')) (pi x y))) in out.
 rewrite ArithmeticBinaryConstructors.binary_rename in out.
 cbn [rename_formula]; rewrite !obs_rename; cbn [rename_term].
 apply and_intro.
 - eapply replace_output; [apply symmetry; exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ out)|exact (and_left _ _ _ details)].
 - eapply replace_output; [apply symmetry; exact (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ out)|exact (and_left _ _ _ (and_right _ _ _ details))].
Qed.
Print Assumptions product.
