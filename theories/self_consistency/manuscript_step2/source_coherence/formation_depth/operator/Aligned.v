From Stdlib Require Import Lists.List.
From ManuscriptFormationOperator Require Abstraction.
From ManuscriptFormationGraph Require ProductRows Application.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Definition halves G A B (h:derives G(And A B)):=(and_left _ _ _ h,and_right _ _ _ h).
Theorem retarget G W R V H d D A B x C L T p
 (ed:derives G(Eq d x))(ec:derives G(Eq D C))(ea:derives G(Eq A L))(eb:derives G(Eq B T))
 (src:derives G(Abstraction.goal W R V H d D A B p)):derives G(Abstraction.goal W R V H x C L T p).
Proof.
 eapply(ProductRows.take _ _ _ src);intros J f w m data;rewrite Abstraction.goal_ren.
 apply(ProductRows.put J _ w).
 unfold ProductRows.data in *;cbn [ArithmeticClauseInvariant.formulas]in data|-*.
 destruct (halves _ _ _ data) as [num t0].
 destruct (halves _ _ _ t0) as [succ t1].
 destruct (halves _ _ _ t1) as [low t2].
 destruct (halves _ _ _ t2) as [high t3].
 destruct (halves _ _ _ t3) as [dom t4].
 destruct (halves _ _ _ t4) as [fam clocks].
 apply and_intro;[eapply two_equal;[exact(m _ ed)|apply eq_reflexivity|exact num]|].
 apply and_intro;[exact succ|apply and_intro;[exact low|apply and_intro;[exact high|]]].
 apply and_intro;[eapply two_equal;[apply eq_reflexivity| |exact dom]|].
 - apply ArithmeticTypedSourceApplicationRules.tj_equal;[exact(m _ ed)|exact(m _ ec)|exact(m _ ea)|apply eq_reflexivity].
 - apply and_intro;[eapply two_equal;[apply eq_reflexivity| |exact fam]|exact clocks].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity| |exact(m _ eb)|apply eq_reflexivity].
   apply ArithmeticBinaryConstructors.binary_equal;[exact(m _ ec)|exact(m _ ea)].
Qed.
