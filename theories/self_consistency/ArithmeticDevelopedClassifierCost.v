(** The two carriers of a freshly purchased classifier and the common bound
    on its table witnesses, measured from the two carriers of the input. *)
From Stdlib Require Import Lia.
From Ltac2 Require Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
  ArithmeticTypedModelSyntax ArithmeticTypingShiftModelLimits ArithmeticTypingShiftSetup
  ArithmeticSelectedStampPrefixSupply ArithmeticGreedyClassifierGrades
  ArithmeticDevelopedTermCost ArithmeticDevelopedClassifierTables.

Module ArithmeticDevelopedClassifierCost.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation bill := ArithmeticDevelopedClassifierTables.bill.
Local Abbreviation profile := ArithmeticDevelopedTermCost.profile.
Local Definition template := HereditaryNormalParameters (Var 0) (Var 1) Zero Zero Zero Zero Zero Zero.
Local Definition inputs P i := match i with 0 => syntax_bound P | _ => normal_bound P end.

Local Lemma input_bill P : subst_term (inputs P) (bill template) = bill P.
Proof.
  unfold ArithmeticDevelopedClassifierTables.bill, ArithmeticDevelopedClassifierTables.head,
    ArithmeticSelectedStampPrefixSupply.headroom, ArithmeticGreedyClassifierGrades.footprint.
  cbn [subst_term ArithmeticTypingShiftSetup.out_bound ArithmeticTypingShiftSetup.out_aux_bound
    ArithmeticTypingShiftModelLimits.instance].
  rewrite ArithmeticTypingShiftModelLimits.output_limit_subst, ArithmeticTypingShiftModelLimits.typing_limit_subst.
  reflexivity.
Qed.

Local Lemma syntax_cost : profile (ArithmeticTypedModelSyntax.syntax_limit (bill template)) = (3,121).
Proof. ltac2:(ArithmeticDevelopedTermCost.certify ()). Qed.
Local Lemma normal_cost : profile (ArithmeticTypedModelSyntax.normal_limit (bill template)) = (3,121).
Proof. ltac2:(ArithmeticDevelopedTermCost.certify ()). Qed.
Local Lemma storage_cost : profile (ArithmeticTypedModelSyntax.storage (bill template)) = (4,125).
Proof. ltac2:(ArithmeticDevelopedTermCost.certify ()). Qed.

Section Bounds.
Context (G : list formula) (P : parameters) (w : term)
  (syntax_paid : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound P) w))
  (normal_paid : derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound P) w)).
Local Lemma inputs_paid i : derives G (Le (inputs P i) w).
Proof. destruct i; assumption. Qed.

Theorem syntax_bound : derives G (Le (ArithmeticTypedModelSyntax.syntax_limit (bill P)) (iterate 11 w)).
Proof.
  pose proof (ArithmeticDevelopedTermCost.expression_bound _ _ _ syntax_cost ltac:(lia) G _ w inputs_paid) as H.
  rewrite ArithmeticTypedModelSyntax.syntax_limit_subst, input_bill in H. exact H.
Qed.
Theorem normal_bound : derives G (Le (ArithmeticTypedModelSyntax.normal_limit (bill P)) (iterate 11 w)).
Proof.
  pose proof (ArithmeticDevelopedTermCost.expression_bound _ _ _ normal_cost ltac:(lia) G _ w inputs_paid) as H.
  rewrite ArithmeticTypedModelSyntax.normal_limit_subst, input_bill in H. exact H.
Qed.
Theorem storage_bound : derives G (Le (ArithmeticTypedModelSyntax.storage (bill P)) (iterate 12 w)).
Proof.
  pose proof (ArithmeticDevelopedTermCost.expression_bound _ _ _ storage_cost ltac:(lia) G _ w inputs_paid) as H.
  rewrite ArithmeticTypedModelSyntax.storage_subst, input_bill in H. exact H.
Qed.
Corollary bill_bound : derives G (Le (bill P) (iterate 11 w)).
Proof. eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticTypedModelSyntax.syntax_cover | exact syntax_bound]. Qed.
End Bounds.
End ArithmeticDevelopedClassifierCost.
Print Assumptions ArithmeticDevelopedClassifierCost.syntax_bound.
Print Assumptions ArithmeticDevelopedClassifierCost.normal_bound.
Print Assumptions ArithmeticDevelopedClassifierCost.storage_bound.
Print Assumptions ArithmeticDevelopedClassifierCost.bill_bound.
