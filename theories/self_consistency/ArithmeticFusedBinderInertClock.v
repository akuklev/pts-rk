(** An original product-typed neutral either pays for the next call or has
    a variable-headed substituted image. Quantification includes both
    product components, since they may be larger than the operator. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductClock
 ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticCallSyntax ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticRankStampNodes ArithmeticNeutralSpineGrade ArithmeticBinaryConstructors ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticFormulaActions ArithmeticContextInsertionSyntax ArithmeticFusedOccurrenceCopySpineClosed.
Module ArithmeticFusedBinderInertClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation non t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation coef:=ArithmeticNeutralSpineGrade.priced. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation pi:=(binary TPi). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Definition input Q K N n C k u j t A B x:=And(Le j(low Q))(And(obs Q N j(Succ n)C t(pi A B))(And(non t)(raw K k u t x))).
Definition answer M n C rank D A B x:=Or(coef M rank(Succ n)C(pi A B))(inert D x).
Definition test Q K N M n C k u rank D j t A B x:=Imp(input Q K N n C k u j t A B x)(Imp(Le x D)(answer M n C rank D A B x)).
Definition bound Q K:=Add(normal_bound Q)(syntax_bound K).
Definition row Q K N M n C k u rank D j:=alls 4(bound Q K)(test(up_parameters 4 Q)(up_parameters 4 K)(up_parameters 4 N)(up_parameters 4 M)
 (up 4 n)(up 4 C)(up 4 k)(up 4 u)(up 4 rank)(up 4 D)(up 4 j)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property Q K N M n C k u rank D:=row(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(rename_parameters S M)
 (shift_term n)(shift_term C)(shift_term k)(shift_term u)(shift_term rank)(shift_term D)(Var 0).
Lemma input_ren Q K N n C k u j t A B x f:rename_formula f(input Q K N n C k u j t A B x)=
 input(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rn f n)(rn f C)(rn f k)(rn f u)(rn f j)(rn f t)(rn f A)(rn f B)(rn f x).
Proof. unfold input,Not;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename,fact_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma answer_ren M n C rank D A B x f:rename_formula f(answer M n C rank D A B x)=answer(rename_parameters f M)(rn f n)(rn f C)(rn f rank)(rn f D)(rn f A)(rn f B)(rn f x).
Proof. unfold answer;cbn[rename_formula];rewrite ArithmeticNeutralSpineGrade.priced_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;reflexivity. Qed.
Lemma test_ren Q K N M n C k u rank D j t A B x f:rename_formula f(test Q K N M n C k u rank D j t A B x)=
 test(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)(rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)(rn f j)(rn f t)(rn f A)(rn f B)(rn f x).
Proof. unfold test;cbn[rename_formula];rewrite input_ren,answer_ren;reflexivity. Qed.
Lemma test_sub Q K N M n C k u rank D j t A B x f:subst_formula f(test Q K N M n C k u rank D j t A B x)=
 test(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(subst_parameters f M)(st f n)(st f C)(st f k)(st f u)(st f rank)(st f D)(st f j)(st f t)(st f A)(st f B)(st f x).
Proof. unfold test,input,answer,obs,Not,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query,ArithmeticNormalizedFacts.fact;cbn[subst_formula];
 rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst,
 ArithmeticTypedEnvironmentSyntax.lambda_subst,fact_subst,ArithmeticNeutralSpineGrade.priced_sub,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub;
 cbn[map];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma row_ren Q K N M n C k u rank D j f:rename_formula f(row Q K N M n C k u rank D j)=
 row(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)(rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)(rn f j).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub Q K N M n C k u rank D j f:subst_formula f(row Q K N M n C k u rank D j)=
 row(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(subst_parameters f M)(st f n)(st f C)(st f k)(st f u)(st f rank)(st f D)(st f j).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_row Q K N M n C k u rank D j:inst j(property Q K N M n C k u rank D)=row Q K N M n C k u rank D j.
Proof. unfold inst,property;rewrite row_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma bounded_row Q K N M n C k u rank D j:bounded(row Q K N M n C k u rank D j).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold test,input,answer,Not,coef,obs;
 repeat first[apply ArithmeticTypedEnvironmentSyntax.classified_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|
 apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply fact_bounded|
 apply bounded_eq|apply bounded_le|apply bounded_and|apply bounded_or|apply bounded_imp|constructor]. Qed.
Definition use G Q K N M n C k u rank D j t A B x (rows:derives G(row Q K N M n C k u rank D j))(req:derives G(input Q K N n C k u j t A B x))(room:derives G(Le x D)):
 derives G(answer M n C rank D A B x).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ req)). pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ req))).
 pose(q:=ArithmeticAdditionCancellation.extend_right G(normal_bound Q)(syntax_bound K)).
 pose(prod:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 typed)q).
 pose(sl:=fun h=>nth h[x;B;A;t]Zero).
 assert(fits:forall h,h<4->derives G(Le(sl h)(bound Q K))).
 { intros [|[|[|[|h]]]] hi;cbn[sl nth];try lia.
   - eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _(field_bound _ _ _ Substitute[k;u;t;x]3 sub))|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact prod].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact prod].
   - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)q). }
 pose proof(ArithmeticUniversalBlocks.assigned 4 G _ _ sl fits rows)as out.
 rewrite test_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in out;exact(imp_elim _ _ _ (imp_elim _ _ _ out req)room).
Qed.
Definition intro G Q K N M n C k u rank D j
 (go:forall J f t A B x,mv G J f->derives J(input(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rn f n)(rn f C)(rn f k)(rn f u)(rn f j)t A B x)->derives J(Le x(rn f D))->
 derives J(answer(rename_parameters f M)(rn f n)(rn f C)(rn f rank)(rn f D)A B x)):derives G(row Q K N M n C k u rank D j).
Proof. unfold row;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply(go _ (fun i=>4+i)(Var 3)(Var 2)(Var 1)(Var 0));[intros Y h;apply under,under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply under,here|apply here]. Qed.
Theorem induction G Q K N M n C k u rank D
 (step:forall J f j,mv G J f->derives J(row(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)
 (rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)j)->derives J(row(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)
 (rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)(Succ j))):derives G(All(property Q K N M n C k u rank D)).
Proof.
 apply ArithmeticOrderDeductions.induct;[apply bounded_row|rewrite inst_row|].
 - apply intro;intros J f t A B x m req room;apply false_elim.
   pose(old:=and_left _ _ _ (and_right _ _ _ req));eapply ArithmeticTypingRowDescent.no_row;
   [exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))|exact(and_right _ _ _ old)].
 - unfold property at 2;rewrite row_sub,!ArithmeticFusedPathDeclarationProductClock.hn,!next_shift.
   apply all_intro,imp_intro;eapply(step _ S(Var 0));[intros Y h;apply under,renaming;exact h|apply here].
Qed.
End ArithmeticFusedBinderInertClock.
Print Assumptions ArithmeticFusedBinderInertClock.induction.
