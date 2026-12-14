(** A bounded witness for an original read that retains the sizes needed
    by the enclosing constructor. Both neutral and full reads have the
    same three fields and the same fixed witness bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticFusedResidentScriptBounds ArithmeticDevelopedReadTreeBudget
 ArithmeticDevelopedReadTreeNodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticHeadReadbackEnvelope ArithmeticTermTowerBounds
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticWitnessAssignments ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticFusedWindowTypeRead.
Module ArithmeticDevelopedReadTreeWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read. Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Definition result b K v n k u t:=ArithmeticBoundedQuantifierBlocks.exists_block 3(normal_bound K)
 (rec b(up_parameters 3 K)(up 3 v)(up 3 n)(up 3 k)(up 3 u)(up 3 t)(Var 2)(Var 1)(Var 0)).
Lemma fits_sub v t x f:subst_formula f(fits v t x)=fits(st f v)(st f t)(st f x).
Proof. unfold fits,ArithmeticDevelopedReadTreeBudget.base,ArithmeticPairEnvelope.envelope;cbn[subst_formula subst_term].
 rewrite ArithmeticCallSyntax.numeral_subst,ArithmeticHeadReadbackEnvelope.exponent_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma rec_ren b K v n k u t x h y f:rename_formula f(rec b K v n k u t x h y)=
 rec b(rename_parameters f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f x)(rn f h)(rn f y).
Proof. unfold rec;cbn[rename_formula];rewrite fact_rename,ArithmeticFusedResidentScriptBounds.read_ren,!ArithmeticDevelopedReadTreeBudget.fits_ren;reflexivity. Qed.
Lemma rec_sub b K v n k u t x h y f:subst_formula f(rec b K v n k u t x h y)=
 rec b(subst_parameters f K)(st f v)(st f n)(st f k)(st f u)(st f t)(st f x)(st f h)(st f y).
Proof. unfold rec;cbn[subst_formula];rewrite fact_subst,ArithmeticFusedResidentScriptBounds.read_sub,!fits_sub;reflexivity. Qed.
Lemma result_ren b K v n k u t f:rename_formula f(result b K v n k u t)=result b(rename_parameters f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,rec_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub b K v n k u t f:subst_formula f(result b K v n k u t)=result b(subst_parameters f K)(st f v)(st f n)(st f k)(st f u)(st f t).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,rec_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bound b K v n k u t:bounded(result b K v n k u t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold rec;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|]].
 apply bounded_and;[constructor|apply bounded_and;constructor]. Qed.
Theorem pack G b K v n k u t x d y (row:derives G(rec b K v n k u t x d y)):derives G(result b K v n k u t).
Proof.
 pose(rd:=and_left _ _ _ (and_right _ _ _ row)).
 pose(size:=fun j=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G(normal_table K)(Succ(normal_bound K))(ArithmeticNormalizedProgram.slot(op b))[n;x;d;y]j rd)).
 eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>nth i[y;d;x]Zero)).
 - intros [|[|[|i]]] idx;try lia;[exact(size 3)|exact(size 2)|exact(size 1)].
 - rewrite rec_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact row.
Qed.
Lemma use G b K v n k u t X (r:derives G(result b K v n k u t))
 (go:forall J f x d y,move G J f->derives J(rec b(rename_parameters f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)x d y)->derives J(rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ _ (Var 2)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Theorem compact G K v n k u t (r:derives G(result true K v n k u t)):derives G(ArithmeticFusedWindowTypeRead.result K n k u t).
Proof. eapply(use _ _ _ _ _ _ _ _ _ r);intros J f x d y more rec0;rewrite ArithmeticFusedWindowTypeRead.result_ren.
 eapply ArithmeticFusedWindowTypeRead.pack;eapply ArithmeticDevelopedReadTreeNodes.compact;exact rec0.
Qed.
End ArithmeticDevelopedReadTreeWitness.
Print Assumptions ArithmeticDevelopedReadTreeWitness.pack.
Print Assumptions ArithmeticDevelopedReadTreeWitness.compact.
