(** A bounded witness for the normal endpoint of a counted component
    read. Its shape and the counted path live in the same fixed tables
    before and after every registered insertion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFusedPathAnnotation
 ArithmeticWorkerBodyRankOneResult ArithmeticStandardProgram ArithmeticStandardOffsetSyntax ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicVectorClock
 ArithmeticFusedSymbolicOffsetTemplate ArithmeticDevelopedClassifierNormalPath ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax
 ArithmeticClauseRenaming ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses ArithmeticSubstitutionComposition.
Module ArithmeticDevelopedComponentRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation qs:=ArithmeticTypingOffsetParameters.subst_parameters. Local Abbreviation qu:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation shape:=ArithmeticFusedPathAnnotation.state.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation read:=ArithmeticStandardOffsetSyntax.source.
Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards. Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth.
Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot. Local Abbreviation value:=(ArithmeticFusedSymbolicVectorClock.value 6).
Definition point q w N H V T n t j z:=And(shape q w N H V T n z)(read(sp q)n t j z).
Lemma point_ren q w N H V T n t j z f:rename_formula f(point q w N H V T n t j z)=
 point(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f n)(rn f t)(rn f j)(rn f z).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticFusedPathAnnotation.state_ren,ArithmeticStandardOffsetSyntax.source_rename;reflexivity. Qed.
Lemma point_sub q w N H V T n t j z f:subst_formula f(point q w N H V T n t j z)=
 point(qs f q)(st f w)(st f N)(st f H)(st f V)(st f T)(st f n)(st f t)(st f j)(st f z).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticFusedPathAnnotation.state_sub,ArithmeticStandardOffsetSyntax.source_subst;reflexivity. Qed.
Definition reach q w N H V T n t j:=ArithmeticBoundedQuantifierBlocks.exists_block 1(code w)
 (point(qu 1 q)(up 1 w)(up 1 N)(up 1 H)(up 1 V)(up 1 T)(up 1 n)(up 1 t)(up 1 j)(Var 0)).
Lemma reach_ren q w N H V T n t j f:rename_formula f(reach q w N H V T n t j)=
 reach(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f n)(rn f t)(rn f j).
Proof. unfold reach;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticWorkerBodyRankOneResult.code_rename,point_ren,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma reach_sub q w N H V T n t j f:subst_formula f(reach q w N H V T n t j)=
 reach(qs f q)(st f w)(st f N)(st f H)(st f V)(st f T)(st f n)(st f t)(st f j).
Proof. unfold reach;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticWorkerBodyRankOneResult.code_subst,point_sub,ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma small q w N H V T n t j:bounded(reach q w N H V T n t j).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[apply ArithmeticFusedPathAnnotation.state_bounded|apply ArithmeticStandardProgram.fact_bounded]. Qed.
Definition store G q w N H V T n t j z(p:derives G(point q w N H V T n t j z)):derives G(reach q w N H V T n t j).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 1(code w)_ (fun _=>z));[intros;exact(and_right _ _ _ (and_right _ _ _ (and_left _ _ _ p)))|].
 rewrite point_sub,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact p. Qed.
Definition open_read G q w N H V T n t j target (old:derives G(reach q w N H V T n t j))
 (go:forall J f z,mv G J f->derives J(point(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f n)(rn f t)(rn f j)z)->derives J(rename_formula f target)):derives G target.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1(code w));[|exact old];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Definition template c q w N H V T j:=reach(qu 6 q)(up 6 w)(up 6 N)(up 6 H)(up 6 V)(up 6 T)(dep c(Var 0))(Var(slot c))(up 6 j).
Lemma eval c q w N H V T j f s:value(template c q w N H V T j)(rr f Var)s=
 reach(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(dep c(s 0))(s(slot c))(rn f j).
Proof. unfold value,template;rewrite reach_sub,ArithmeticFusedSymbolicOffsetTemplate.offset,!ArithmeticFusedSymbolicOffsetTemplate.tail;destruct c;reflexivity. Qed.
Lemma eval0 c q w N H V T j s:value(template c q w N H V T j)Var s=reach q w N H V T(dep c(s 0))(s(slot c))j.
Proof. pose proof(eval c q w N H V T j(fun i=>i)s)as v.
 assert(e:qr(fun i=>i)q=q)by(unfold qr,ArithmeticTypingOffsetParameters.rename_parameters;rewrite <-(ArithmeticTypingOffsetParameters.map_parameters_identity q)at 2;apply ArithmeticTypingOffsetParameters.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite e,!ArithmeticClauseRenaming.term_identity in v;exact v. Qed.
End ArithmeticDevelopedComponentRead.
