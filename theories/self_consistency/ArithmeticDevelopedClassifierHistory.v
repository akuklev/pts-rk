(** At every physical argument vertex the four bounded witnesses carry
    the actual joint offset history from the original classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticStandardProgram ArithmeticWorkerBodyRankOneResult ArithmeticBoundedTermNodes
 ArithmeticWorkerBodySortSupport ArithmeticFusedPathAnnotation ArithmeticFusedIndexedApplicationSquare ArithmeticDevelopedPrefixState ArithmeticDevelopedParametricOffsets
 ArithmeticFusedSymbolicVectorClock ArithmeticStandardOffsetSetup ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedPrefixWitness ArithmeticDevelopedPrefixAdvance
 ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.
Module ArithmeticDevelopedClassifierHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation fs:=(nat->term). Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation pi:=(binary TPi). Local Abbreviation shape:=ArithmeticFusedPathAnnotation.shape.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation wid:=ArithmeticFusedIndexedApplicationSquare.width.
Local Abbreviation walk:=ArithmeticStandardProgram.fact. Local Abbreviation state:=ArithmeticDevelopedPrefixState.state.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards. Local Abbreviation edge_size:=ArithmeticTypingOffsetParameters.offset_bound.

Local Abbreviation path:=ArithmeticDevelopedClassifierOffsets.path. Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex.
Definition tables q w N H V T j root(i:nat):=match i with
 |11=>ArithmeticTypingOffsetParameters.offset_table q|12=>root|_=>ArithmeticDevelopedPrefixWitness.tables q w N H V T j i end.
Definition point(z:fs)n t(s:fs):=And(ArithmeticDevelopedPrefixWitness.point z n t s)
 (path(z 10)(z 11)(z 12)(vertex n t(s 0)(s 1)(s 2)(s 3))).
Definition witness (z:fs)n t:=block 4(z 10)(point(ren(fun i=>4+i)z)(up 4 n)(up 4 t)Var).
Definition template:=witness Var(Var 13)(Var 14).
Lemma point_ext z v n t s a(E:forall i,i<13->z i=v i)(F:forall i,i<4->s i=a i):point z n t s=point v n t a.
Proof. unfold point;f_equal;[apply ArithmeticDevelopedPrefixWitness.point_ext;[intros;apply E;lia|exact F]|repeat rewrite E by lia;repeat rewrite F by lia;reflexivity]. Qed.
Lemma point_sub z n t s f:subst_formula f(point z n t s)=point(sub f z)(st f n)(st f t)(sub f s).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticDevelopedPrefixWitness.point_sub,ArithmeticDevelopedClassifierOffsets.path_sub,ArithmeticDevelopedClassifierOffsets.vertex_sub;reflexivity. Qed.
Lemma point_ren z n t s f:rename_formula f(point z n t s)=point(ren f z)(rn f n)(rn f t)(ren f s).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticDevelopedPrefixWitness.point_ren,ArithmeticDevelopedClassifierOffsets.path_ren,ArithmeticDevelopedClassifierOffsets.vertex_ren;reflexivity. Qed.
Lemma witness_ext z v n t(E:forall i,i<13->z i=v i):witness z n t=witness v n t.
Proof. unfold witness;rewrite E by lia;f_equal;apply point_ext;[intros i lt;unfold ren;rewrite E by lia;reflexivity|reflexivity]. Qed.
Lemma witness_sub z n t f:subst_formula f(witness z n t)=witness(sub f z)(st f n)(st f t).
Proof. unfold witness;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext.
 - intros;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros;apply ArithmeticGroundHornSyntax.lifts_before;assumption.
Qed.
Lemma witness_ren z n t f:rename_formula f(witness z n t)=witness(ren f z)(rn f n)(rn f t).
Proof. unfold witness;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext.
 - intros;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;assumption.
Qed.
Lemma value z n t l:ArithmeticDevelopedParametricOffsets.entry 13 template z n t l=witness z n t.
Proof. unfold ArithmeticDevelopedParametricOffsets.entry,ArithmeticFusedSymbolicVectorClock.value,template;rewrite witness_sub;apply witness_ext.
 intros i b;unfold sub;cbn[subst_term];unfold ArithmeticFusedSymbolicVectorClock.assignment;rewrite (proj2 (PeanoNat.Nat.ltb_lt i 13) b);reflexivity. Qed.

Lemma small:bounded template.
Proof. unfold template,witness,point;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[|apply ArithmeticDevelopedClassifierOffsets.small].
 unfold ArithmeticDevelopedPrefixWitness.point,ArithmeticDevelopedPrefixWitness.priced,shape;
 repeat first[apply fact_bounded|apply ArithmeticStandardProgram.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded|apply ArithmeticWorkerBodySortSupport.fact_bounded|apply bounded_le|apply bounded_and]. Qed.
Definition pack G z n t s (paid:forall i,i<4->derives G(Le(s i)(z 10)))(data:derives G(point z n t s)):derives G(witness z n t).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses G 4(z 10)_ s paid);rewrite point_sub,!ArithmeticLocalAssignments.assign_up.
 erewrite point_ext;[exact data|intros;apply ArithmeticLocalAssignments.assign_up|intros;apply ArithmeticLocalAssignments.assign_before;assumption].
Qed.
Definition open_witness G z n t target (W:derives G(witness z n t))
 (go:forall J f s,ArithmeticSourceModelWitnesses.extends G J f->derives J(point(ren f z)(rn f n)(rn f t)s)->derives J(rename_formula f target)):derives G target.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 4(z 10));[|exact W];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>4+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Lemma tables_ren q w N H V T j root f i:rn f(tables q w N H V T j root i)=
 tables(ArithmeticTypingOffsetParameters.rename_parameters f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)(rn f root)i.
Proof. do 13(destruct i as [|i];[reflexivity|]);destruct i;reflexivity. Qed.
Lemma as_state q w N H V T j root n t s:point(tables q w N H V T j root)n t s=
 And(state q w N H V T n t(s 0)(s 1)(s 2)(s 3)j)
 (path(edge_size q)(ArithmeticTypingOffsetParameters.offset_table q)root(vertex n t(s 0)(s 1)(s 2)(s 3))).
Proof. reflexivity. Qed.
End ArithmeticDevelopedClassifierHistory.
