(** The induction predicate exposes four bounded syntactic images. Its
    remaining parameters are the two shape observers and the fixed
    syntax and standard tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticStandardProgram ArithmeticWorkerBodyRankOneResult ArithmeticBoundedTermNodes
 ArithmeticWorkerBodySortSupport ArithmeticFusedPathAnnotation ArithmeticFusedIndexedApplicationSquare ArithmeticDevelopedPrefixState ArithmeticDevelopedParametricOffsets
 ArithmeticFusedSymbolicVectorClock ArithmeticStandardOffsetSetup ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseRenaming
 ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.
Module ArithmeticDevelopedPrefixWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation fs:=(nat->term). Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation pi:=(binary TPi). Local Abbreviation shape:=ArithmeticFusedPathAnnotation.shape.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation wid:=ArithmeticFusedIndexedApplicationSquare.width.
Local Abbreviation walk:=ArithmeticStandardProgram.fact. Local Abbreviation state:=ArithmeticDevelopedPrefixState.state.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards. Local Abbreviation edge_size:=ArithmeticTypingOffsetParameters.offset_bound.
Definition tables q w N H V T j(i:nat):=nth i[w;N;H;V;T;ArithmeticTypingOffsetParameters.src_original q;ArithmeticTypingOffsetParameters.src_bound q;
 ArithmeticStandardOffsetSetup.old_standard_bound(sp q);ArithmeticStandardOffsetSetup.old_standard_table(sp q);j;edge_size q]Zero.
Local Abbreviation scope z n t:=(fact(z 5)(Succ(z 6))Scope[n;t]).
Definition priced(z:fs)n t:=And(scope z n t)(And(shape(z 0)(z 1)(z 2)(z 3)(z 4)t)(Le t(code(z 0)))).
Definition point(z:fs)n t (s:fs):=let B:=s 0 in let x:=s 1 in let V:=pi(s 2)(s 3) in let j:=z 9 in
 And(scope z n t)(And(priced z(Succ n)B)(And(priced z n V)(And(Le j j)(And(Le x(wid(Add(z 0)(code(z 0)))j))
 (And(fact(z 5)(Succ(z 6))Substitute[Zero;t;B;x])(And(scope z n x)(walk(z 7)(z 8)n x j V))))))).
Definition witness (z:fs)n t:=block 4(z 10)(point(ren(fun i=>4+i)z)(up 4 n)(up 4 t)Var).
Definition template:=witness Var(Var 11)(Var 12).
Lemma as_state q w N H V T n t s j:point(tables q w N H V T j)n t s=state q w N H V T n t(s 0)(s 1)(s 2)(s 3)j.
Proof. reflexivity. Qed.
Lemma point_ext z v n t s a(E:forall i,i<11->z i=v i)(F:forall i,i<4->s i=a i):point z n t s=point v n t a.
Proof. unfold point,priced,shape;repeat rewrite E by lia;repeat rewrite F by lia;reflexivity. Qed.
Lemma point_sub z n t s f:subst_formula f(point z n t s)=point(sub f z)(st f n)(st f t)(sub f s).
Proof. unfold point,priced,shape;cbn[subst_formula];rewrite !fact_subst,!ArithmeticBoundedTermNodes.entry_subst,!ArithmeticWorkerBodySortSupport.fact_subst,
 !ArithmeticWorkerBodyRankOneResult.code_subst,!ArithmeticFusedIndexedApplicationSquare.width_sub,ArithmeticStandardProgram.fact_subst;
 cbn[map subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst,?ArithmeticWorkerBodyRankOneResult.code_subst;reflexivity. Qed.
Lemma point_ren z n t s f:rename_formula f(point z n t s)=point(ren f z)(rn f n)(rn f t)(ren f s).
Proof. unfold point,priced,shape;cbn[rename_formula];rewrite !fact_rename,!ArithmeticBoundedTermNodes.entry_rename,!ArithmeticWorkerBodySortSupport.fact_rename,
 !ArithmeticWorkerBodyRankOneResult.code_rename,!ArithmeticFusedIndexedApplicationSquare.width_ren,ArithmeticStandardProgram.fact_rename;
 cbn[map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,?ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma witness_ext z v n t(E:forall i,i<11->z i=v i):witness z n t=witness v n t.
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
Lemma value z n t l:ArithmeticDevelopedParametricOffsets.entry 11 template z n t l=witness z n t.
Proof. unfold ArithmeticDevelopedParametricOffsets.entry,ArithmeticFusedSymbolicVectorClock.value,template;rewrite witness_sub;apply witness_ext.
 intros i b;unfold sub;cbn[subst_term];unfold ArithmeticFusedSymbolicVectorClock.assignment;rewrite (proj2 (PeanoNat.Nat.ltb_lt i 11) b);reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,witness,point,priced,shape;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;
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
End ArithmeticDevelopedPrefixWitness.
