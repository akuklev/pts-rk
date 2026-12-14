(** The paid subject and classifier reads use independent substitutions and
    scripts. Keep all four witnesses available to the next firing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCalleeReceipt
 ArithmeticFusedMarkedCallee ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticSourceBinderOffsets ArithmeticTypedSourcePackets ArithmeticRankedLookupInterfaces ArithmeticArgumentPruning
 ArithmeticNeutralClassifierReadback ArithmeticCapturedLowerEntry ArithmeticParallelPassBounds ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticClauseFormula.
Module ArithmeticFusedRetainedCalleeInputs.
Import ListNotations ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation inputs:=ArithmeticFusedMarkedCallee.inputs.
Local Abbreviation certified:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation priced:=ArithmeticFusedCalleeReceipt.priced.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation paid M v s t:= (ArithmeticFusedRetainedPaidReturn.priced_return M v(s 0)(s 1)(s 2)(s 3)t(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(s 10)).
Local Opaque iterate.
Definition declarations M (s:nat->term) t:=And(arg M(s 0)(s 1)(s 2)(s 3)(s 7)(s 8))
 (And(typed M(Succ(s 0))(xt(s 1)(s 3))t(s 4))(And(typed M(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 9)))(num M(s 9)(s 10)))).
Lemma declarations_ren M s t f:rename_formula f(declarations M s t)=declarations(rename_parameters f M)(act f s)(rn f t).
Proof. unfold declarations,num;cbn[rename_formula];rewrite ArithmeticSourceBinderOffsets.input_ren,!ArithmeticFusedCompactVariableOrigin.typed_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma prepare G M s t (mm:derives G(conditions M))(operand:derives G(typed M(s 0)(s 1)(s 2)(s 3)))
 (cert:derives G(certified M(s 0)(s 1)(s 3)t(s 4)(s 7)(s 8)(s 9)(s 10))):derives G(declarations M s t).
Proof.
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode (s 0)(s 3)(s 4)mm(and_left _ _ _ cert)).
 pose(fields:=and_right _ _ _ cert). pose(ranks:=and_left _ _ _ fields).
 pose(left:=and_left _ _ _ ranks). pose(right:=and_right _ _ _ ranks).
 unfold declarations, arg,ArithmeticSourceBinderOffsets.input;repeat first[exact operand|field left|field right|field norms|field fields|apply and_intro].
Qed.
Definition fees w x h y j:=And(Le x w)(And(Le h w)(And(Le y w)(Le j w))).
Theorem open_inputs G M v s t X (mm:derives G(conditions M))(operand:derives G(typed M(s 0)(s 1)(s 2)(s 3)))
 (r:derives G(paid M v s t))
 (go:forall J f x h y j,mv G J f->derives J(fees(iterate 1752(rn f v))x h y j)->
 derives J(inputs(rename_parameters f M)(act f s)(rn f t)x h y j)->derives J(rename_formula f X)):derives G X.
Proof.
 pose(fields:=and_right _ _ _ r). pose(dec:=prepare _ _ _ _ mm operand(and_left _ _ _ fields)).
 pose(reads:=and_right _ _ _ fields). pose(w:=iterate 1752 v).
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ (and_left _ _ _ reads));intros J f x h m bx bh first.
 pose proof(m _ (and_right _ _ _ reads))as second;rewrite ArithmeticFusedCalleeReceipt.priced_ren in second.
 eapply(ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ second);intros K g y j more by0 bj last.
 pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite ArithmeticDomainSyntax.rename_formula_comp. apply(go K fg(rn g x)(rn g h)y j both).
 - rewrite <-iterate_rename. unfold fees;repeat apply and_intro.
   + pose proof(more _ bx)as a;cbn[rename_formula]in a;rewrite rename_term_comp in a;exact a.
   + pose proof(more _ bh)as a;cbn[rename_formula]in a;rewrite rename_term_comp in a;exact a.
   + rewrite rename_term_comp in by0;exact by0.
   + rewrite rename_term_comp in bj;exact bj.
 - pose proof(both _ dec)as fields2;rewrite declarations_ren in fields2.
   pose proof(more _ first)as first2;rewrite ArithmeticNeutralClassifierReadback.pair_ren in first2.
   cbn [rename_parameters map_parameters syntax_bound syntax_table normal_bound normal_table] in first2,last.
   repeat rewrite rename_term_comp in last;repeat rewrite rename_term_comp in first2.
   unfold inputs,ArithmeticFusedMarkedCallee.inputs;repeat first[exact first2|exact last|field fields2|apply and_intro].
Qed.
Lemma pack G M v s body x h y j (cost:derives G(fees(iterate 1752 v)x h y j))(r:derives G(row M s body x h y j)):
 derives G(rows M v s body).
Proof.
 unfold rows,ArithmeticCapturedLowerEntry.bounded_rows;eapply(ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>nth i [j;y;h;x] Zero)).
 - intros [|[|[|[|i]]]] idx;try lia;cbn[nth].
   all:eapply transitive;[field cost|apply(height_monotone 1752 3671);lia].
 - rewrite ArithmeticCapturedLowerEntry.row_sub,ArithmeticLocalAssignments.assign_up.
   change (map_parameters (subst_term ?f) ?M) with (subst_parameters f M);rewrite parameters_assign.
   unfold row,ArithmeticCapturedLowerEntry.row,act;change (rn (fun i=>4+i) ?t) with (up 4 t);repeat rewrite ArithmeticLocalAssignments.assign_up;exact r.
Qed.
End ArithmeticFusedRetainedCalleeInputs.
Print Assumptions ArithmeticFusedRetainedCalleeInputs.open_inputs.
Print Assumptions ArithmeticFusedRetainedCalleeInputs.pack.
