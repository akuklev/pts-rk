(** Carry the variable-headed alternative at the actual output of each
    physical sweep. The endpoint contains both the term and its stamp.
    Each kept frame extends the variable spine and a contracting frame
    requires its operator to have returned a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticWitnessAssignments
 ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticRankedOccurrenceInduction ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopyHead ArithmeticTypedEnvironment ArithmeticFusedZeroSelection
 ArithmeticAdditionCancellation ArithmeticDevelopedSpineSweepDemand ArithmeticLiftedPassAgreementNodes ArithmeticLiftedPassProgram ArithmeticLiftedPassFunctionality
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSweptInert.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation app:=(binary TApp). Local Abbreviation kind:=ArithmeticLiftedPassAgreementNodes.app.
Local Abbreviation fn:=ArithmeticLiftedPassProgram.function. Local Abbreviation mark:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation out:=ArithmeticLiftedPassProgram.dest. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation edge:=ArithmeticDevelopedSpineSweepDemand.edge. Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition observed cap key t l:=And(Eq key(pair t l))(inert cap t).
Definition packed cap key:=ArithmeticBoundedQuantifierBlocks.exists_block 2 key(observed(up 2 cap)(up 2 key)(Var 1)(Var 0)).
Lemma obs_ren cap key t l f:rename_formula f(observed cap key t l)=observed(rn f cap)(rn f key)(rn f t)(rn f l).
Proof. unfold observed;cbn[rename_formula];rewrite ArithmeticCallSyntax.pair_rename,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;reflexivity. Qed.
Lemma obs_sub cap key t l f:subst_formula f(observed cap key t l)=observed(subst_term f cap)(subst_term f key)(subst_term f t)(subst_term f l).
Proof. unfold observed;cbn[subst_formula];rewrite ArithmeticCallSyntax.pair_subst,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub;reflexivity. Qed.
Lemma packed_ren cap key f:rename_formula f(packed cap key)=packed(rn f cap)(rn f key).
Proof. unfold packed;rewrite ArithmeticBoundedClauseSyntax.block_rename,obs_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma packed_sub cap key f:subst_formula f(packed cap key)=packed(subst_term f cap)(subst_term f key).
Proof. unfold packed;rewrite ArithmeticGroundHornSyntax.block_subst,obs_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma record G cap t l(h:derives G(inert cap t)):derives G(packed cap(pair t l)).
Proof.
 pose(vals:=fun i=>nth i[l;t]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 2(pair t l)_ vals).
 - intros [|[|i]] b;try lia;apply ArithmeticCallBounds.forget_successor;first[apply ArithmeticPairDeductions.right_bound|apply ArithmeticPairDeductions.left_bound].
 - rewrite obs_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;[apply eq_reflexivity|exact h].
Qed.
Lemma recover G cap t l(h:derives G(packed cap(pair t l))):derives G(inert cap t).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(pair t l));[|exact h];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?J) _=>pose(o:=here J H)end.
 rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 unfold observed,up in o;rewrite ArithmeticCallSyntax.pair_rename in o.
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;eapply ArithmeticPairDeductions.first;exact(and_left _ _ _ o)|exact(and_right _ _ _ o)].
Qed.

(** The observer bound and both pass tables are independent of the
    original typing table. Their sum also bounds every returned term. *)
Definition capacity(e:nat->term):=Add(e 24)(Add(e 6)(e 21)).
Definition answer A e key:=Or(packed(capacity e)key)(subst_formula(env e)A).
Definition motive A (small:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ _ _ key=>answer A e key)_ _ _ _).
 - intros;apply bounded_or;[unfold packed,observed;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[apply bounded_eq|apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded]|apply ArithmeticFiniteSetActions.substitution_bounded;exact small].
 - intros e z d n t l u a eq0;unfold answer,capacity;rewrite !eq0;f_equal;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;apply eq0.
 - intros;unfold answer;cbn[rename_formula];rewrite packed_ren,ArithmeticFormulaActions.rename_subst_formula;reflexivity.
 - intros;unfold answer;cbn[subst_formula];rewrite packed_sub,ArithmeticSubstitutionComposition.formula_comp;reflexivity.
Defined.
Lemma answer_ren A e key f:rename_formula f(answer A e key)=answer A(rr f e)(rn f key).
Proof. unfold answer;cbn[rename_formula];rewrite packed_ren,ArithmeticFormulaActions.rename_subst_formula;reflexivity. Qed.
Lemma from_child G A e bit v y b (whole:derives G(Le y(e 24)))(et:derives G(Eq(out(kind bit)v)y))
 (left:derives G(answer A e(pair(fn(kind bit)v)(mark(kind bit)v)))):derives G(answer A e(pair y b)).
Proof.
 eapply or_elim;[exact left| |apply or_right,here].
 match goal with |-derives (?H::?J) _=>pose(child:=recover (H::J)(capacity e)(fn(kind bit)v)(mark(kind bit)v)(here J H))end.
 destruct bit as [head|].
 - apply or_left,record;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply under;exact et|apply ArithmeticFusedOccurrenceCopySpineClosed.application;[|exact child]].
   eapply left_equality;[apply under,symmetry;exact et|eapply transitive;[apply under;exact whole|apply ArithmeticAdditionCancellation.extend_right]].
 - apply false_elim;eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda;exact child|apply ArithmeticTypedEnvironment.lambda_intro].
Qed.
End ArithmeticDevelopedSweptInert.
Print Assumptions ArithmeticDevelopedSweptInert.from_child.
