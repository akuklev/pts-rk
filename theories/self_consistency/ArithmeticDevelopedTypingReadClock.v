(** A separate bounded induction for compact reads of original normal
    judgments. Its index is the original typing clock, so hidden formation
    judgments can precede the caller even when their term codes are larger.
    The replacement must fit the source window. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedWindowTypeRead ArithmeticFusedOperandStamp ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSortGradeInduction ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticHereditaryNormalSyntax ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticDomainSyntax ArithmeticSingleModelSelection ArithmeticDevelopedDeclarationLift ArithmeticQuantifierBlocks ArithmeticFusedOperandQuery ArithmeticFusedPathDeclarationProductClock.
Module ArithmeticDevelopedTypingReadClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation Osub:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation Oup:=ArithmeticTypingOffsetParameters.up_parameters. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation bought:=ArithmeticFusedWindowTypeRead.result.
Local Abbreviation O:=ArithmeticTypingOffsetParameters.out_aux_bound.
Local Opaque iterate.

Definition room Q F cap:=Add(normal_bound Q)(Add(O F)cap).
Definition inputs Q N F v r cap j n k E D u t A:=And(scene Q F v r n k E D u)
 (And(Le u cap)(And(Le j(low Q))(obs Q N j(Succ n)E t A))).
Local Lemma row_sub K n k u t x h y f:subst_formula f(readrow K n k u t x h y)=readrow(subst_parameters f K)(sub f n)(sub f k)(sub f u)(sub f t)(sub f x)(sub f h)(sub f y).
Proof. unfold readrow,ArithmeticCapturedBinderRows.row;cbn[subst_formula];rewrite fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma receipt_sub K n k u t g:subst_formula g(bought K n k u t)=bought(subst_parameters g K)(sub g n)(sub g k)(sub g u)(sub g t).
Proof. unfold bought,ArithmeticFusedWindowTypeRead.result;rewrite ArithmeticGroundHornSyntax.block_subst.
 rewrite row_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Record reading:=Reading {
 request:parameters->term->term->term->term->term->formula;
 request_rename:forall K v n k u t f,rename_formula f(request K v n k u t)=request(rename_parameters f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t);
 request_subst:forall K v n k u t f,subst_formula f(request K v n k u t)=request(subst_parameters f K)(sub f v)(sub f n)(sub f k)(sub f u)(sub f t);
 request_bounded:forall K v n k u t,bounded(request K v n k u t)
}.
Module Witness.
Section Clock.
Variable S0:reading.
Definition test Q K N F v r cap j (s:nat->term):=Imp(inputs Q N F v r cap j(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6))
 (request S0 K v(s 0)(s 1)(s 4)(s 5)).
Lemma test_ren Q K N F v r cap j s f:rename_formula f(test Q K N F v r cap j s)=
 test(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f cap)(rn f j)(rr f s).
Proof. unfold test,inputs;cbn[rename_formula];rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticFusedPathDeclarationApplicationSource.observed_ren,request_rename;reflexivity. Qed.
Lemma test_sub Q K N F v r cap j s f:subst_formula f(test Q K N F v r cap j s)=
 test(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(Osub f F)(sub f v)(fun i=>sub f(r i))(sub f cap)(sub f j)(fun i=>sub f(s i)).
Proof. unfold test,inputs,obs,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query;cbn[subst_formula].
 rewrite ArithmeticFusedOperandScene.scene_sub,ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst,request_subst;reflexivity. Qed.
Lemma test_ext Q K N F v r t cap j s z (roots:forall i,i<4->r i=t i)(slots:forall i,i<7->s i=z i):
 test Q K N F v r cap j s=test Q K N F v t cap j z.
Proof. unfold test,inputs;repeat rewrite slots by lia.
 unfold scene,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps,rr;
 repeat rewrite roots by lia;reflexivity. Qed.
Definition line Q K N F v (r:nat->term) cap j:=alls 7(room Q F cap)
 (test(up_parameters 7 Q)(up_parameters 7 K)(up_parameters 7 N)(Oup 7 F)(up 7 v)(fun i=>up 7(r i))(up 7 cap)(up 7 j)Var).
Lemma line_ren Q K N F v r cap j f:rename_formula f(line Q K N F v r cap j)=line(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f cap)(rn f j).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply test_ext;[intros i _;apply ArithmeticBoundedClauseSyntax.up_rename|intros i h;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma line_sub Q K N F v r cap j f:subst_formula f(line Q K N F v r cap j)=line(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(Osub f F)(sub f v)(fun i=>sub f(r i))(sub f cap)(sub f j).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply test_ext;[intros i _;apply ArithmeticGroundHornSyntax.lifted_up|intros i h;cbn[subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact h]. Qed.
Lemma line_ext Q K N F v r t cap j (same:forall i,i<4->r i=t i):line Q K N F v r cap j=line Q K N F v t cap j.
Proof. unfold line;f_equal;apply test_ext;[intros i h;rewrite same by exact h;reflexivity|reflexivity]. Qed.
Lemma bounded_line Q K N F v r cap j:bounded(line Q K N F v r cap j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp.
 - unfold inputs;apply bounded_and;[apply ArithmeticFusedOperandScene.scene_bounded|].
   apply bounded_and;[constructor|apply bounded_and;[constructor|]].
   apply bounded_and;[apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded]|apply ArithmeticTypingRowDescent.result_bounded].
 - apply request_bounded.
Qed.
Definition property Q K N F v r cap:=line(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(shift_term v)(rr S r)(shift_term cap)(Var 0).
Lemma instantiate Q K N F v r cap j:inst j(property Q K N F v r cap)=line Q K N F v r cap j.
Proof. unfold property,inst;rewrite line_sub,!parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;apply line_ext;intros i _;apply instantiate_shift_term. Qed.
Lemma next Q K N F v r cap:subst_formula next_subst(property Q K N F v r cap)=line(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(shift_term v)(rr S r)(shift_term cap)(Succ(Var 0)).
Proof. unfold property;rewrite line_sub,!ArithmeticFusedPathDeclarationProductClock.hn,ArithmeticFusedPathDeclarationProductClock.on,!next_shift;apply line_ext;intros i _;apply next_shift. Qed.
Lemma enter G Q K N F v r cap j
 (go:forall J f n k E D u t A,mv G J f->derives J(inputs(rename_parameters f Q)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f cap)(rn f j)n k E D u t A)->
 derives J(request S0(rename_parameters f K)(rn f v)n k u t)):derives G(line Q K N F v r cap j).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply(go _ (fun i=>7+i)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6));
 [intros B old;apply under,ArithmeticBoundedQuantifierBlocks.push;exact old|apply here]. Qed.
Lemma use G Q K N F v r cap j n k E D u t A (bank:derives G(line Q K N F v r cap j))(input:derives G(inputs Q N F v r cap j n k E D u t A)):
 derives G(request S0 K v n k u t).
Proof.
 pose(place:=and_left _ _ _ input);pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place))).
 assert(context_size:derives G(Le D(O F))).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
   intros J f V more pt;exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))). }
 pose(s:=fun i=>nth i[n;k;E;D;u;t;A]Zero).
 assert(fits:forall i,i<7->derives G(Le(s i)(room Q F cap))).
 { intros [|[|[|[|[|[|[|i]]]]]]] h;try lia;unfold s;cbn[nth];unfold room.
   all:try solve[eapply transitive;[first[exact nn|exact(transitive _ _ _ _ cut nn)|apply(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 typed)|apply(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)|apply(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 typed)]|apply ArithmeticAdditionCancellation.extend_right]].
   - eapply transitive;[exact context_size|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ input))|eapply transitive;apply ArithmeticDigitBounds.extend_left]. }
 pose proof(ArithmeticUniversalBlocks.assigned 7 G _ _ s fits bank)as h.
 rewrite test_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 assert(fixed:derives G(test Q K N F v r cap j s)).
 { eapply eq_rect;[exact h|apply test_ext];[intros i _;apply ArithmeticLocalAssignments.assign_up|intros i hi;apply ArithmeticLocalAssignments.assign_before;exact hi]. }
 exact(imp_elim _ _ _ fixed input).
Qed.
Lemma empty G Q K N F v r cap:derives G(line Q K N F v r cap Zero).
Proof. apply enter;intros J f n k E D u t A move input;apply false_elim.
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input))).
 eapply ArithmeticTypingRowDescent.no_row;[exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))|exact(and_right _ _ _ old)].
Qed.
Theorem induction G Q K N F v r cap
 (step:forall J f j,mv G J f->derives J(line(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f cap)j)->
 derives J(line(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f cap)(Succ j))):
 derives G(All(property Q K N F v r cap)).
Proof. apply ArithmeticOrderDeductions.induct;[apply bounded_line|rewrite instantiate;apply empty|rewrite next;apply all_intro,imp_intro;eapply(step _ S(Var 0));[intros B h;apply under,renaming;exact h|apply here]]. Qed.
End Clock.
End Witness.
Definition compact:reading.
Proof.
 refine(Reading (fun K _ n k u t=>bought K n k u t) _ _ _).
 - intros;apply ArithmeticFusedWindowTypeRead.result_ren.
 - intros;apply receipt_sub.
 - intros;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;apply fact_bounded.
Defined.
Definition test:=Witness.test compact.
Definition test_ren:=Witness.test_ren compact.
Definition test_sub:=Witness.test_sub compact.
Definition test_ext:=Witness.test_ext compact.
Definition line:=Witness.line compact.
Definition line_ren:=Witness.line_ren compact.
Definition line_sub:=Witness.line_sub compact.
Definition line_ext:=Witness.line_ext compact.
Definition bounded_line:=Witness.bounded_line compact.
Definition property:=Witness.property compact.
Definition instantiate:=Witness.instantiate compact.
Definition next:=Witness.next compact.
Definition enter:=Witness.enter compact.
Definition use:=Witness.use compact.
Definition empty:=Witness.empty compact.
Definition induction:=Witness.induction compact.
End ArithmeticDevelopedTypingReadClock.
Print Assumptions ArithmeticDevelopedTypingReadClock.use.
Print Assumptions ArithmeticDevelopedTypingReadClock.induction.
