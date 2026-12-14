(** Bounded induction over the original typing clock for product formation
    in the destination checker. Each request carries its actual substituted
    read, a 2,352-row script limit and a 652-row bound on its value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCapturedBinderRows
 ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductClock ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductWindow ArithmeticTypingRowDescent ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticGuardedPlateauDescent ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticTypingOffsetParameters
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticUniversalBlocks ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticRankStampNodes ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticQuantifierBlocks ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticFusedResidentStamp.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation Osub:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation Oup:=ArithmeticTypingOffsetParameters.up_parameters. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation readrow:=ArithmeticCapturedBinderRows.row.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation width:=ArithmeticFusedOperandQuery.width. Local Abbreviation srt:=(unary TSort). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Opaque iterate.

Definition inputs Q M F v r j n k C D u t c x h y:=And(scene Q F v r n k C D u)(And(Le j(low Q))
 (And(obs Q M j(Succ n)C t(srt c))(And(readrow M n k u t x h y)(And(Le h(iterate 2352 v))(Le y(iterate 652 v)))))).
Definition test Q M F v r j (s:nat->term):=Imp(inputs Q M F v r j(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9))
 (ty(dst F)(s 0)(s 3)(s 9)(srt(s 6))).
Lemma test_ren Q M F v r j s g:rename_formula g(test Q M F v r j s)=test(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r)(rn g j)(rr g s).
Proof. unfold test,inputs;cbn[rename_formula];rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticFusedPathDeclarationApplicationSource.observed_ren,
 ArithmeticCapturedBinderRows.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename,!iterate_rename;reflexivity. Qed.
Lemma test_sub Q M F v r j s g:subst_formula g(test Q M F v r j s)=test(subst_parameters g Q)(subst_parameters g M)(Osub g F)(st g v)(fun i=>st g(r i))(st g j)(fun i=>st g(s i)).
Proof. unfold test,inputs,obs,readrow,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query;cbn[subst_formula];
 rewrite ArithmeticFusedOperandScene.scene_sub,!ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst,fact_subst,ArithmeticTypedSourcePackets.read_subst,!iterate_subst;
 cbn[map];rewrite !ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma test_ext Q M F v r z j s b (roots:forall i,i<4->r i=z i)(vars:forall i,i<10->s i=b i):
 test Q M F v r j s=test Q M F v z j b.
Proof. unfold test,inputs;repeat rewrite vars by lia.
 unfold scene,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps,rr;
 repeat rewrite roots by lia;reflexivity. Qed.
Definition row Q M F v r j:=alls 10(width F v)(test(up_parameters 10 Q)(up_parameters 10 M)(Oup 10 F)(up 10 v)(fun i=>up 10(r i))(up 10 j)Var).
Lemma row_ren Q M F v r j g:rename_formula g(row Q M F v r j)=row(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r)(rn g j).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,ArithmeticFusedOperandStamp.width_ren,test_ren,!up_parameters_rename,
 ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply test_ext.
 - intros i _;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros i hi;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hi.
Qed.
Lemma row_sub Q M F v r j g:subst_formula g(row Q M F v r j)=row(subst_parameters g Q)(subst_parameters g M)(Osub g F)(st g v)(fun i=>st g(r i))(st g j).
Proof. unfold row,width;rewrite ArithmeticUniversalBlocks.block_subst;cbn[subst_term];rewrite iterate_subst,test_sub,!up_parameters_subst,
 ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply test_ext.
 - intros i _;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros i hi;cbn[subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact hi.
Qed.
Lemma row_ext Q M F v r z j (roots:forall i,i<4->r i=z i):row Q M F v r j=row Q M F v z j.
Proof. unfold row;f_equal;apply test_ext;[intros i hi;rewrite roots by lia;reflexivity|reflexivity]. Qed.
Definition property Q M F v r:=row(rename_parameters S Q)(rename_parameters S M)(Oren S F)(shift_term v)(rr S r)(Var 0).
Lemma instance Q M F v r j:inst j(property Q M F v r)=row Q M F v r j.
Proof. unfold property,inst;rewrite row_sub,!parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,instantiate_shift_term;
 apply row_ext;intros i _;apply instantiate_shift_term. Qed.
Lemma next Q M F v r:subst_formula next_subst(property Q M F v r)=row(rename_parameters S Q)(rename_parameters S M)(Oren S F)(shift_term v)(rr S r)(Succ(Var 0)).
Proof. unfold property;rewrite row_sub,!ArithmeticFusedPathDeclarationProductClock.hn,ArithmeticFusedPathDeclarationProductClock.on,next_shift;
 apply row_ext;intros i _;apply next_shift. Qed.
Lemma bounded_row Q M F v r j:bounded(row Q M F v r j).
Proof. unfold row,test,inputs,obs,readrow;apply ArithmeticBoundedQuantifierBlocks.alls_bounded;
 repeat first[apply ArithmeticFusedOperandScene.scene_bounded|apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_le|apply bounded_and|apply bounded_imp]. Qed.
Definition intro G Q M F v r j
 (go:forall J g s,mv G J g->derives J(inputs(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r)(rn g j)
 (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9))->derives J(ty(dst(Oren g F))(s 0)(s 3)(s 9)(srt(s 6)))):
 derives G(row Q M F v r j).
Proof. unfold row,test;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun i=>10+i)Var);[intros V d;apply under,ArithmeticBoundedQuantifierBlocks.push;exact d|apply here]. Qed.
Lemma empty G Q M F v r:derives G(row Q M F v r Zero).
Proof. apply intro;intros J g s move data0;apply false_elim.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data0))).
 exact(ArithmeticTypingRowDescent.no_row _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))(and_right _ _ _ old)).
Qed.
Theorem induction G Q M F v r (step:forall J g i,mv G J g->derives J(row(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r)i)->
 derives J(row(rename_parameters g Q)(rename_parameters g M)(Oren g F)(rn g v)(rr g r)(Succ i))):derives G(All(property Q M F v r)).
Proof. apply ArithmeticOrderDeductions.induct;[apply bounded_row|rewrite instance;apply empty|rewrite next;apply all_intro,imp_intro;eapply(step _ S(Var 0));
 [intros H d;apply under,renaming;exact d|apply here]]. Qed.
Theorem sorted_at G Q K F T R budget v r j n k C D u t c x h y (M:=ArithmeticFusedSymbolicOffsetRoot.target F T R)
 (rs:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F T R budget v r)
 (prev:derives G(row Q M F v r j))(data0:derives G(inputs Q M F v r j n k C D u t c x h y)):
 derives G(ty M n D y(srt c)).
Proof.
 pose(s:=fun i=>nth i[n;k;C;D;u;t;c;x;h;y]Zero).
 pose(place:=and_left _ _ _ data0). pose(rest:=and_right _ _ _ (and_right _ _ _ data0)).
 pose(old:=and_left _ _ _ rest). pose(rd:=and_left _ _ _ (and_right _ _ _ rest)). pose(cost:=and_right _ _ _ (and_right _ _ _ rest)).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(vis:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ i(and_left _ _ _ (and_left _ _ _ old)))qb).
 pose(db:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ place)(transitive _ _ _ _ (vis 1)(increasing 1150 G v))).
 pose(r0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]i(and_left _ _ _ rd))).
 pose(big:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid rs)).
 assert(fits:forall i,i<10->derives G(Le(s i)(width F v))).
 {intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] hi;try lia;cbn[s nth].
  all:try solve[eapply transitive with(t:=syntax_bound M);[first[exact(r0 0)|exact(r0 1)|exact(r0 2)|exact(r0 3)]|apply ArithmeticAdditionCancellation.extend_right]].
  all:try solve[eapply transitive with(t:=iterate 1200 v);[first[exact db|eapply transitive;[first[exact(vis 1)|apply ArithmeticCallBounds.forget_successor;exact(vis 0)|
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(vis 3)]]|apply increasing]]|apply ArithmeticDigitBounds.extend_left]].
  all:eapply transitive with(t:=syntax_bound M);[eapply transitive;[first[exact(and_left _ _ _ cost)|exact(and_right _ _ _ cost)]|eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|exact big]]|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof(ArithmeticUniversalBlocks.assigned 10 G _ _ s fits prev)as hit;rewrite test_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in hit.
 assert(fixed:derives G(test Q M F v r j s)).
 {eapply eq_rect;[exact hit|apply test_ext];[intros i _;apply ArithmeticLocalAssignments.assign_up|intros i hi;apply ArithmeticLocalAssignments.assign_before;exact hi]. }
 exact(imp_elim _ _ _ fixed data0).
Qed.
End ArithmeticFusedResidentStamp.
Print Assumptions ArithmeticFusedResidentStamp.induction.
Print Assumptions ArithmeticFusedResidentStamp.sorted_at.
