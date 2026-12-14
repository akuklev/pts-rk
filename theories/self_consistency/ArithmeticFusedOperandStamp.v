(** Induction on the original typing stamp. A predecessor can type a hidden
    classifier even when its term code exceeds that of the application. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSortGradeInduction ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticHereditaryNormalSyntax ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticDomainSyntax ArithmeticSingleModelSelection ArithmeticDevelopedDeclarationLift ArithmeticQuantifierBlocks ArithmeticFusedOperandQuery ArithmeticFusedPathDeclarationProductClock.
Module ArithmeticFusedOperandStamp.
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
Local Abbreviation width:=ArithmeticFusedOperandQuery.width. Local Abbreviation ask:=ArithmeticFusedOperandQuery.test.
Local Abbreviation slots:=ArithmeticFusedOperandQuery.slots. Local Abbreviation state:=ArithmeticFusedOperandQuery.state.
Local Opaque iterate.

Definition check Q K N F v r(s:nat->term):=ask Q K N F v r(s 15)s.
Lemma check_ren Q K N F v r s f:rename_formula f(check Q K N F v r s)=
 check(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rr f s).
Proof. apply ArithmeticFusedOperandQuery.test_ren. Qed.
Lemma check_sub Q K N F v r s f:subst_formula f(check Q K N F v r s)=
 check(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(Osub f F)(sub f v)(fun i=>sub f(r i))(fun i=>sub f(s i)).
Proof. apply ArithmeticFusedOperandQuery.test_sub. Qed.
Lemma check_ext Q K N F v r t s z (roots:forall i,i<4->r i=t i)(node:forall i,i<16->s i=z i):check Q K N F v r s=check Q K N F v t z.
Proof. unfold check;rewrite(node 15)by lia;apply ArithmeticFusedOperandQuery.test_ext;[exact roots|intros i hi;apply node;lia]. Qed.
Lemma width_ren F v f:rn f(width F v)=width(Oren f F)(rn f v).
Proof. unfold width;cbn[rename_term];rewrite iterate_rename;reflexivity. Qed.
Definition point Q K N F v r i (s:nat->term):=Imp(Eq(s 0)i)(check Q K N F v r s).
Definition row Q K N F v (r:nat->term)i:=alls 16(width F v)(point(up_parameters 16 Q)(up_parameters 16 K)(up_parameters 16 N)(Oup 16 F)(up 16 v)(fun j=>up 16(r j))(up 16 i)Var).
Lemma row_ren Q K N F v r i g:rename_formula g(row Q K N F v r i)=row(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g v)(rr g r)(rn g i).
Proof.
 unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,width_ren;unfold point;cbn [rename_formula];rewrite check_ren,!up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;apply check_ext.
 - intros j _;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros j h;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h.
Qed.
Lemma row_sub Q K N F v r i g:subst_formula g(row Q K N F v r i)=row(subst_parameters g Q)(subst_parameters g K)(subst_parameters g N)(Osub g F)(sub g v)(fun j=>sub g(r j))(sub g i).
Proof.
 unfold row,width;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst;unfold point;cbn [subst_formula];
 rewrite check_sub,!up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;f_equal;apply check_ext.
 - intros j _;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros j h;cbn [subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact h.
Qed.
Lemma row_ext Q K N F v r t i (rt:forall j,j<4->r j=t j):row Q K N F v r i=row Q K N F v t i.
Proof. unfold row,point;f_equal;f_equal;apply check_ext;[intros j hj;rewrite rt by assumption;reflexivity|reflexivity]. Qed.
Definition property Q K N F v r:=row(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(shift_term v)(rr S r)(Var 0).
Lemma bounded_row Q K N F v r i:bounded(row Q K N F v r i).
Proof. unfold row,point;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply ArithmeticFusedOperandQuery.test_bounded]. Qed.
Lemma inst_row Q K N F v r i:inst i(property Q K N F v r)=row Q K N F v r i.
Proof. unfold property,inst;rewrite row_sub,!parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,instantiate_shift_term;apply row_ext;intros j _;apply instantiate_shift_term. Qed.
Lemma next Q K N F v r:subst_formula next_subst(property Q K N F v r)=row(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(shift_term v)(rr S r)(Succ(Var 0)).
Proof. unfold property;rewrite row_sub,!ArithmeticFusedPathDeclarationProductClock.hn,ArithmeticFusedPathDeclarationProductClock.on,next_shift;apply row_ext;intros j _;apply next_shift. Qed.
Definition intro G Q K N F v r i (go:forall J g s,mv G J g->derives J(Eq(s 0)(rn g i))->derives J(check(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g v)(rr g r)s)):
 derives G(row Q K N F v r i).
Proof. unfold row,point;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun j=>16+j)Var);[intros X d;apply under,ArithmeticBoundedQuantifierBlocks.push;exact d|apply here]. Qed.

Definition extend t(s:nat->term)i:=if Nat.eqb i 15 then t else s i.
Lemma earlier t s i (small:i<15):extend t s i=s i.
Proof. unfold extend;destruct(Nat.eqb_spec i 15);[lia|reflexivity]. Qed.
Lemma at_test G Q K N F v r j t s (rows:derives G(row Q K N F v r j))(stamp:derives G(Eq(s 0)j))
 (bounds:forall i,i<15->derives G(Le(s i)(width F v)))(subject:derives G(Le t(width F v))):derives G(ask Q K N F v r t s).
Proof.
 pose(w:=extend t s).
 assert(fits:forall i,i<16->derives G(Le(w i)(width F v))).
 {intros i small;destruct(Nat.eq_dec i 15)as [same|neq];[subst i;exact subject|unfold w;rewrite earlier by lia;apply bounds;lia]. }
 pose proof(ArithmeticUniversalBlocks.assigned 16 G _ _ w fits rows)as h;unfold point in h;cbn[subst_formula]in h.
 rewrite check_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 pose(e0:=ArithmeticLocalAssignments.assign_before 16 w 0 ltac:(lia)).
 cbn[subst_term]in h;rewrite e0 in h.
 pose(checked:=imp_elim _ _ _ h stamp).
 assert(fixed:derives G(check Q K N F v r w)).
 {eapply eq_rect;[exact checked|apply check_ext];[intros i _;apply ArithmeticLocalAssignments.assign_up|intros i hi;apply ArithmeticLocalAssignments.assign_before;exact hi]. }
 eapply eq_rect;[exact fixed|unfold check;change(ask Q K N F v r t w=ask Q K N F v r t s);apply ArithmeticFusedOperandQuery.test_ext;[reflexivity|intros i hi;apply earlier;exact hi]].
Qed.
Lemma subject_bound G Q K N F T R budget v r j n C t X(res:sup G Q K N F T R budget v r)(old:derives G(obs Q N j n C t X)):
 derives G(Le t(width F v)).
Proof. eapply transitive;[apply(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ (and_left _ _ _ old)))|].
 eapply transitive;[exact(and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res))|].
 eapply transitive;[apply(increasing 1200)|apply ArithmeticDigitBounds.extend_left]. Qed.
Theorem proper G Q K N F T R budget v r j t s (res:sup G Q K N F T R budget v r)(rows:derives G(row Q K N F v r j))
 (stamp:derives G(Eq(s 0)j))(sample:derives G(state Q K N F v r t s)):derives G(ArithmeticFusedOperandQuery.result F s).
Proof.
 eapply imp_elim;[eapply(at_test _ _ _ _ _ _ _ _ t s rows stamp (ArithmeticFusedOperandQuery.fits _ _ _ _ _ _ _ _ _ _ _ _ res sample))|apply or_left;exact sample].
 eapply subject_bound;[exact res|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sample)))].
Qed.

Lemma empty G Q K N F v r:derives G(row Q K N F v r Zero).
Proof.
 apply intro;intros J f s m stamp;apply imp_intro,false_elim.
 match goal with |-derives (?H::?G0) _=>pose(req:=here G0 H)end.
 eapply or_elim;[exact req| |].
 all:match goal with |-derives (?H::?L) _=>pose(st:=here L H)end.
 all:pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st))).
 all:eapply ArithmeticTypingRowDescent.no_row;[exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old)))|
  eapply ArithmeticFusedPathDeclarationProductClock.retime;[apply under,under;exact stamp|exact(and_right _ _ _ old)]].
Qed.
Theorem induction G Q K N F v r (step:forall J g i,mv G J g->derives J(row(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g v)(rr g r)i)->
 derives J(row(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g v)(rr g r)(Succ i))):derives G(All(property Q K N F v r)).
Proof. apply ArithmeticOrderDeductions.induct;[apply bounded_row|rewrite inst_row;apply empty|rewrite next;apply all_intro,imp_intro;eapply(step _ S (Var 0));[intros X d;apply under,renaming;exact d|apply here]]. Qed.

Theorem sorted_at G Q K N F T R budget v r j t n k C D u c x h y
 (res:sup G Q K N F T R budget v r)(rows:derives G(row Q K N F v r j))(geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C t(unary TSort c)))(rd:derives G(readrow K n k u t x h y)):
 derives G(ty(dst F)n D y(unary TSort c)).
Proof.
 pose(s:=slots j n k C D u Zero x h y Zero Zero(unary TSort c)c Zero).
 pose(bounds:=ArithmeticFusedOperandQuery.sort_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res geo fit old rd).
 pose(full:=at_test G Q K N F v r j t s rows(eq_reflexivity G j)bounds(subject_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res old)).
 eapply imp_elim;[exact full|apply or_right;unfold ArithmeticFusedOperandQuery.sort_state,s;cbn[slots nth];
 apply and_intro;[exact geo|apply and_intro;[exact fit|apply and_intro;[exact old|apply and_intro;[exact rd|apply eq_reflexivity]]]]].
Qed.
End ArithmeticFusedOperandStamp.
Print Assumptions ArithmeticFusedOperandStamp.proper.
Print Assumptions ArithmeticFusedOperandStamp.sorted_at.
Print Assumptions ArithmeticFusedOperandStamp.induction.
