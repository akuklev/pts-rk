(** A bounded query for a proper operand of any dependent type. The
    induction index is the original subject code. Both rows stay in K
    and the classifier's formation is observed in the destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSortGradeInduction ArithmeticCapturedBinderRows
 ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticHereditaryNormalSyntax ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticDomainSyntax ArithmeticSingleModelSelection ArithmeticDevelopedDeclarationLift ArithmeticQuantifierBlocks.
Module ArithmeticFusedOperandQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation Osub:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation Oup:=ArithmeticTypingOffsetParameters.up_parameters. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Opaque iterate.

Definition slots j n k C D u X x h y z d A g gv (i:nat):=nth i[j;n;k;C;D;u;X;x;h;y;z;d;A;g;gv]Zero.
Definition state Q K N F v r a (s:nat->term):=And(scene Q F v r(s 1)(s 2)(s 3)(s 4)(s 5))
 (And(Le(s 0)(low Q))(And(obs Q N(s 0)(Succ(s 1))(s 3)a(s 6))
 (And(row K(s 1)(s 2)(s 5)a(s 7)(s 8)(s 9))(And(row K(s 1)(s 2)(s 5)(s 6)(s 10)(s 11)(s 12))
 (sorted(dst F)(s 1)(s 4)(s 12)(s 13)(s 14)))))).
Definition sort_state Q K N F v r a (s:nat->term):=And(scene Q F v r(s 1)(s 2)(s 3)(s 4)(s 5))
 (And(Le(s 0)(low Q))(And(obs Q N(s 0)(Succ(s 1))(s 3)a(unary TSort(s 13)))
 (And(row K(s 1)(s 2)(s 5)a(s 7)(s 8)(s 9))(Eq(s 12)(unary TSort(s 13)))))).
Definition request Q K N F v r a s:=Or(state Q K N F v r a s)(sort_state Q K N F v r a s).
Definition result F(s:nat->term):=ty(dst F)(s 1)(s 4)(s 9)(s 12).
Definition test Q K N F v r a s:=Imp(request Q K N F v r a s)(result F s).
Lemma state_ren Q K N F v r a s f:rename_formula f(state Q K N F v r a s)=
 state(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f a)(rr f s).
Proof. unfold state;cbn[rename_formula];rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticFusedPathDeclarationApplicationSource.observed_ren,
 !ArithmeticCapturedBinderRows.row_ren,ArithmeticWorkerBodyLabelledLambda.sorted_rename;reflexivity. Qed.
Lemma result_ren F s f:rename_formula f(result F s)=result(Oren f F)(rr f s).
Proof. unfold result;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma test_ren Q K N F v r a s f:rename_formula f(test Q K N F v r a s)=
 test(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f a)(rr f s).
Proof. unfold test,request,sort_state;cbn[rename_formula];rewrite state_ren,result_ren,ArithmeticFusedOperandScene.scene_ren,
 ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma test_sub Q K N F v r a s f:subst_formula f(test Q K N F v r a s)=
 test(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(Osub f F)(sub f v)(fun i=>sub f(r i))(sub f a)(fun i=>sub f(s i)).
Proof. unfold test,request,state,sort_state,result,obs,row,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query;cbn[subst_formula];
 rewrite !ArithmeticFusedOperandScene.scene_sub,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticHereditaryNormalSyntax.normal_subst,
 !ArithmeticTypingRowDescent.result_sub,!ArithmeticCallSyntax.invoke_subst,!fact_subst,!ArithmeticTypedSourcePackets.read_subst,ArithmeticFusedSortGradeInduction.sorted_sub;
 cbn[map];rewrite !ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma test_ext Q K N F v r t a s z (roots:forall i,i<4->r i=t i)(vars:forall i,i<15->s i=z i):
 test Q K N F v r a s=test Q K N F v t a z.
Proof.
 unfold test,request,state,sort_state,result;repeat rewrite vars by lia.
 unfold scene,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps,rr;
 repeat rewrite roots by lia;reflexivity.
Qed.
Lemma test_bounded Q K N F v r a s:bounded(test Q K N F v r a s).
Proof. unfold test,request,state,sort_state,result,obs,row,sorted,ArithmeticWorkerBodyLabelledLambda.number;
 repeat first[apply ArithmeticFusedOperandScene.scene_bounded|apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_le|apply bounded_eq|apply bounded_and|apply bounded_or|apply bounded_imp]. Qed.

Definition width F v:=Add(ArithmeticTypingOffsetParameters.out_bound F)(iterate 1200 v).
Definition line Q K N F v r a:=alls 15(width F v)(test(up_parameters 15 Q)(up_parameters 15 K)(up_parameters 15 N)(Oup 15 F)(up 15 v)(fun i=>up 15(r i))(up 15 a)Var).
Definition property Q K N F v r:=line(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(rn S v)(rr S r)(Var 0).
Definition prior Q K N F v r a:=ArithmeticInductionSyntax.before(property Q K N F v r)a.
Lemma line_ren Q K N F v r a f:rename_formula f(line Q K N F v r a)=
 line(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f a).
Proof. unfold line,width;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,test_ren,!up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;cbn[rename_term];rewrite iterate_rename;f_equal;apply test_ext.
 - intros i _;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros i hi;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hi.
Qed.
Lemma line_sub Q K N F v r a f:subst_formula f(line Q K N F v r a)=
 line(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(Osub f F)(sub f v)(fun i=>sub f(r i))(sub f a).
Proof. unfold line,width;rewrite ArithmeticUniversalBlocks.block_subst,test_sub,!up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;cbn[subst_term];rewrite iterate_subst;f_equal;apply test_ext.
 - intros i _;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros i hi;apply ArithmeticGroundHornSyntax.lifts_before;exact hi.
Qed.
Lemma line_ext Q K N F v r t a (roots:forall i,i<4->r i=t i):line Q K N F v r a=line Q K N F v t a.
Proof. unfold line;f_equal;apply test_ext;[intros i hi;rewrite roots by assumption;reflexivity|reflexivity]. Qed.
Lemma inst Q K N F v r a:ElementaryArithmeticSyntax.inst a(property Q K N F v r)=line Q K N F v r a.
Proof. unfold property,ElementaryArithmeticSyntax.inst;rewrite line_sub,!parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,instantiate_shift_term;apply line_ext;intros i _;apply instantiate_shift_term. Qed.
Lemma shift f x:rn(lift_rename f)(rn S x)=rn S(rn f x).
Proof. rewrite !rename_term_comp;reflexivity. Qed.
Lemma prop_ren Q K N F v r f:rename_formula(lift_rename f)(property Q K N F v r)=
 property(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r).
Proof. unfold property;rewrite line_ren,!parameters_shift,ArithmeticTypingOffsetParameters.parameters_shift,shift;
 apply line_ext;intros i _;apply shift. Qed.
Lemma prior_ren Q K N F v r a f:rename_formula f(prior Q K N F v r a)=
 prior(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)(rn f a).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma prior_ext Q K N F v r t a (roots:forall i,i<4->r i=t i):prior Q K N F v r a=prior Q K N F v t a.
Proof. unfold prior;f_equal;unfold property;apply line_ext;intros i hi;unfold rr;rewrite roots by assumption;reflexivity. Qed.
Lemma state_ext Q K N F v r t a s (roots:forall i,i<4->r i=t i):state Q K N F v r a s=state Q K N F v t a s.
Proof. unfold state,scene,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps;repeat rewrite roots by lia;reflexivity. Qed.

Lemma request_ext Q K N F v r t a s (roots:forall i,i<4->r i=t i):request Q K N F v r a s=request Q K N F v t a s.
Proof. unfold request;rewrite (state_ext _ _ _ _ _ r t _ _ roots);unfold sort_state,scene,ArithmeticFusedSymbolicOffsetEvidence.evidence,ArithmeticFusedSymbolicOffsetEvidence.point,ArithmeticFusedOperandDeclarationMaps.maps;repeat rewrite roots by lia;reflexivity. Qed.
Lemma fits G Q K N F T R budget v r a s (res:sup G Q K N F T R budget v r)(site:derives G(state Q K N F v r a s)):
 forall i,i<15->derives G(Le(s i)(width F v)).
Proof.
 pose(geo:=and_left _ _ _ site). pose(fit:=and_left _ _ _ (and_right _ _ _ site)).
 pose(data0:=and_right _ _ _ (and_right _ _ _ site)). pose(old:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ data0))).
 pose(L:=and_left _ _ _ (and_right _ _ _ data0)). pose(R0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data0))).
 pose(formed:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data0))).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)). pose(kb:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
 pose(raw0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 5;a;s 7]i(and_left _ _ _ L))).
 pose(raw1:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 5;s 6;s 10]i(and_left _ _ _ R0))).
 pose(left:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i(and_right _ _ _ L)).
 pose(right:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i(and_right _ _ _ R0)).
 pose(num:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[s 13;s 14]i(and_right _ _ _ formed))).
 pose(ctx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 old)qb).
 pose(hi:=height_monotone 1150 1200 ltac:(lia)G v). pose(sb:=transitive _ _ _ _ (and_left _ _ _ kb)hi). pose(nb:=transitive _ _ _ _ (and_right _ _ _ kb)hi).
 pose(d0:=ArithmeticFusedPathDeclarationProductWindow.tight G v(s 3)(s 4)(and_left _ _ _ geo)(transitive _ _ _ _ ctx(increasing 1150 G v))).
 assert(stamp:derives G(Le(s 0)(iterate 1200 v)))by(eapply transitive;[exact fit|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact qb|
 eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]]]).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] hi0;try lia.
 all:try solve[eapply transitive;[first[exact(num 0)|exact(num 1)]|apply ArithmeticAdditionCancellation.extend_right]].
 all:eapply transitive with(t:=iterate 1200 v);[|apply ArithmeticDigitBounds.extend_left].
 all:first[exact stamp|exact d0|exact(transitive _ _ _ _ ctx(increasing 1200 G v))|
 exact(transitive _ _ _ _ (raw0 0)sb)|exact(transitive _ _ _ _ (raw0 1)sb)|exact(transitive _ _ _ _ (raw0 3)sb)|
 exact(transitive _ _ _ _ (raw1 2)sb)|exact(transitive _ _ _ _ (raw1 3)sb)|exact(transitive _ _ _ _ (left 0)nb)|
 exact(transitive _ _ _ _ (left 2)nb)|exact(transitive _ _ _ _ (left 3)nb)|exact(transitive _ _ _ _ (right 2)nb)|exact(transitive _ _ _ _ (right 3)nb)].
Qed.
Definition at_request G Q K N F v r a s (all:derives G(line Q K N F v r a))
 (bounds:forall i,i<15->derives G(Le(s i)(width F v)))(site:derives G(request Q K N F v r a s)):derives G(result F s).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 15 G _ _ s bounds all)as h.
 rewrite test_sub,!parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 assert(fixed:derives G(test Q K N F v r a s)).
 {eapply eq_rect;[exact h|apply test_ext];[intros i _;apply ArithmeticLocalAssignments.assign_up|intros i hi;apply ArithmeticLocalAssignments.assign_before;exact hi]. }
 exact(imp_elim _ _ _ fixed site).
Qed.
Definition apply_row G Q K N F T R budget v r a s (res:sup G Q K N F T R budget v r)(all:derives G(line Q K N F v r a))(site:derives G(state Q K N F v r a s)):
 derives G(result F s).
Proof. eapply at_request;[exact all|exact(fits _ _ _ _ _ _ _ _ _ _ _ _ res site)|apply or_left;exact site]. Qed.
Theorem lower G Q K N F T R budget v r a t s (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r a))
 (smaller:derives G(Le(Succ t)a))(site:derives G(state Q K N F v r t s)):derives G(result F s).
Proof. pose proof(ArithmeticPrefixRules.use_row G _ a t ih smaller)as p;rewrite inst in p;exact(apply_row _ _ _ _ _ _ _ _ _ _ _ _ res p site). Qed.

Lemma sort_fits G Q K N F T R budget v r t j n k C D u c x h y
 (res:sup G Q K N F T R budget v r)
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C t(unary TSort c)))(rd:derives G(row K n k u t x h y)):
 forall i,i<15->derives G(Le(slots j n k C D u Zero x h y Zero Zero(unary TSort c)c Zero i)(width F v)).
Proof.
 pose(S0:=slots j n k C D u Zero x h y Zero Zero(unary TSort c)c Zero).
 change(forall i,i<15->derives G(Le(S0 i)(width F v))).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)). pose(sz:=ArithmeticFusedPathDeclarationProductRanks.ksize res).
   pose(raw0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;t;x]i(and_left _ _ _ rd))).
   pose(read0:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i(and_right _ _ _ rd)).
   pose(hi:=height_monotone 1150 1200 ltac:(lia) G v). pose(sb:=transitive _ _ _ _ (and_left _ _ _ sz)hi). pose(nb:=transitive _ _ _ _ (and_right _ _ _ sz)hi).
   pose(src0:=and_left _ _ _ (and_left _ _ _ old)). pose(ctx:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 src0)qb).
   pose(top:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 src0)qb).
   pose(cc:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G(atom TSort)c))top).
   pose(d0:=ArithmeticFusedPathDeclarationProductWindow.tight G v C D(and_left _ _ _ geo)(transitive _ _ _ _ ctx(increasing 1150 G v))).
   assert(stamp:derives G(Le j(iterate 1200 v)))by(eapply transitive;[exact fit|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact qb|
     eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]]]).
   intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]] hi0;try lia;cbn[S0 slots nth].
   all:eapply transitive with(t:=iterate 1200 v);[|apply ArithmeticDigitBounds.extend_left].
   all:first[exact stamp|exact d0|apply zero|exact(transitive _ _ _ _ ctx(increasing 1200 G v))|exact(transitive _ _ _ _ top(increasing 1200 G v))|
   exact(transitive _ _ _ _ cc(increasing 1200 G v))|exact(transitive _ _ _ _ (raw0 0)sb)|exact(transitive _ _ _ _ (raw0 1)sb)|exact(transitive _ _ _ _ (raw0 3)sb)|
   exact(transitive _ _ _ _ (read0 0)nb)|exact(transitive _ _ _ _ (read0 2)nb)|exact(transitive _ _ _ _ (read0 3)nb)].
Qed.

Theorem lower_sort G Q K N F T R budget v r a t j n k C D u c x h y
 (res:sup G Q K N F T R budget v r)(ih:derives G(prior Q K N F v r a))(smaller:derives G(Le(Succ t)a))
 (geo:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)C t(unary TSort c)))(rd:derives G(row K n k u t x h y)):
 derives G(ty(dst F)n D y(unary TSort c)).
Proof.
 pose(S0:=slots j n k C D u Zero x h y Zero Zero(unary TSort c)c Zero).
 pose proof(ArithmeticPrefixRules.use_row G _ a t ih smaller)as p;rewrite inst in p.
 eapply(at_request G Q K N F v r t S0 p).
 - exact(sort_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res geo fit old rd).
 - apply or_right;unfold sort_state,S0;cbn[slots nth];apply and_intro;[exact geo|apply and_intro;[exact fit|apply and_intro;[exact old|apply and_intro;[exact rd|apply eq_reflexivity]]]].
Qed.

Lemma previous Q K N F v r:ArithmeticInductionSyntax.past(property Q K N F v r)=
 prior(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(Oren S F)(rn S v)(rr S r)(Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert,prior;rewrite prop_ren;reflexivity. Qed.
Theorem induction G Q K N F v r
 (go:forall J f a s,mv G J f->derives J(prior(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)a)->
 derives J(request(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f v)(rr f r)a s)->derives J(result(Oren f F)s)):
 derives G(All(property Q K N F v r)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,test_bounded|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(f:=fun i=>15+S i). pose(h:=fun i=>15+i).
 match goal with |-derives ?J _=>assert(m:mv G J f)end.
 {intros X p;apply under;pose proof(ArithmeticBoundedQuantifierBlocks.push 15(width(Oren S F)(rn S v))_ _(under _(ArithmeticInductionSyntax.past(property Q K N F v r))_ (renaming _ _ S p)))as e.
  unfold ArithmeticQuantifierBlocks.raise in e;rewrite ArithmeticDomainSyntax.rename_formula_comp in e;exact e. }
 assert(comp:forall P,up_parameters 15(rename_parameters S P)=rename_parameters f P)by(intro P;exact(ArithmeticSingleModelSelection.model_comp h S P)).
 assert(co:Oup 15(Oren S F)=Oren f F)by(exact(ArithmeticDevelopedDeclarationLift.composed F S h)).
 pose(e:=fun s=>ArithmeticEquality.rename_term_comp s h S).
 assert(roots:forall i,up 15(rr S r i)=rr f r i)by(intro i;apply e).
 match goal with |-derives (?H::?L) _=>pose(st:=here L H);change (derives (H::L)(result(Oup 15(Oren S F))Var)) end.
 replace (result(Oup 15(Oren S F))Var) with (result(Oren f F)Var) by(rewrite co;reflexivity).
 eapply(go _ f(up 15(Var 0))Var m).
 - apply under;pose proof(ArithmeticBoundedQuantifierBlocks.push 15(width(Oren S F)(rn S v))_ _(here(map shift_formula G)(ArithmeticInductionSyntax.past(property Q K N F v r))))as p.
   unfold ArithmeticQuantifierBlocks.raise in p;rewrite previous,prior_ren,!ArithmeticSingleModelSelection.model_comp,ArithmeticDevelopedDeclarationLift.composed,rename_term_comp in p.
   rewrite previous. eapply eq_rect;[exact p|apply prior_ext];intros i _;apply e.
 - eapply eq_rect;[exact st|]. rewrite !comp,co.
   replace (up 15(rn S v)) with (rn f v) by(symmetry;apply e).
   apply request_ext;intros i _;apply roots.
Qed.
End ArithmeticFusedOperandQuery.
Print Assumptions ArithmeticFusedOperandQuery.lower.
Print Assumptions ArithmeticFusedOperandQuery.lower_sort.
Print Assumptions ArithmeticFusedOperandQuery.induction.
