(** Recover the operand judgment from the original application and a literal firing at a retained cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperand ArithmeticFusedOperandDigitCompact
 ArithmeticFusedPaidFiringRead ArithmeticProjectedRawInput ArithmeticFusedSymbolicClassifierAdvance ArithmeticTypedSourceParallelContractum ArithmeticFusedRetainedCalleeFormation ArithmeticSelectedStampWitness ArithmeticFusedOperandAtFiring ArithmeticCapturedSelectedHead ArithmeticFactTransport ArithmeticJointBetaInputs ArithmeticRankedLookupInterfaces ArithmeticFusedOperandStamp ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandBranches ArithmeticSourceModelWitnesses ArithmeticFusedLambdaOperandRows ArithmeticFusedOperandLambda ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSortDescent ArithmeticFusedSortGradeInduction ArithmeticFusedFirstHighFormation ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead
 ArithmeticCapturedBinderRows ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticTypingOffsetParameters.
Module ArithmeticFusedStampedFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation read:=ArithmeticCapturedBinderRows.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation body:=ArithmeticFusedOperandLambda.body_kind.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac shapes h:=repeat first[rewrite ArithmeticBinaryConstructors.binary_rename in h|rewrite ArithmeticArgumentPruning.unary_rename in h].
Local Opaque iterate.


Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation signed:=ArithmeticFusedSelectedProductFrame.functional.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac it_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

(** Both children are taken from the same predecessor. Source normality rules
    out an original abstraction, so a raw lambda identifies the substituted
    variable, including its numeric index at the current binder depth. *)
Lemma select G Q N j n k C u f a X U V ca av cb bv tr hc ha A b Z
 (mq:derives G(conditions Q))(mn:derives G(conditions N))(normal:derives G(nf N(Succ n)(app f a)))
 (parts:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))(fn:derives G(raw Q k u f(lam A b)))
 (go:forall J e name,mv G J e->derives J(num(rename_parameters e Q)name(rn e k))->
 derives J(ty(rename_parameters e Q)(Succ(rn e n))(rn e C)(var name)(pi(rn e U)(rn e V)))->
 derives J(Eq(rn e u)(lam(rn e A)(rn e b)))->derives J(obs(rename_parameters e Q)(rename_parameters e N)(rn e j)(Succ(rn e n))(rn e C)(rn e a)(rn e U))->
 derives J(rename_formula e Z)):derives G Z.
Proof.
 pose(operator0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ parts))).
 pose(no:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn normal).
 eapply(ArithmeticCapturedSelectedHead.selected G Q(Succ n)C f(pi U V)k u A b Z mq operator0 no fn).
 intros J e name m shape idx hit;pose proof(m _ operator0)as tyf;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tyf.
 eapply(go J e name m idx);[eapply ArithmeticFactTransport.transport;[|exact tyf];eqs|exact hit|
  lift m (and_left _ _ _ (and_right _ _ _ parts)) ArithmeticFusedPathDeclarationApplicationSource.observed_ren].
Qed.

Lemma at_domain G Q K N F T R budget v r p q root s D C V0 j f a X U V ca av cb bv tr hc ha A b B x pass last len L i y g gv
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(fit:derives G(Le j(low Q)))(prev:derives G(stamp Q K N F v r j))
 (normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a X U V ca av cb bv tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(sub:derives G(raw Q k u a x))(exposed:derives G(Eq V0(pi A B)))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(ny:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv)):derives G(typed M n D y A).
Proof.
 eapply(select G Q N j n k(s 1)u f a X U V ca av cb bv tr hc ha A b _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))mn normal parts fn).
 intros J e name m idx operator0 callee old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose proof(m _ exposed)as prod0;cbn[rename_formula]in prod0;shapes prod0.
 eapply(ArithmeticFusedOperandAtFiring.proper J(rename_parameters e Q)(rename_parameters e K)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)
 (rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)(rn e V0)name(rn e a)(rn e U)(rn e V)(rn e A)(rn e b)(rn e B)(rn e x)
 (rr e pass)(rn e last)(rn e len)(rn e L)(rn e i)(rn e y)(rn e j)(rn e g)(rn e gv)
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base) ltac:(it_up m credit)
 ltac:(lift m mk conditions_rename)ltac:(lift m mn conditions_rename) ltac:(pose proof(m _ lim)as z;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in z;exact z)
 ltac:(it_up m bs)ltac:(it_up m bn) ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)callee prod0 idx operator0(m _ fit)old
 ltac:(lift m sub fact_rename) ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)
 ltac:(lift m ny ArithmeticHereditaryNormalSyntax.normal_rename)(m _ start)ltac:(lift m charge ArithmeticFusedPaidFiringRead.fields_ren)
 ltac:(lift m nfA ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
 left;lift m prev ArithmeticFusedOperandStamp.row_ren.
Qed.

(** The full argument history starts at the raw child. The body and the
    suffix argument history start at the value passed by the decorated
    contraction. They independently identify the same normal digit. *)
Theorem at_histories G label K N F T R budget v r p q root s D C V0 j f a U V c0 i0 d0 j0 tr hc ha A b B x
  pass full_end full_len full_word full_index y
  body_pass arg_pass passed last len L index result word steps whole old fresh W tab c cv d dv
  table name rank ua original_body vb ca av cb bv g al bl height
 (Q:=ArithmeticSelectedStampWitness.obs label)(M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)
 (base:basis G Q F T R budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(fit:derives G(Le j(low Q)))(prev:derives G(stamp Q K N F v r j))
 (normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a(srt c)U V c0 i0 d0 j0 tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(sub:derives G(raw Q k u a x))(exposed:derives G(Eq V0(pi A B)))
 (full_frame:derives G(frame pass))(full_pos:derives G(pos pass n x full_end full_len full_word full_index y))
 (start:derives G(Le x(pass 0)))(full_charge:derives G(fee pass full_len v))(ny:derives G(nf M n y))
 (mark:derives G(signed label table(r 0)(r 1)(r 2)(r 3)name rank ua original_body vb ca av cb bv g al bl height))
 (fb:derives G(frame body_pass))(fa:derives G(frame arg_pass))(pay:derives G(fee body_pass whole v))(size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (scope:ArithmeticProjectedRawInput.scoped G n passed)(nr:derives G(nf M n result))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next body_pass n b passed word steps result))
 (loc:derives G(pos arg_pass n passed last len L index y))(edge:ArithmeticFusedSymbolicClassifierAdvance.advanced G n B passed old fresh)
 (model0:derives G(model W tab(Succ W)))(initial:derives G(fact tab(Succ W)Substitute[k;u;tr;old]))
 (lower:(derives G(ArithmeticFusedSortGradeInduction.prior M rank)+derives G(Le rank(Succ(Succ Zero))))%type)
 (seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base)).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 assert(callee:derives G(Eq u(lam A b))).
 {eapply(select G Q N j n k(s 1)u f a(srt c)U V c0 i0 d0 j0 tr hc ha A b _ mq mn normal parts fn).
  intros J e nm m _ _ hit _;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename;exact hit. }
 pose(before:=and_left _ _ _ (and_right _ _ _ mark)).
 pose(grades:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mark)))).
 assert(head:derives G(ArithmeticTypedSourcePackets.read Q(Succ n)tr hc(srt c))).
 { eapply and_left;do 7 eapply and_right;exact parts. }
 pose(paid:=ArithmeticFusedRetainedSortDescent.at_sort G Q F T R budget v r p q root s D C V0 ua vb ca av cb bv A b B
   body_pass arg_pass passed last len L index y result word steps whole tr hc c old fresh W tab
   base pt before grades callee exposed fb fa pay size scope ny nr run loc head edge model0 initial).
 pose(cert0:=and_left _ _ _ paid).
 pose(children:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm(and_left _ _ _ cert0)).
 pose(formed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cert0))).
 pose(operand:=at_domain G Q K N F T R budget v r p q root s D C V0 j f a(srt c)U V c0 i0 d0 j0 tr hc ha A b B x pass full_end full_len full_word full_index y ca av
   base credit mk mn lim bs bn pt fit prev normal parts fn sub exposed full_frame full_pos ny start full_charge(and_left _ _ _ children)formed).
 destruct lower as [ih|two];[|pose(ih:=ArithmeticFusedFirstHighFormation.prefix _ _ _ mm two)].
 all:exact(ArithmeticFusedRetainedSortDescent.marked G label table(r 0)(r 1)(r 2)(r 3)name rank ua original_body vb ca av cb bv g al bl height
    M n D y A b B result c cv d dv mark ih mm paid operand seen code).
Qed.

End ArithmeticFusedStampedFiring.
Print Assumptions ArithmeticFusedStampedFiring.at_domain.
Print Assumptions ArithmeticFusedStampedFiring.at_histories.
