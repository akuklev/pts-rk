(** Dependent classifier and grade at the actual retained contraction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperand ArithmeticFusedOperandDigitCompact
 ArithmeticFusedPaidFiringRead ArithmeticProjectedRawInput ArithmeticFusedSymbolicClassifierAdvance ArithmeticTypedSourceParallelContractum ArithmeticFusedRetainedCalleeFormation ArithmeticSelectedStampWitness ArithmeticFusedOperandAtFiring ArithmeticCapturedSelectedHead ArithmeticFactTransport ArithmeticJointBetaInputs ArithmeticRankedLookupInterfaces ArithmeticFusedOperandStamp ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandBranches ArithmeticSourceModelWitnesses ArithmeticFusedLambdaOperandRows ArithmeticFusedOperandLambda ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSortDescent ArithmeticFusedSortGradeInduction ArithmeticFusedFirstHighFormation ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead
 ArithmeticCapturedBinderRows ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticTypingOffsetParameters ArithmeticFusedStampedFiring ArithmeticFusedStampedClassifierSquare ArithmeticFusedPathDeclarationSquareRows ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticFusedObservedVariableGrade ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticSuccessorDeductions ArithmeticExponentLaws.
Module ArithmeticFusedStampedPhysicalReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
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


Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation swept:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up.

(** The raw classifier produced at the caller and the codomain instantiated
    with its raw argument are the same term. The decorated sweep carries
    that classifier to the operand actually passed to the body. *)
Definition output G n k u tr V0 A passed Z:=forall J e B old fresh,mv G J e->
 derives J(Eq(rn e V0)(pi(rn e A)B))->sc J(rn e n)(rn e passed)->
 adv J(rn e n)B(rn e passed)old fresh->wit J Substitute[rn e k;rn e u;rn e tr;old]->derives J(rename_formula e Z).

Lemma advance G Q N F T R budget v r p q root s D C V0 j f a X U V c0 i0 d0 j0 tr hc ha A b B x sweep xl passed vl Z
 (n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (mn:derives G(conditions N))(pt:derives G(point Q F r n k(s 1)D u V0))(prod:derives G(Eq V0(pi A B)))
 (normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a X U V c0 i0 d0 j0 tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(arg:derives G(raw Q k u a x))
 (tp:derives G(tables sweep))(mp:derives G(model(sweep 3)(sweep 2)(Succ(sweep 3))))(step:derives G(swept sweep n x xl passed vl))
 (sb:sc G(Succ n)B)(sx:sc G n x)(go:output G n k u tr V0 A passed Z):derives G Z.
Proof.
 eapply(ArithmeticFusedStampedClassifierSquare.at_site G Q N F T R budget v r p q root s D C V0 j f a X U V c0 i0 d0 j0 tr hc ha x A b B Z base mn pt prod normal parts fn arg).
 intros J e old m initial copied.
 eapply(ArithmeticFusedStampedClassifierSquare.sweep J(rr e sweep)(rn e n)(rn e B)(rn e x)(rn e xl)(rn e passed)(rn e vl)old _
 ltac:(unfold tables in tp;lift m tp ArithmeticLiftedPassProgram.model_ren)ltac:(lift m mp model_rename)ltac:(lift m step ArithmeticLiftedPassFunctionality.seen_ren)
 copied(sm _ _ _ _ _ m sb)(sm _ _ _ _ _ m sx)).
 intros H g fresh more scope edge;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in scope;repeat rewrite rename_term_comp in edge.
 pose(both:=join _ _ _ _ _ m more). pose(fg:=fun i=>g(e i)).
 apply(go H fg(rn fg B)(rn g old)fresh both);[pose proof(both _ prod)as z;cbn[rename_formula]in z;shapes z;exact z|exact scope|exact edge|].
 destruct initial as [W[R0[mm row0]]];exists(rn g W),(rn g R0);split;[lift more mm model_rename|].
 pose proof(more _ row0)as z;rewrite fact_rename in z;cbn[map]in z;rewrite !rename_term_comp in z;exact z.
Qed.

Lemma output_up G n k u tr V0 A passed Z J e(m:mv G J e)(go:output G n k u tr V0 A passed Z):
 output J(rn e n)(rn e k)(rn e u)(rn e tr)(rn e V0)(rn e A)(rn e passed)(rename_formula e Z).
Proof.
 intros H g B old fresh more prod scope edge initial;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in prod;repeat rewrite rename_term_comp in scope;repeat rewrite rename_term_comp in edge;repeat rewrite rename_term_comp in initial.
 exact(go H _ B old fresh(join _ _ _ _ _ m more)prod scope edge initial).
Qed.

Theorem at_mark G label K N F T R budget v r p q root s D C V0 j f a X U V c0 i0 d0 j0 tr hc ha A b x sweep xl passed vl
 table name rank ua original_body vb ca av cb bv g al bl height Z
 (Q:=ArithmeticSelectedStampWitness.obs label)(M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)
 (base:basis G Q F T R budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a X U V c0 i0 d0 j0 tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(arg:derives G(raw Q k u a x))
 (mark:derives G(signed label table(r 0)(r 1)(r 2)(r 3)name rank ua original_body vb ca av cb bv g al bl height))
 (tp:derives G(tables sweep))(mp:derives G(model(sweep 3)(sweep 2)(Succ(sweep 3))))(step:derives G(swept sweep n x xl passed vl))
 (go:output G n k u tr V0 A passed Z):derives G Z.
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base)).
 assert(hit:derives G(Eq u(lam A b))).
 {eapply(ArithmeticFusedStampedFiring.select G Q N j n k(s 1)u f a X U V c0 i0 d0 j0 tr hc ha A b _ mq mn normal parts fn).
  intros J e nm m _ _ callee _;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename;exact callee. }
 pose(rs:=ArithmeticFusedPathDeclarationProductFormation.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base credit mk lim mn).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(dep:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 pose(original:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parts)))).
 pose(sx:=ArithmeticFusedSortedOperand.raw_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs bs dep pt original arg).
 eapply(ArithmeticFusedRetainedCalleeFormation.at_mark G label table name rank g al bl height original_body Q F T R budget v r p q root s D C V0 ua vb ca av cb bv A b Z base pt eq_refl mark hit).
 intros J e B m prod cert0.
 pose(bas:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base).
 pose proof(m _ pt)as pt1;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pt1.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ mark)))as before;cbn[rename_formula]in before;shapes before.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mark)))))as grade;rewrite ArithmeticRankedLookupInterfaces.grades_ren in grade.
 pose proof(m _ hit)as callee;cbn[rename_formula]in callee;shapes callee.
 pose(bounds:=ArithmeticFusedRetainedCalleeFormation.input_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bas pt1 before grade callee prod).
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready bas))).
 pose(children:=ArithmeticFusedZeroHead.children J(rename_parameters e M) ArithmeticBinaryConstructors.PiNode(rn e n)(rn e A)B mm(and_left _ _ _ cert0)).
 assert(nn:derives J(Le(Succ(rn e n))(iterate 652(rn e v)))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(and_left _ _ _ (and_right _ _ _ bounds))|].
   eapply transitive with(t:=iterate 1(rn e v));[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]. }
 pose(sb:=ArithmeticFusedRetainedPaidReturn.scope J(rename_parameters e M)(rn e v)(Succ(rn e n))B mm(and_left _ _ _ (ArithmeticFusedPathDeclarationHead.funds bas))
 nn(transitive _ _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ bounds))))(height_monotone 85 652 ltac:(lia) J(rn e v)))(and_right _ _ _ children)).
 eapply(advance J(rename_parameters e Q)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)
 (rn e V0)(rn e j)(rn e f)(rn e a)(rn e X)(rn e U)(rn e V)(rn e c0)(rn e i0)(rn e d0)(rn e j0)(rn e tr)(rn e hc)(rn e ha)(rn e A)(rn e b)B(rn e x)
 (rr e sweep)(rn e xl)(rn e passed)(rn e vl)_ bas ltac:(lift m mn conditions_rename)pt1 prod).
 - pose proof(m _ normal)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;shapes z;exact z.
 - lift m parts ArithmeticFusedPathDeclarationApplicationSource.mixture_ren.
 - pose proof(m _ fn)as z;rewrite fact_rename in z;cbn[map]in z;shapes z;exact z.
 - lift m arg fact_rename.
 - unfold tables in tp;lift m tp ArithmeticLiftedPassProgram.model_ren.
 - lift m mp model_rename.
 - lift m step ArithmeticLiftedPassFunctionality.seen_ren.
 - exact sb.
 - exact(sm _ _ _ _ _ m sx).
 - exact(output_up _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.

Theorem compare G label K N F T R budget v r p q root s D C V0 j f a U V c0 i0 d0 j0 tr hc ha A b x
  pass full_end full_len full_word full_index y
  body_pass arg_pass passed last len L index result word steps whole sweep xl vl c cv d dv
  table name rank ua original_body vb ca av cb bv g al bl height
 (Q:=ArithmeticSelectedStampWitness.obs label)(M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)
 (base:basis G Q F T R budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(fit:derives G(Le j(low Q)))(prev:derives G(stamp Q K N F v r j))
 (normal:derives G(nf N(Succ n)(app f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a(srt c)U V c0 i0 d0 j0 tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(sub:derives G(raw Q k u a x))
 (full_frame:derives G(frame pass))(full_pos:derives G(pos pass n x full_end full_len full_word full_index y))
 (start:derives G(Le x(pass 0)))(full_charge:derives G(fee pass full_len v))(ny:derives G(nf M n y))
 (mark:derives G(signed label table(r 0)(r 1)(r 2)(r 3)name rank ua original_body vb ca av cb bv g al bl height))
 (fb:derives G(frame body_pass))(fa:derives G(frame arg_pass))(pay:derives G(fee body_pass whole v))(size:derives G(Le(arg_pass 0)(iterate 650 v)))
 (nr:derives G(nf M n result))
 (run:derives G(ArithmeticTypedSourceParallelContractum.next body_pass n b passed word steps result))
 (loc:derives G(pos arg_pass n passed last len L index y))
 (tp:derives G(tables sweep))(mp:derives G(model(sweep 3)(sweep 2)(Succ(sweep 3))))(step:derives G(swept sweep n x xl passed vl))
 (lower:(derives G(ArithmeticFusedSortGradeInduction.prior M rank)+derives G(Le rank(Succ(Succ Zero))))%type)
 (seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):derives G(And(Eq c d)(Eq cv dv)).

Proof.
 eapply(at_mark G label K N F T R budget v r p q root s D C V0 j f a(srt c)U V c0 i0 d0 j0 tr hc ha A b x sweep xl passed vl
 table name rank ua original_body vb ca av cb bv g al bl height _ base credit mk mn lim bs pt normal parts fn sub mark tp mp step).
 intros J e B old fresh m exposed scope edge [W[tab[mr initial]]].
 eapply(ArithmeticFusedStampedFiring.at_histories J(ArithmeticSelectedStampWitness.ren e label)(rename_parameters e K)(rename_parameters e N)(Oren e F)
 (rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)(rn e V0)(rn e j)(rn e f)(rn e a)(rn e U)(rn e V)
 (rn e c0)(rn e i0)(rn e d0)(rn e j0)(rn e tr)(rn e hc)(rn e ha)(rn e A)(rn e b)B(rn e x)(rr e pass)(rn e full_end)(rn e full_len)(rn e full_word)(rn e full_index)(rn e y)
 (rr e body_pass)(rr e arg_pass)(rn e passed)(rn e last)(rn e len)(rn e L)(rn e index)(rn e result)(rn e word)(rn e steps)(rn e whole)old fresh W tab(rn e c)(rn e cv)(rn e d)(rn e dv)
 (rn e table)(rn e name)(rn e rank)(rn e ua)(rn e original_body)(rn e vb)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e g)(rn e al)(rn e bl)(rn e height)
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base) ltac:(it_up m credit)ltac:(lift m mk conditions_rename)ltac:(lift m mn conditions_rename)
 ltac:(pose proof(m _ lim)as z;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in z;exact z)ltac:(it_up m bs)ltac:(it_up m bn)
 ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)(m _ fit)ltac:(lift m prev ArithmeticFusedOperandStamp.row_ren)).
 - pose proof(m _ normal)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;shapes z;exact z.
 - pose proof(m _ parts)as z;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren in z;shapes z;exact z.
 - pose proof(m _ fn)as z;rewrite fact_rename in z;cbn[map]in z;shapes z;exact z.
 - lift m sub fact_rename.
 - exact exposed.
 - lift m full_frame ArithmeticParallelPassObservation.frame_rename.
 - lift m full_pos ArithmeticFusedMarkedOperandHistory.position_ren.
 - exact(m _ start).
 - lift m full_charge ArithmeticFusedPaidFiringRead.fields_ren.
 - lift m ny ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift m mark ArithmeticFusedObservedVariableGrade.owner_ren.
 - lift m fb ArithmeticParallelPassObservation.frame_rename.
 - lift m fa ArithmeticParallelPassObservation.frame_rename.
 - lift m pay ArithmeticFusedPaidFiringRead.fields_ren.
 - it_up m size.
 - exact scope.
 - lift m nr ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift m run ArithmeticTypedSourceParallelContractum.next_rename.
 - lift m loc ArithmeticFusedMarkedOperandHistory.position_ren.
 - exact edge.
 - exact mr.
 - exact initial.
 - destruct lower as [ih|two];[left;lift m ih ArithmeticFusedSortGradeInduction.prior_ren|right;exact(m _ two)].
 - lift m seen ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - unfold num in code;lift m code fact_rename.
Qed.
End ArithmeticFusedStampedPhysicalReturn.
Print Assumptions ArithmeticFusedStampedPhysicalReturn.at_mark.
Print Assumptions ArithmeticFusedStampedPhysicalReturn.compare.
