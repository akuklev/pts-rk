(** The source chart of a literal operand gets the prices of its classifier's
    actual substituted product, including underneath retained binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerProductClock ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticGreedyClassifierGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerComponentGrades ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticDevelopedClassifierNormal ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingNormality ArithmeticTypedSourceProductTyping ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedComponentApplicationClock.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedStampPrefix ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticDevelopedSelectedBody ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison
 ArithmeticUniformRankedNodes ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticDevelopedReturnedBinderGrades.
From PTSrk.SelfConsistency Require Import ArithmeticLambdaClassifierComponents ArithmeticFusedPathDeclarationNestedLambda
 ArithmeticDevelopedReturnedBinderOrigin ArithmeticFusedCompactVariableOrigin ArithmeticFusedOccurrenceCopyInterfaceUse.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredOperandClock ArithmeticFusedZeroHead.
Module ArithmeticDevelopedCopiedOperandPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation tickrow:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.

Local Abbreviation earlier:=ArithmeticDevelopedCallerComponentGrades.earlier.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation cmp:=ArithmeticFusedPathDeclarationRootProduct.compare.
Local Abbreviation app:=(binary TApp).


Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation model:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation ck:=conditions.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation signed_source:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation calibrated:=ArithmeticDevelopedReturnedBinderGrades.calibrated.


Local Abbreviation lam:=(binary TLam).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.

(** A paid read of a product's substitution supplies the two grade
    numbers for the original product. Its original sort codes are retained. *)
Lemma with_prices G X K F T R budget v r tick n k E D u U cb ann B raw0 script L H Y ca i db j target
 (Q:=model X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n k E D u))
 (orig:derives G(occ Q tick(Succ n)E U(srt cb)))(normal:derives G(nf M(Succ n)U))
 (shape:derives G(Eq U(pi ann B)))(rd:derives G(row K n k u U raw0 script(pi L H)))
 (my:derives G(models Y))(after:derives G(grades Y n D L H ca i db j))
 (go:forall J f a b,mv G J f->derives J(grades(model(rx f X))(Succ(rn f n))(rn f E)(rn f ann)(rn f B)a(rn f i)b(rn f j))->derives J(rename_formula f target)):derives G target.
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 eapply(ArithmeticDevelopedCallerProductClock.at_product_in G Q M tick(Succ n)E U(srt cb)ann B _ mq mm fit
  (ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ orig normal)shape).
 intros J f prev a ai b bi c cv more age fields0.
 pose(Y1:=rx f X);pose(M1:=rename_parameters f M);pose(cfg1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose(rc:=ltac:(lift more mq conditions_rename):derives J(conditions(model Y1))).
 pose(rank0:=ArithmeticDevelopedDeclaredComponentGrades.source_grades _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fields0).
 pose proof(more _ shape)as tt0;cbn[rename_formula]in tt0;rewrite ArithmeticBinaryConstructors.binary_rename in tt0.
 assert(below:derives J(Le prev(rn f tick))).
 { eapply right_equality;[apply symmetry;exact age|apply ArithmeticOrderDeductions.successor_right,reflexive]. }
 pose(bound:=more _ fit).
 pose(past:=ArithmeticDevelopedStampPrefix.earlier _ _ _ _ _ _ _ _ _ _ _ cfg1 bound ltac:(lift more stamp ArithmeticFusedOperandStamp.row_ren)).
 pose(strict:=right_equality _ _ _ _ (symmetry _ _ _ age)(reflexive J(Succ prev))).
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ past strict)as clock;rewrite ArithmeticFusedOperandStamp.inst_row in clock.
 pose proof(more _ rd)as run;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in run.
 assert(run0:derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(pi(rn f ann)(rn f B))(rn f raw0)(rn f script)(pi(rn f L)(rn f H)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ run)]|exact(and_right _ _ _ run)];eqs. }
 pose(out:=ArithmeticDevelopedDeclaredComponentGrades.at_cutoff J(model Y1)(rename_parameters f K)M1(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 prev(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f ann)(rn f B) _ a ai b bi c cv(rn f raw0)(rn f script)(rn f L)(rn f H)
 cfg1 clock(transitive _ _ _ _ below bound)ltac:(lift more geo ArithmeticFusedOperandScene.scene_ren)fields0 run0).
 pose(prices:=ArithmeticFusedPathDeclarationRootProduct.compare J M1(rename_parameters f Y) _ _ _ _ _ _ _ _ _ _ _ _
 (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mm conditions_rename))ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)
 out ltac:(lift more after ArithmeticRankedLookupInterfaces.grades_ren)).
 apply(go J f a b more).
 apply and_intro;apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ rank0))| |exact(and_left _ _ _ (and_right _ _ _ rank0))|].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ rank0))];repeat first[split|apply eq_reflexivity|exact(and_left _ _ _ prices)|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ rank0))];repeat first[split|apply eq_reflexivity|exact(and_right _ _ _ prices)|exact tt].
Qed.

Lemma at_product G X Z K F T R budget v r tick n k E D u x l U cb ann body B raw0 script L H
 Y ca i db j
 (Q:=model X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n k E D u))
 (orig:derives G(occ Q tick(Succ n)E U(srt cb)))(normal:derives G(nf M(Succ n)U))
 (source:derives G(node X Z(Succ n)E x U l))(table:derives G(chart X Z))
 (body0:derives G(Eq x(lam ann body)))(shape:derives G(Eq U(pi ann B)))
 (rd:derives G(row K n k u U raw0 script(pi L H)))(my:derives G(models Y))(after:derives G(grades Y n D L H ca i db j)):
 derives G(read0(signed_source X)(Succ n)x l i j).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 eapply(with_prices G X K F T R budget v r tick n k E D u U cb ann B raw0 script L H Y ca i db j _
  res stamp fit geo orig normal shape rd my after).
 intros J f a b more rank0;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren;pose(Y1:=rx f X).
 pose proof(more _ source)as src0;rewrite ArithmeticFusedSelectedTypedMark.row_ren in src0.
 pose proof(more _ body0)as xx;cbn[rename_formula]in xx;rewrite ArithmeticBinaryConstructors.binary_rename in xx.
 pose proof(more _ shape)as tt0;cbn[rename_formula]in tt0;rewrite ArithmeticBinaryConstructors.binary_rename in tt0.
 assert(signed:derives J(node Y1(rn f Z)(Succ(rn f n))(rn f E)(lam(rn f ann)(rn f body))(pi(rn f ann)(rn f B)) (rn f l))).
 { eapply ArithmeticFactTransport.transport;[|exact src0];eqs. }
 pose(seed:=ArithmeticFusedPathDeclarationNestedLambda.reading J Y1(rn f Z)(Succ(rn f n))(rn f E)(rn f ann)(rn f body)(rn f ann)(rn f B) a(rn f i)b(rn f j)(rn f l)
 ltac:(lift more mq conditions_rename) ltac:(lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren)signed rank0).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point J(signed_source Y1)(Succ(rn f n))(lam(rn f ann)(rn f body))(rn f l)(rn f x)(rn f l)(rn f i)(rn f j)xx(eq_reflexivity _ _)seed).
Qed.

Theorem at_operand G X Z K F T R budget v r tick n k E D u x l U cb ann body raw0 script L H Y ca i db j
 (Q:=model X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n k E D u))
 (orig:derives G(occ Q tick(Succ n)E U(srt cb)))(normal:derives G(nf M(Succ n)U))
 (source:derives G(node X Z(Succ n)E x U l))(table:derives G(chart X Z))(original:derives G(typed Q(Succ n)E x U))
 (body0:derives G(Eq x(lam ann body)))(rd:derives G(row K n k u U raw0 script(pi L H)))
 (my:derives G(models Y))(after:derives G(grades Y n D L H ca i db j)):
 derives G(read0(signed_source X)(Succ n)x l i j).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 assert(no:derives G(nf Q(Succ n)(lam ann body)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ original)];eqs).
 assert(ty0:derives G(ty Q(Succ n)E(lam ann body)U))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ original)];eqs).
 eapply(ArithmeticLambdaClassifierComponents.choose G Q(Succ n)E ann body U _ mq no ty0).
 intros J f B more decl;rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 eapply(at_product J(rx f X)(rn f Z)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f tick)
 (rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f x)(rn f l)(rn f U)(rn f cb)(rn f ann)(rn f body)B
 (rn f raw0)(rn f script)(rn f L)(rn f H)(rename_parameters f Y)(rn f ca)(rn f i)(rn f db)(rn f j)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)).
 - lift more stamp ArithmeticFusedOperandStamp.row_ren.
 - exact(more _ fit).
 - lift more geo ArithmeticFusedOperandScene.scene_ren.
 - pose proof(more _ orig)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in o;exact o.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift more source ArithmeticFusedSelectedTypedMark.row_ren.
 - lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - pose proof(more _ body0)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - exact decl.
 - pose proof(more _ rd)as a;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
(** Read a literal operand directly from its caller's paid typing clock.
    The domain occurrence and the stamp used for that read are both at
    the predecessor recovered from the caller's rule. *)
Theorem at_parent G X Z K F T R budget v r tick n k E D u fn x l C U ann body raw0 script L H Y ca i db j
 (Q:=model X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n k E D u))
 (parent:derives G(ArithmeticFusedPathDeclarationApplicationSource.observed Q Q tick(Succ n)E(app fn x)C))
 (source:derives G(node X Z(Succ n)E x U l))(table:derives G(chart X Z))(original:derives G(typed Q(Succ n)E x U))
 (body0:derives G(Eq x(lam ann body)))(rd:derives G(row K n k u U raw0 script(pi L H)))
 (my:derives G(models Y))(after:derives G(grades Y n D L H ca i db j)):
 derives G(read0(signed_source X)(Succ n)x l i j).
Proof.
 pose(check:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 eapply(ArithmeticDevelopedRegisteredOperandClock.at_observer G Q Q K F T R budget v r tick(Succ n)E fn x C U _
   res paid fit check parent(and_left _ _ _ original)).
 intros J f pred cod c av b bv raw1 hc ha more age small stamp mix.
 rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren.
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose(fnty:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ mix))).
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed _ _ _ _ _ _ _ _ ltac:(lift more check conditions_rename)
  (ArithmeticFusedPathDeclarationProductRanks.normal res1)(ArithmeticFusedPathDeclarationProductRanks.qsize res1)(ArithmeticFusedPathDeclarationProductRanks.paid res1)fnty).
 pose(dom:=and_left _ _ _ (ArithmeticTypedSourceProductTyping.normal_children J(dst(Oren f F)(rn f T)(rn f R))(Succ(rn f n))(rn f U)cod
   (ArithmeticFusedPathDeclarationProductRanks.normal res1)normal)).
 eapply(at_operand J(rx f X)(rn f Z)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)pred
  (rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f x)(rn f l)(rn f U)c(rn f ann)(rn f body)
  (rn f raw0)(rn f script)(rn f L)(rn f H)(rename_parameters f Y)(rn f ca)(rn f i)(rn f db)(rn f j)
  res1 stamp small ltac:(lift more geo ArithmeticFusedOperandScene.scene_ren)
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mix)))dom).
 - lift more source ArithmeticFusedSelectedTypedMark.row_ren.
 - lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - pose proof(more _ original)as z;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in z;exact z.
 - pose proof(more _ body0)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - pose proof(more _ rd)as z;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
Theorem at_original G X Z K F T R budget v r n k E D u fn x C o ann body raw0 script L H Y ca i db j
 (Q:=model X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(tickrow Q K M F v r(ord Q)))
 (geo:derives G(scene Q F v r n k E D u))(caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)E fn x C o))
 (source:derives G(node X Z(Succ n)E x(o 0)(o 12)))(table:derives G(chart X Z))
 (body0:derives G(Eq x(lam ann body)))(rd:derives G(row K n k u(o 0)raw0 script(pi L H)))
 (my:derives G(models Y))(after:derives G(grades Y n D L H ca i db j)):
 derives G(read0(signed_source X)(Succ n)x(o 12)i j).
Proof.
 pose(check:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res));pose(head:=and_left _ _ _ caller).
 assert(parent:derives G(typed Q(Succ n)E(app fn x)C))by(apply and_intro;field head).
 assert(arg:derives G(typed Q(Succ n)E x(o 0)))by(apply and_intro;[field head|exact(ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode(Succ n)fn x check(and_left _ _ _ head))]).
 exact(at_parent G X Z K F T R budget v r(ord Q)n k E D u fn x(o 12)C(o 0)ann body raw0 script L H Y ca i db j
   res paid(reflexive _ _)geo(ArithmeticFusedSymbolicRecursiveTyping.initial G Q(Succ n)E(app fn x)C check parent)source table arg body0 rd my after).
Qed.
End ArithmeticDevelopedCopiedOperandPrices.
Print Assumptions ArithmeticDevelopedCopiedOperandPrices.at_operand.
Print Assumptions ArithmeticDevelopedCopiedOperandPrices.at_original.
