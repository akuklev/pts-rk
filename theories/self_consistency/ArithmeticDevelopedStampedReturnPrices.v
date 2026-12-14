(** Compare a paid physical classifier read using its single actual stamp. *)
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
Module ArithmeticDevelopedStampedReturnPrices.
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

Theorem at_read G Q K F T R budget v r tick n E D z C cb U B raw0 script V L H
 Y aa ai bb bi Z ea ei eb ej
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n Zero E D z))
 (source:derives G(occ Q tick(Succ n)E C(srt cb)))(normal:derives G(nf M(Succ n)C))
 (decl:derives G(Eq C(pi U B)))(output:derives G(Eq V(pi L H)))
 (run:derives G(row K n Zero z C raw0 script V))(my:derives G(models Y))(mz:derives G(models Z))
 (before:derives G(grades Y(Succ n)E U B aa ai bb bi))(after:derives G(grades Z n D L H ea ei eb ej)):
 derives G(And(Eq ei ai)(Eq ej bi)).
Proof.
 pose(prefix:=ArithmeticDevelopedStampPrefix.earlier _ _ _ _ _ _ _ _ _ _ _ res fit stamp).
 pose(orig:=ArithmeticDevelopedDeclaredComponentGrades.occurrence_equal _ _ _ _ _ _ _ _ _ (eq_reflexivity G E)decl source).
 assert(norm:derives G(nf M(Succ n)(pi U B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 assert(pair:derives G(row K n Zero z(pi U B)raw0 script(pi L H))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ run)]|
    eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ run)]];eqs. }
 exact(ArithmeticDevelopedDeclaredComponentGrades.at_codomain G Q K F T R budget v r tick tick n E D z U B cb raw0 script L H
 Y aa ai bb bi Z ea ei eb ej res prefix(reflexive G tick)fit geo orig norm pair my mz before after).
Qed.

Lemma at_observer G Q K F T R budget v r tick X Z Y q depth n D z A t C cb label raw0 script V L H
 ea ei eb ej i j
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n Zero(xt D A)D z))
 (source:derives G(occ Q tick(Succ n)(xt D A)C(srt cb)))(normal:derives G(nf M(Succ n)C))
 (output:derives G(Eq V(pi L H)))(run:derives G(row K n Zero z C raw0 script V))
 (mx:derives G(conditions(model X)))(my:derives G(models Y))(after:derives G(grades Y n D L H ea ei eb ej))
 (table:derives G(chart X Z))(src_model:derives G(rank(signed_source X)))
 (bank:derives G(rank q))(child:derives G(node X Z(Succ n)(xt D A)t C label))
 (reading:derives G(read0 q depth t label i j)):derives G(And(Eq ei i)(Eq ej j)).
Proof.
 eapply(ArithmeticDevelopedSelectedBody.from_observer G q depth X Z(Succ n)(xt D A)t C label i j _ table src_model child bank reading).
 intros J f a more _ data;cbn [rename_formula].
 pose(before:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(shape:=and_left _ _ _ (and_right _ _ _ data)).
 pose(both:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 eapply(at_read J(rename_parameters f Q)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f tick)(rn f n)
    (xt(rn f D)(rn f A))(rn f D)(rn f z)(rn f C)(rn f cb)(a 0)(a 4)(rn f raw0)(rn f script)(rn f V)(rn f L)(rn f H)
    (model(rx f X))(a 3)(rn f i)(a 9)(rn f j)(rename_parameters f Y)(rn f ea)(rn f ei)(rn f eb)(rn f ej)both).
 - lift more stamp ArithmeticFusedOperandStamp.row_ren.
 - exact(more _ fit).
 - pose proof(more _ geo)as x;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in x;exact x.
 - pose proof(more _ source)as x;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in x;exact x.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact shape.
 - pose proof(more _ output)as x;cbn[rename_formula]in x;rewrite ArithmeticBinaryConstructors.binary_rename in x;exact x.
 - lift more run ArithmeticCapturedBinderRows.row_ren.
 - apply ArithmeticTypedSourceTransfer.joint;lift more mx conditions_rename.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - rewrite ArithmeticBinaryConstructors.binary_rename in before;exact before.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
Theorem signed_body G Q K F T R budget v r tick X Z Y p depth n D z A t C cb label raw0 script V L H
 ea ei eb ej
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(stamp:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(geo:derives G(scene Q F v r n Zero(xt D A)D z))
 (source:derives G(occ Q tick(Succ n)(xt D A)C(srt cb)))(normal:derives G(nf M(Succ n)C))
 (output:derives G(Eq V(pi L H)))(run:derives G(row K n Zero z C raw0 script V))
 (mx:derives G(conditions(model X)))(my:derives G(models Y))(after:derives G(grades Y n D L H ea ei eb ej))
 (table:derives G(chart X Z))(src_model:derives G(rank(signed_source X)))
 (bank:derives G(ArithmeticUniformStampObservers.models p))(child:derives G(node X Z(Succ n)(xt D A)t C label)):
 calibrated G p depth t label ei ej.
Proof.
 intros J f i j more reading.
 eapply(at_observer J(rename_parameters f Q)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f tick)(rx f X)(rn f Z)
 (rename_parameters f Y)(pars(rr f p))(rn f depth)(rn f n)(rn f D)(rn f z)(rn f A)(rn f t)(rn f C)(rn f cb)(rn f label)
 (rn f raw0)(rn f script)(rn f V)(rn f L)(rn f H)(rn f ea)(rn f ei)(rn f eb)(rn f ej)i j
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)).
 - lift more stamp ArithmeticFusedOperandStamp.row_ren.
 - exact(more _ fit).
 - pose proof(more _ geo)as x;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in x;exact x.
 - pose proof(more _ source)as x;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in x;exact x.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - pose proof(more _ output)as x;cbn[rename_formula]in x;rewrite ArithmeticBinaryConstructors.binary_rename in x;exact x.
 - lift more run ArithmeticCapturedBinderRows.row_ren.
 - lift more mx conditions_rename.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
 - lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more src_model).
 - pose proof(more _ bank)as bs;rewrite ArithmeticUniformStampObservers.models_ren in bs;field bs.
 - pose proof(more _ child)as x;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in x;exact x.
 - exact reading.
Qed.
End ArithmeticDevelopedStampedReturnPrices.
Print Assumptions ArithmeticDevelopedStampedReturnPrices.at_read.
Print Assumptions ArithmeticDevelopedStampedReturnPrices.signed_body.
