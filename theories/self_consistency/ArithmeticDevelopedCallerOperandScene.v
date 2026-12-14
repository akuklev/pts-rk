(** Construct the zero-cutoff substitution scene from the actual caller operand and declaration. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerComponentGrades ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingNormality ArithmeticTypedSourceProductTyping ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedComponentApplicationClock.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticDevelopedDeclaredComponentGrades ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticProjectedBinderWeakening ArithmeticProjectedSortedLookup ArithmeticProjectedBinderOffsets
 ArithmeticFusedPathDeclarationOlderStep ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedPathDeclarationSourcePrefix
 ArithmeticSourceBinderOffsets ArithmeticProjectedBinderBudget ArithmeticOffsetOutputObserver ArithmeticFusedPathDeclarationAllocation ArithmeticTypedSingleModelLimits ArithmeticFusedZeroHead.
Module ArithmeticDevelopedCallerOperandScene.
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

Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation xt0:=(binary GExtend).
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation settings_model:=ArithmeticSelectedStampWitness.obs.
Definition root n D x A c i (j:nat):=nth j [n;D;x;A;Zero;Zero;Zero;c;i] Zero.

Lemma at_root G Q K N F T R budget v r
 (res:sup G Q K N F T R budget v r)(child:derives G(typed Q(r 0)(r 1)(r 2)(r 3)))
 (size:derives G(Le(xt(r 1)(r 3))(normal_bound Q))):derives G(scene Q F v r(r 0)Zero(xt(r 1)(r 3))(r 1)(r 2)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(incl:=ArithmeticFusedPathDeclarationProductRanks.incl res);pose(mq:=and_left _ _ _ rd).
 pose(al:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd))))).
 pose(small:=ArithmeticFusedPathDeclarationProductRanks.qsize res);pose(syn:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(Dsize:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1(and_left _ _ _ child)).
 apply and_intro;[apply ArithmeticFusedSymbolicTargetWindow.initial;eapply transitive;[exact Dsize|eapply transitive;[exact(and_right _ _ _ small)|apply increasing]]|apply and_intro].
 - apply arithmetic,addition_zero.
 - apply and_intro.
   + eapply ArithmeticFusedSymbolicOffsetEvidence.pack with(V:=r 3).
     apply and_intro;[exact(ArithmeticProjectedBinderOffsets.initial _ _ _ _ _ _ _ _ (and_left _ _ _ al)start)|apply and_intro].
     * exact(ArithmeticProjectedSortedLookup.initial G F budget Q(r 1)(r 3)al mq syn).
     * apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G Q(dst F T R) ArithmeticNormalizedProgram.Typing _ incl(and_left _ _ _ child))|
       exact(ArithmeticTypedSourceTransfer.auxiliary G Q(dst F T R) ArithmeticNormalizedProgram.Normal _ incl(and_right _ _ _ child))].
   + apply and_intro;[apply ArithmeticFusedSymbolicDeclarationMap.initial|apply and_intro].
     * exact(ArithmeticFusedPathDeclarationSelected.initial _ _ _ _ _ _ _ (r 1)rd).
     * apply and_intro;[exact(ArithmeticFusedPathDeclarationOlderStep.initial _ _ _ _ _ _ _ rd)|
       apply imp_intro,under;exact(ArithmeticFusedPathDeclarationSourcePrefix.initial _ _ _ _ _ _ _ rd size)].
Qed.
Theorem at_application G X F T R budget v n D fn x L H o U B Y aa ai bb bi Z ea ei eb ej
 (Q:=settings_model X)(M:=dst F T R)(r:=root n D x(o 0)(o 2)(o 3))
 (res:sup G Q Q M F T R budget v r)(past:derives G(earlier Q Q M F v r(ord Q)))
 (original:derives G(origin X n D fn x(pi L H)o))(literal:derives G(Eq(o 1)(pi U B)))
 (my:derives G(models Y))(ms:derives G(models Z))
 (before0:derives G(grades Y(Succ n)(xt D(o 0))U B aa ai bb bi))(after0:derives G(grades Z n D L H ea ei eb ej)):
 derives G(And(Eq ei ai)(Eq ej bi)).
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ original));pose(node:=and_left _ _ _ original).
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 assert(nx:derives G(nf Q n x))by(exact(and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n fn x mq(and_left _ _ _ node)))).
 assert(tx:derives G(typed Q n D x(o 0)))by(apply and_intro;[field parts|exact nx]).
 assert(tb:derives G(ty Q(Succ n)(xt D(o 0))(o 1)(srt(o 4))))by field parts.
 eapply(ArithmeticDevelopedDeclaredComponentGrades.at_application G X F T R budget v r n D fn x L H o U B Y aa ai bb bi Z ea ei eb ej res past original literal).
 - exact(at_root G Q Q M F T R budget v r res tx(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 tb)).
 - exact my.
 - exact ms.
 - exact before0.
 - exact after0.
Qed.
End ArithmeticDevelopedCallerOperandScene.
Print Assumptions ArithmeticDevelopedCallerOperandScene.at_application.
