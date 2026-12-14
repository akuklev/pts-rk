(** Recode the actual argument substitution in the compact checker and replay
    any observed normal operand prefix using the source application's tower. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedHiddenSweepWindow
 ArithmeticProjectedRawInput ArithmeticProjectedInputPrice ArithmeticTypedModelSyntax ArithmeticFusedZeroBinderPrice ArithmeticNeutralSquareHeights ArithmeticSourceLocations
 ArithmeticSourceWindowBudget ArithmeticSourceBinderLayout ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps ArithmeticTowerFixedIteration
 ArithmeticSourceStageConstruction ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticParallelRoundResources ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticFixedOriginOperations ArithmeticFusedSymbolicFreshLookup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticPolynomialWorkerScope ArithmeticNormalizedProgram
 ArithmeticParallelPassObservation ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticSelectedDeclarationTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHiddenRawHistory
 ArithmeticFusedRetainedSelectedDomain ArithmeticFusedRetainedPaidReturn ArithmeticFusedSelectedSortHead ArithmeticFusedPathDeclarationSourceGrade
 ArithmeticFusedLambdaOperandRows ArithmeticFusedOuterCompareRows ArithmeticCapturedBinderRows ArithmeticDiscreteOrder ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHiddenFactorHistories ArithmeticFusedHiddenFactorRead ArithmeticFusedMarkedFundedGrades
 ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedBinderClassifierRows
 ArithmeticBinderSkeletonCertified ArithmeticWorkerBodyAtomicSyntax ArithmeticParallelPassExistence ArithmeticScopeCarrier ArithmeticAuxiliaryScope
 ArithmeticSubstitutionCrossModel ArithmeticArgumentPruning ArithmeticSubstitutionModelRecovery ArithmeticFusedHiddenBinderFactors.
Module ArithmeticFusedResidentArgumentRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation hist:=ArithmeticFusedHiddenSweepWindow.history.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation age:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation get Q C k T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;T]).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Local Abbreviation input:=ArithmeticFusedHiddenFactorHistories.input.
Local Abbreviation obs:=ArithmeticFusedMarkedFundedGrades.observed.
Local Abbreviation small:=ArithmeticFusedHiddenFactorRead.readable.
Definition supplied K v q w n k u t ar:=And(raw K k u t ar)(input v q w n ar).
Lemma supplied_ren K v q w n k u t ar g:rename_formula g(supplied K v q w n k u t ar)=
 supplied(rename_parameters g K)(rn g v)(rr g q)(rn g w)(rn g n)(rn g k)(rn g u)(rn g t)(rn g ar).
Proof. unfold supplied;cbn[rename_formula];rewrite fact_rename,ArithmeticFusedHiddenFactorHistories.input_ren;reflexivity. Qed.
Lemma inputs G e mid stop grade v q K F T R budget r n k C D u V t B ar W S0 (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(mm0:derives G(model W S0(Succ W)))
 (sub0:derives G(fact S0(Succ W)Substitute[k;u;t;ar]))(cap:derives G(Le(iterate 1077 v)(syntax_bound K))):
 derives G(supplied K v q(digit mid)n k u t ar).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(ub:=ArithmeticFusedHiddenRawHistory.offset G e mid stop grade v q K F T R budget r n k C D u V t B w rs dep pt seed0 old).
 pose(germ:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage w))).
 pose(bd:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)germ).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)bd)).
 pose(tt0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 old)bd).
 pose(top:=height_monotone 58 79 ltac:(lia)G(digit mid)).
 pose(first:=transitive _ _ _ _ (height_monotone 79 384 ltac:(lia)G(digit mid))(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(bound:=transitive _ _ _ _ first(increasing 652 G v)).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid rs))
 (transitive _ _ _ _ nn(transitive _ _ _ _ top bound))(transitive _ _ _ _ ub bound)(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 assert(st:sc G(Succ n)t).
 { eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.input_original _ _ mf)|
   exact(ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _
    (ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ cfg)old))]. }
 apply and_intro.
 - eapply(ArithmeticFusedPathDeclarationRawPrice.named G v(syntax_bound K)(syntax_table K)n k u t ar(original_model _ _ (ArithmeticFusedPathDeclarationProductRanks.compact rs))
   (transitive _ _ _ _ (height_monotone 153 1077 ltac:(lia)G v)cap)cut su st
   (transitive _ _ _ _ nn(transitive _ _ _ _ top first))(transitive _ _ _ _ ub first)(transitive _ _ _ _ tt0(transitive _ _ _ _ top first))).
   exists W,S0;split;assumption.
 - exact(ArithmeticFusedHiddenFactorHistories.named G e mid stop grade v q W S0 n k u t ar w mm0 sub0 cut su st
  (transitive _ _ _ _ nn(height_monotone 58 82 ltac:(lia)G _))(transitive _ _ _ _ ub(height_monotone 79 82 ltac:(lia)G _))
  (transitive _ _ _ _ tt0(height_monotone 58 82 ltac:(lia)G _))).
Qed.

Theorem at_subject G e mid stop grade v q K F T R budget r n k C D u t B ar W S0 (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(mm0:derives G(model W S0(Succ W)))
 (sub0:derives G(fact S0(Succ W)Substitute[k;u;t;ar]))(cap:derives G(Le(iterate 1077 v)(syntax_bound K))):
 derives G(supplied K v q(digit mid)n k u t ar).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V m pt;rewrite supplied_ren.
 exact(inputs J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g t)(rn g B)(rn g ar)(rn g W)(rn g S0)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m w)(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)
 ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)pt ltac:(lift m seed0 ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(lift m old ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(lift m mm0 model_rename)ltac:(lift m sub0 fact_rename)ltac:(pose proof(m _ cap)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z)).
Qed.

Theorem observe G e mid stop grade v q K p N n k u t ar an i X
 (w:win G e mid stop grade v q)(mk:derives G(conditions K))(data:derives G(supplied K v q(digit mid)n k u t ar))
 (seen:derives G(obs p N n ar an i))(len:derives G(Le i(Succ grade)))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (go:forall J g h,mv G J g->derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g t)(rn g ar)h(rn g an))->derives J(rename_formula g X)):derives G X.
Proof.
 pose(rd:=ArithmeticFusedMarkedFundedGrades.read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ w(and_right _ _ _ data)len seen mk bs bn).
 eapply(ArithmeticFusedHiddenFactorRead.use _ _ _ _ _ _ _ rd);intros J g h m read0;eapply(go J g h m);apply and_intro;[lift m (and_left _ _ _ data) fact_rename|exact read0].
Qed.
Theorem pure G e mid stop grade v q K F T R budget r n k C D u V t B ar W S0 X (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(nt:derives G(nf M(Succ n)t))
 (grammar:derives G(ArithmeticBinderSkeletonCertified.pure(normal_bound Q)t))(mo:derives G(model W S0(Succ W)))
 (sub0:derives G(fact S0(Succ W)Substitute[k;u;t;ar]))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (go:forall J g h,mv G J g->derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g t)(rn g ar)h(rn g ar))->derives J(rename_formula g X)):derives G X.
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(ub:=ArithmeticFusedHiddenRawHistory.offset G e mid stop grade v q K F T R budget r n k C D u V t B w rs dep pt seed0 old).
 pose(first:=transitive _ _ _ _ (height_monotone 79 384 ltac:(lia)G(digit mid))(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(cap:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)cap)).
 pose(t0:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 old).
 pose(price:=height_monotone 306 1077 ltac:(lia)G v).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G K M M(normal_bound Q)v n k u t X mk mm mm(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))nt t0 grammar cut nn
 (transitive _ _ _ _ ub first)(transitive _ _ _ _ t0 cap)(transitive _ _ _ _ price bs)(transitive _ _ _ _ price bn)).
 intros J g x h m diag.
 pose(endpoint:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ ltac:(lift m mk conditions_rename))ltac:(lift m mo model_rename)
 (and_left _ _ _ diag)ltac:(lift m sub0 fact_rename)).
 eapply(go J g h m);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ diag)| |exact(and_right _ _ _ diag)];eqs.
Qed.
End ArithmeticFusedResidentArgumentRead.
Print Assumptions ArithmeticFusedResidentArgumentRead.at_subject.
Print Assumptions ArithmeticFusedResidentArgumentRead.observe.
Print Assumptions ArithmeticFusedResidentArgumentRead.pure.
