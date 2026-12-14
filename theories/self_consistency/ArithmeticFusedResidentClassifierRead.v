(** A selected declaration has a compact substitution and read in the actual
    source window. The offset value is normal at every retained depth. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaOperand ArithmeticFusedHiddenRawHistory ArithmeticFusedResidentSelectedGrades
 ArithmeticFusedRetainedSelectedDomain ArithmeticFusedRetainedPaidReturn ArithmeticFusedSelectedSortHead ArithmeticFusedPathDeclarationSourceGrade
 ArithmeticFusedLambdaOperandRows ArithmeticFusedOuterCompareRows ArithmeticCapturedBinderRows ArithmeticDiscreteOrder ArithmeticFactTransport.
Module ArithmeticFusedResidentClassifierRead.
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
Lemma normal G Q K N F T R budget v r n k C D u V t B (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (old:derives G(ty Q(Succ n)C t B))(lk:derives G(get Q C k B)):derives G(nf M n V).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(root:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(amount:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ cfg(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;B]1 lk))).
 pose(ds:=ArithmeticFusedResidentSelectedGrades.context_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs loc(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 old)).
 pose(judgments:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)k D u V(r 7)(r 8)mf root(and_left _ _ _ pt)(ArithmeticCallBounds.forget_successor _ _ _ amount)ds).
 pose(age0:=and_left _ _ _ (and_right _ _ _ loc)).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ judgments))];eqs.
Qed.

Lemma raw_value G e mid stop grade v q K F T R budget r n k C D u V t B (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(lk:derives G(get Q C k B))(cap:derives G(Le v(syntax_bound K))):
 derives G(And(raw K k u B V)(Le V v)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs). pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(ub:=ArithmeticFusedHiddenRawHistory.offset G e mid stop grade v q K F T R budget r n k C D u V t B w rs dep pt seed0 old).
 pose(germ:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage w))).
 pose(bd:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)germ).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)bd)).
 pose(bb:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 old)bd).
 pose(top:=height_monotone 58 79 ltac:(lia)G(digit mid)).
 pose(first:=transitive _ _ _ _ (height_monotone 79 384 ltac:(lia)G(digit mid))(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(bound:=transitive _ _ _ _ first(increasing 652 G v)).
 pose(sc0:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ pay)(transitive _ _ _ _ nn(transitive _ _ _ _ top bound))
   (transitive _ _ _ _ ub bound)(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(sc1:=ArithmeticFusedSelectedSortHead.classifier_scope _ _ _ _ _ _ _ mq mm
  (ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)pay)old).
 eapply(ArithmeticFusedHiddenRawHistory.raw_sweeps G e mid stop grade v q K n k u B Zero _ w mk cap sc0 sc1 cut(transitive _ _ _ _ nn top)ub(transitive _ _ _ _ bb top)(zero _ _)).
 intros J g x more copied _ bx _;cbn[rename_formula];rewrite fact_rename.
 pose(eq0:=ArithmeticFusedResidentBetaOperand.raw_classifier J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g M)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g V)(rn g B)x(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)
 ltac:(lift more loc ArithmeticFusedOperandScene.scene_ren)ltac:(lift more pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)ltac:(lift more lk fact_rename)copied).
 pose(back:=symmetry _ _ _ eq0). apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact copied];eqs|eapply left_equality;[exact back|exact bx]].
Qed.

Theorem at_point G e mid stop grade v q K F T R budget r n k C D u V t B X (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))(lk:derives G(get Q C k B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (go:forall J g d,mv G J g->derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g B)(rn g V)d(rn g V))->derives J(rename_formula g X)):
 derives G X.
Proof.
 pose(pair:=raw_value G e mid stop grade v q K F T R budget r n k C D u V t B w rs loc pt seed0 old lk(transitive _ _ _ _ (increasing 1077 G v)bs)).
 pose(norm:=normal G Q K M F T R budget v r n k C D u V t B rs loc pt old lk).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)(and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)))).
 eapply(ArithmeticFusedOuterCompareRows.open_quote G K n V X(ArithmeticFusedLambdaOperandRows.quote G M K v n V mm mk bs bn nn(and_right _ _ _ pair)norm)).
 intros J g m d rd;apply(go J g d m);apply and_intro;[lift m (and_left _ _ _ pair) fact_rename|exact rd].
Qed.
End ArithmeticFusedResidentClassifierRead.
Print Assumptions ArithmeticFusedResidentClassifierRead.at_point.
