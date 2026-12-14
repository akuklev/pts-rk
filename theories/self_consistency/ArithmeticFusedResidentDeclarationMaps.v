(** Retain the actual normalized declaration in the original offset
    source and extend the three tracked lookup cases at one binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypingContext
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicSortedChildren ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicDeclarationExtension ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedPathDeclaration ArithmeticFusedPathDeclarationOlder ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlderStep
 ArithmeticCapturedBinderRows ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticPolynomialWorkerScope ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticFixedOriginOperations ArithmeticScopeSerialization
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticRankStampNodes ArithmeticDiscreteOrder ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticParallelPassObservation.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOperandSourcePrefix ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSelectedSort.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOperandDeclarationMaps ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetOrigin.
Module ArithmeticFusedResidentDeclarationMaps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation below:=ArithmeticFusedSymbolicDeclarationMap.mapped. Local Abbreviation selected:=ArithmeticFusedPathDeclarationSelected.tracked.
Local Abbreviation older:=ArithmeticFusedPathDeclarationOlderMap.tracked. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation held:=ArithmeticFusedOperandSourcePrefix.held.
Local Abbreviation code F b:=(fact(ArithmeticTypingOffsetParameters.out_original F)(Succ(ArithmeticTypingOffsetParameters.out_bound F))Code[b]).
Local Opaque iterate.

Local Abbreviation maps:=ArithmeticFusedOperandDeclarationMaps.maps.
Theorem extend G Q K N F T R budget v r n k C D u V a b x h ur g
 (res:sup G Q K N F T R budget v r)(dep:derives G(depth(r 0)k n))(window:derives G(win(ceil v)C D))(small:derives G(Le(xt C a)(ceil v)))
 (pt:derives G(point Q F r n k C D u V))(parent:derives G(maps Q F r n k C D u))(old:derives G(ty Q(Succ n)C a g))
 (o:derives G(row(ArithmeticSelectedDeclarationTransport.source F)n k u a x h b))(sh:derives G(ArithmeticTypingOffsetOrigin.shifted F Zero u ur))
 (bb:derives G(Le b(ceil v)))(ub:derives G(Le u budget)):
 derives G(maps Q F r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))). pose(mf:=and_left _ _ _ alloc).
 pose(base:=and_left _ _ _ (and_right _ _ _ alloc)). pose(credit:=ArithmeticFusedPathDeclarationProductRanks.credit res).
 pose(qinc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rd).
 pose(bsc:=ArithmeticTypingOffsetCarrier.readback_scope G true F n x h b mf(and_right _ _ _ o)).
 pose(cb:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (ArithmeticTypingOffsetModels.scope_original _ _ mf)(ArithmeticTypingOffsetModels.target_original _ _ mf)
 (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ mf)bsc).
 pose(big:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationProductWindow.tight G v(xt C a)(xt D b)
 (ArithmeticFusedSymbolicSortedChildren.extend_window _ _ _ _ _ _ window bb)small)credit).
 pose(espace:=transitive _ _ _ _ big(transitive _ _ _ _ (increasing 390 G budget)(transitive _ _ _ _ base(ArithmeticTypingOffsetModels.source_context_bound _ _ mf)))).
 apply and_intro;[|apply and_intro;[exact(ArithmeticFusedOperandDeclarationMaps.selected_step _ _ _ _ _ _ _ _ _ _ rd(and_left _ _ _ (and_right _ _ _ parent)))|
 apply and_intro;[exact(ArithmeticFusedOperandDeclarationMaps.older_step _ _ _ _ _ _ _ _ _ _ _ _ rd espace cb(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parent))))|
 exact(ArithmeticFusedOperandSourcePrefix.extend _ _ _ _ _ _ _ _ _ _ _ rd dep(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parent))))]] ].

 assert(nb:derives G(Le(Succ n)budget)).
 {eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))))]. }
 assert(cap:derives G(Le(ArithmeticPolynomialWorkerScope.capacity(ArithmeticProjectedBinderBudget.data budget))(ArithmeticTypingOffsetParameters.scope_bound F))).
 {eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|exact(transitive _ _ _ _ base(ArithmeticTypingOffsetModels.source_scope_bound _ _ mf))]. }
 pose(oldscope:=ArithmeticProjectedBinderOffsets.domain_scope G F(ArithmeticProjectedBinderBudget.data budget)n u mf cap
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ nb)(increasing 307 G budget))(transitive _ _ _ _ ub(increasing 307 G budget))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(decl:=ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ qinc old)).
 pose(slots:=fun l:nat=>nth l[n;k;u;a;x;h;b]Zero).
 apply(ArithmeticFusedSymbolicDeclarationExtension.extension G Q F slots C D ur);apply and_intro;[exact mf|apply and_intro;[exact qinc|apply and_intro]].
 - apply and_intro;[exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep)|apply and_intro;[exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mf oldscope)|apply and_intro;[exact decl|exact o]]].
 - apply and_intro;[exact(transitive _ _ _ _ nb(transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))))|apply and_intro;[exact espace|apply and_intro]].
   + exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ pt)))).
   + apply and_intro;[exact cb|apply and_intro;[exact sh|exact(and_left _ _ _ parent)]].
Qed.
End ArithmeticFusedResidentDeclarationMaps.
Print Assumptions ArithmeticFusedResidentDeclarationMaps.extend.
