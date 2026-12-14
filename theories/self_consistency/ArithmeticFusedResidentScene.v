(** Extend the marked occurrence scene across a binder with its actual
    2,352-row declaration read. The original source occurrence provides
    the declaration scope and the current value provides operand scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationHiddenBinder
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicSortedChildren ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticCapturedBinderRows ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticBinaryConstructors ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticFusedOperandVariable
 ArithmeticArgumentPruning ArithmeticBinderSkeletonGrammar.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOperandScene ArithmeticFusedResidentRow ArithmeticFusedResidentBinderOffsets ArithmeticFusedResidentDeclarationMaps ArithmeticProjectedRawInput ArithmeticFixedOriginOperations ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget ArithmeticPolynomialWorkerScope ArithmeticTypingOffsetModels ArithmeticRankStampNodes ArithmeticTypedSourceTransfer ArithmeticFusedSymbolicFreshLookup ArithmeticNormalizedProgram ArithmeticSelectedDeclarationTransport.
Module ArithmeticFusedResidentScene.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation maps:=ArithmeticFusedOperandDeclarationMaps.maps. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Opaque iterate.

Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation wide v:=(iterate 2471 v).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.

Lemma at_point G Q K N F T R v r n k C D u V a b x h ur g c cv
 (res:sup G Q K N F T R(wide v)v r)(w:derives G(win(ceil v)C D))(age:derives G(dep(r 0)k n))
 (prev:derives G(point Q F r n k C D u V))(parent:derives G(maps Q F r n k C D u))(fit:derives G(Le(xt C a)(ceil v)))
 (source:derives G(ty Q(Succ n)C a g))(op:derives G(row N n k u a x h b))
 (sh:derives G(fact(syntax_table N)(Succ(syntax_bound N))Shift[Zero;u;ur]))
 (ub:derives G(Le u(ceil v)))(bb:derives G(Le b(ceil v)))(hb:derives G(Le h(iterate 2352 v)))
 (normal:derives G(nf(dst F T R)n b))(dom:derives G(sorted(dst F T R)n D b c cv)):
 derives G(scene Q F v r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(mn:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(mf:=and_left _ _ _ alloc).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(nv:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 source)qb).
 pose(nb:=ArithmeticCallBounds.forget_successor _ _ _ nv).
 pose(ab:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 source)qb).
 pose(nc:=transitive _ _ _ _ nb(increasing 1150 G v)). pose(ac:=transitive _ _ _ _ ab(increasing 1150 G v)).
 pose(win1:=ArithmeticFusedSymbolicSortedChildren.extend_window G(ceil v)C D a b w bb).
 pose(ctx:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ win1 fit).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 pose(kb:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut).
 pose(top:=height_monotone 1150 2471 ltac:(lia)G v). pose(ub0:=transitive _ _ _ _ ub top).
 pose(data:=ArithmeticProjectedBinderBudget.data(wide v)).
 assert(cap:derives G(Le(ArithmeticPolynomialWorkerScope.capacity data)(ArithmeticTypingOffsetParameters.scope_bound F))).
 {eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ alloc))|exact(ArithmeticTypingOffsetModels.source_scope_bound _ _ mf)]]. }
 assert(nd:derives G(Le n data))by(eapply transitive;[exact nc|eapply transitive;[exact top|apply increasing]]).
 pose(sc_u:=ArithmeticProjectedBinderOffsets.domain_scope G F data n u mf cap nd(transitive _ _ _ _ ub0(increasing 307 G(wide v)))
  (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prev)))).
 assert(su:sc G n u)by(eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.scope_original _ _ mf)|exact sc_u]).
 assert(sa:sc G(Succ n)a).
 {eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.input_original _ _ mf)|exact(ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc source))]. }
 pose(stored:=ArithmeticFusedResidentRow.store G N F v n k u a x h b mn alloc su sa cut nc ub ac hb
 (transitive _ _ _ _ bb(height_monotone 1150 2352 ltac:(lia)G v))op).
 pose(shifted:=ArithmeticFusedResidentBinderOffsets.shifted_at G F v n u ur alloc su nc ub ltac:(eexists;eexists;split;[exact(original_model _ _ mn)|exact sh])).
 apply and_intro;[exact win1|apply and_intro;[exact(ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age(eq_reflexivity _ _)(eq_reflexivity _ _))|apply and_intro]].
 - eapply(ArithmeticFusedResidentBinderOffsets.point G Q N F(wide v)r n k C D u V a b x h ur c cv);
   [field ready|exact mn|exact alloc|field ready|field ready|exact age| | |exact nd| |exact prev|exact op|exact shifted|apply and_intro;[exact(and_left _ _ _ dom)|exact normal]|exact(and_right _ _ _ dom)].
   + eapply transitive;[exact kb|eapply transitive;[exact nv|eapply transitive;[apply(increasing 2471)|apply increasing]]].
   + eapply transitive;[exact ctx|eapply transitive;[apply(height_monotone 1200 2471);lia|apply increasing]].
   + eapply transitive;[exact bb|eapply transitive;[exact top|apply increasing]].
 - exact(ArithmeticFusedResidentDeclarationMaps.extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res age w fit prev parent source stored shifted bb ub0).
Qed.
Theorem extend G Q K N F T R v r n k C D u a b x h ur g c cv
 (res:sup G Q K N F T R(wide v)v r)(place:derives G(scene Q F v r n k C D u))(fit:derives G(Le(xt C a)(ceil v)))
 (source:derives G(ty Q(Succ n)C a g))(op:derives G(row N n k u a x h b))(sh:derives G(fact(syntax_table N)(Succ(syntax_bound N))Shift[Zero;u;ur]))
 (ub:derives G(Le u(ceil v)))(bb:derives G(Le b(ceil v)))(hb:derives G(Le h(iterate 2352 v)))
 (normal:derives G(nf(dst F T R)n b))(dom:derives G(sorted(dst F T R)n D b c cv)):
 derives G(scene Q F v r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
 intros J f V m pt;rewrite ArithmeticFusedOperandScene.scene_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ place)as site;rewrite ArithmeticFusedOperandScene.scene_ren in site.
 pose proof(m _ fit)as fit1;cbn[rename_formula]in fit1;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in fit1.
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)as res1.
 change(rn f(wide v))with(rn f(iterate 2471 v))in res1;rewrite iterate_rename in res1.
 pose proof(m _ ub)as u1;pose proof(m _ bb)as b1;pose proof(m _ hb)as h1;cbn[rename_formula]in u1,b1,h1;
 rewrite ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in u1,b1;rewrite iterate_rename in h1.
 exact(at_point J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f v)(rr f r)
 (rn f n)(rn f k)(rn f C)(rn f D)(rn f u)V(rn f a)(rn f b)(rn f x)(rn f h)(rn f ur)(rn f g)(rn f c)(rn f cv)
 res1(and_left _ _ _ site)(and_left _ _ _ (and_right _ _ _ site))pt
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site)))fit1 ltac:(lift m source ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(lift m op ArithmeticCapturedBinderRows.row_ren)ltac:(lift m sh fact_rename) u1 b1 h1 ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift m dom ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.
End ArithmeticFusedResidentScene.
Print Assumptions ArithmeticFusedResidentScene.extend.
