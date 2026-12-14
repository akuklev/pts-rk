(** Application-free sort-typed source bodies at every product depth.
    The original substitution is already normal. The actual greedy
    history has that endpoint for every length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedSourceTreeSetup ArithmeticFusedPathDeclarationAllocation
 ArithmeticSourceBinderOffsets ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSortedOperandTyping
 ArithmeticFusedCompactVariableOrigin ArithmeticBinderSkeletonCertified ArithmeticFusedBinderClassifierRows ArithmeticFusedCalleeReadNormal
 ArithmeticCapturedBinderRows ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticSelectedSubstitutionLeaves
 ArithmeticSubstitutionCrossModel ArithmeticTypedSourceTransfer ArithmeticRankStampNodes ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses
 ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetSite ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticSourceSubstitutionReadbackPrice ArithmeticFactTransport.
Module ArithmeticFusedSourceTreeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation cap:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac shape:=repeat first[rewrite ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticBinaryConstructors.binary_rename].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma pin G K Z p n t u y h L i out (mk:derives G(conditions K))(mz:derives G(conditions Z))(mf:derives G(frame p))
 (rd:derives G(row K n Zero u t y h y))
 (norm:derives G(nf Z n y))(hist:derives G(next p n t u L i out)):derives G(Eq out y).
Proof.
 eapply(ArithmeticSelectedSubstitutionLeaves.pinned G Z p n t u y L i out mz mf norm hist).
 intros J f z m raw.
 pose proof(m _ mf)as pass;rewrite ArithmeticParallelPassObservation.frame_rename in pass.
 eapply(ArithmeticSubstitutionCrossModel.unique J(rn f(p 2))(rn f(p 1))(rn f(syntax_bound K))(rn f(syntax_table K))Zero(rn f u)(rn f t)z(rn f y)).
 - exact(and_left _ _ _ pass).
 - lift m (original_model _ _ mk) model_rename.
 - exact raw.
 - lift m (and_left _ _ _ rd) fact_rename.
Qed.

Lemma observed G Q K Z F T R v (r:nat->term) n D u A t c y h out p L j (M:=dst F T R)
 (rs:res G Q K Q F T R(wide v)v r)(age:derives G(Eq(Add(r 0)Zero)n))(pt:derives G(point Q F r n Zero(xt D A)D u A))
 (mm:derives G(conditions M))(up:derives G(inc M Z))(mz:derives G(conditions Z))
 (src:derives G(typed Q(Succ n)(xt D A)t(srt c)))(tree:derives G(pure(normal_bound Q)t))
 (base:derives G(ty Q n D u A))(rd:derives G(row K n Zero u t y h y))
 (mf:derives G(frame p))(run:derives G(next p n t u L j out)):derives G(typed Z n D out(srt c)).
Proof.
 pose(mq:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 pose(old:=and_left _ _ _ src). pose(nt:=and_right _ _ _ src).
 pose(ss:=ArithmeticFusedPathDeclarationProductSite.slots(low Q)n(xt D A)Zero u t c y h y D A).
 pose(qb:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize rs)).
 pose(small:=fun k=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ k base)qb).
 assert(st:derives G(ArithmeticFusedPathDeclarationProductSite.state Q K Q F v r ss)).
 { unfold ArithmeticFusedPathDeclarationProductSite.state;cbn[ss ArithmeticFusedPathDeclarationProductSite.slots nth].
   apply and_intro;[apply reflexive|apply and_intro;[apply and_intro;[exact old|apply ArithmeticTypingRowDescent.from_typing;assumption]|]].
   apply and_intro;[exact nt|apply and_intro;[exact rd|apply and_intro;[|apply and_intro;[exact age|exact pt]]]].
   apply ArithmeticFusedSymbolicTargetWindow.initial;eapply transitive;[exact(small 1)|apply increasing]. }
 pose(value:=ArithmeticFusedSortedOperandTyping.at_tree G Q K Q F T R(wide v)v r ss rs st tree).
 pose(ks:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ksize rs)).
 pose(yb:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ rd))ks).
 pose(pay:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 assert(formed:derives G(nf M n y)).
 { eapply(ArithmeticFusedCalleeReadNormal.from_read G K M(cap v)n y h y mk mm);[| |eapply transitive;[exact(small 0)|apply increasing]|exact yb|exact(and_right _ _ _ rd)].
   all:unfold cap;rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);[apply height_monotone;lia|first[exact(and_left _ _ _ pay)|exact(and_right _ _ _ pay)]]. }
 pose(nn:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ up formed).
 assert(target:derives G(ty Z n D y(srt c)))by(exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ up value)).
 pose(eq0:=symmetry _ _ _ (pin G K Z p n t u y h L j out mk mz mf rd nn run)).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact target| |exact nn];eqs.
Qed.

Theorem endpoint G Q Z v n D u A g i t c p L j out
 (budget:derives G(ArithmeticFusedPathDeclarationAllocation.budget Q Z v))(input:derives G(ArithmeticSourceBinderOffsets.input Q n D u A g i))
 (src:derives G(typed Q(Succ n)(xt D A)t(srt c)))(tree:derives G(pure(normal_bound Q)t))
 (mf:derives G(frame p))(run:derives G(next p n t u L j out)):derives G(typed Z n D out(srt c)).
Proof.
 pose(mq:=and_left _ _ _ budget). pose(mz:=and_left _ _ _ (and_right _ _ _ budget)).
 pose(qb:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ budget)))).
 pose(orig:=and_left _ _ _ (and_left _ _ _ input)).
 pose(nn:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 orig).
 pose(uu:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 orig).
 pose(tt0:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ src)).
 eapply(ArithmeticFusedSourceTreeSetup.supply G Q Z v n D u A g i _ budget input).
 intros J f F T R K m M r rs pt mm up bs bn.
 pose(Q1:=rename_parameters f Q). pose(K0:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 pose proof(m _ src)as old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in old;repeat rewrite ArithmeticBinaryConstructors.binary_rename in old;rewrite ArithmeticArgumentPruning.unary_rename in old.
 pose proof(m _ tree)as pure0;rewrite ArithmeticBinderSkeletonCertified.pure_rename in pure0.
 pose(m1:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(fee:=height_monotone 306 1077 ltac:(lia)J(rn f v)).
 eapply(ArithmeticFusedBinderClassifierRows.fixed J K Q1 Q1(normal_bound Q1)(rn f v)(rn f n)Zero(rn f u)(rn f t)_ K0 m1 m1
 ltac:(lift m (and_right _ _ _ (and_left _ _ _ input)) ArithmeticHereditaryNormalSyntax.normal_rename)(and_right _ _ _ old)(m _ tt0)pure0(zero _ _)
 (m _ (transitive _ _ _ _ nn qb))(m _ (transitive _ _ _ _ uu qb))(m _ (transitive _ _ _ _ tt0 qb))(transitive _ _ _ _ fee bs)(transitive _ _ _ _ fee bn)).
 intros H l y h more rd;rewrite ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp,ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename.
 pose(full:=fun a=>l(f a)). pose(both:=ArithmeticSourceStageSelection.ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)as rs1;rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in rs1.
 pose proof(more _ pt)as pt1;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren,ArithmeticBinaryConstructors.binary_rename in pt1.
 pose proof(both _ src)as source;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in source.
 eapply(observed H(rename_parameters full Q)(rename_parameters l K)(rename_parameters full Z)(ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.rename_parameters l F)(rn l T)(rn l R)(rn full v)(rr l r)(rn full n)(rn full D)(rn full u)(rn full A)
 (rn full t)(rn full c)y h(rn full out)(rr full p)(rn full L)(rn full j)).
 - rewrite !ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rs1;exact rs1.
 - change (derives H(Eq(Add(rn l(rn f n))Zero)(rn full n)));rewrite rename_term_comp;apply arithmetic,addition_zero.
 - rewrite ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in pt1;exact pt1.
 - lift more mm conditions_rename.
 - pose proof(more _ up)as iu;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp in iu;exact iu.
 - lift both mz conditions_rename.
 - exact source.
 - lift both tree ArithmeticBinderSkeletonCertified.pure_rename.
 - lift both orig ArithmeticTypedEnvironmentSyntax.typing_rename.
 - repeat rewrite rename_term_comp in rd;exact rd.
 - lift both mf ArithmeticParallelPassObservation.frame_rename.
 - lift both run ArithmeticTypedSourceParallelContractum.next_rename.
Qed.
End ArithmeticFusedSourceTreeFormation.
Print Assumptions ArithmeticFusedSourceTreeFormation.endpoint.
