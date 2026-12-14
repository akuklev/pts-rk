(** A selected beta with an application-free original operand needs no
    supplied endpoint normality or subject read. The copied operand is
    fixed by its actual sweep in every observing table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified ArithmeticDevelopedNeutralRows ArithmeticCapturedBinderRows
 ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticRankedOccurrenceInduction ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedRegisteredChildren ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedPhysicalTreeRows ArithmeticDevelopedRegisteredSweepRead ArithmeticUniformSweepSite ArithmeticDevelopedSelectedNormalReturn ArithmeticCheckerFacts ArithmeticFusedZeroHead ArithmeticNormalizedProgram ArithmeticFusedSelectedQuerySource ArithmeticDevelopedRegisteredOperandCopy ArithmeticSubstitutionCrossModel ArithmeticDevelopedAtomicContractum ArithmeticFusedOuterPassLeaves ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedSelectedTreeReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation offer:=ArithmeticDevelopedNeutralRows.output.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation srt:=(unary TSort). Local Abbreviation app:=(binary TApp). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation nx:=ArithmeticHereditaryNormalSyntax.normal.

Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation seen:=ArithmeticParallelPassObservation.obs. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation checker:=ArithmeticCheckerFacts.model.
Local Ltac equal_fields:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).

Lemma normal_operand fn x W o ux mx goal
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))(tree:derives G(pure(normal_bound Q)x))
 (go:forall J f N,mv G J f->derives J(conditions N)->derives J(nx N(rn f n)(rn f(r 6)))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(ev0:=ev);destruct ev0 as [[auth ready root decl res paid place my0] level money ih site es kids fr align cp post lhs rhs].

 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(src:=and_left _ _ _ caller).
 pose(nx0:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode(Succ n)fn x mq(and_left _ _ _ src)).
 pose(nx1:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal [Succ n;x](ArithmeticFusedPathDeclarationProductRanks.incl res)nx0).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(cp0:=ArithmeticDevelopedRegisteredSweepRead.substitution G X Z P w I U D V C oh th address x(o 0)(o 12)ux mx(o 3)(o 13)p n(s 3)(s 5)auth level child right_path).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(mt:=and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv)).
 pose(frame:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site))).
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ es)))).
 eapply(ArithmeticDevelopedPhysicalTreeRows.at_term (F:=F)(T:=T)(R:=R)ev x(o 0)goal ltac:(field src)nx1 tree).
 intros J f y h move receipt.
 pose(K1:=rm f K).
 pose(mk1:=ltac:(lift move mk conditions_rename):derives J(conditions K1)).
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique J(syntax_bound K1)(syntax_table K1)(rn f((box w)0))(rn f((box w)1))(rn f(w 4))(rn f(w 5))(rn f x)y(rn f(s 3))
  (original_model _ _ mk1)ltac:(lift move mt ArithmeticCheckerFacts.model_rename)(and_left _ _ _ receipt)ltac:(lift move cp0 ArithmeticCheckerFacts.fact_rename)).
 eapply(ArithmeticDevelopedAtomicContractum.observed J K1(rn f n)y h y _ mk1 (and_right _ _ _ receipt)).
 intros L j N next mn norm;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(z:=fun i=>j(f i));pose(all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ move next).
 pose proof(next _ eq0)as eq1;cbn[rename_formula]in eq1;rewrite rename_term_comp in eq1.
 rewrite rename_term_comp in norm.
 assert(nrm:derives L(nx N(rn z n)(rn z(s 3))))by(eapply ArithmeticFactTransport.transport;[|exact norm];equal_fields).
 pose(last:=ArithmeticFusedOuterPassLeaves.fix_normal L N(rr z q)(rn z n)(rn z(s 3))(rn z(r 6))mn
  ltac:(lift all0 frame ArithmeticParallelPassObservation.frame_rename)nrm ltac:(lift all0 right ArithmeticParallelPassObservation.obs_rename)).
 eapply(go L z N all0 mn);eapply ArithmeticFactTransport.transport;[|exact nrm];equal_fields.
Qed.
End Site.
Section Return.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_tree fn x W o l u m g h ux mx Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (arg_tree:derives G(pure(normal_bound Q)x))
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 eapply(normal_operand (F:=F)(T:=T)(R:=R)ev fn x W o ux mx _ caller child right_path arg_tree).
 intros J f N move mn norm.
 pose(ev1:=ltac:(eapply ArithmeticDevelopedPhysicalCopyRules.later;[exact ev|exact move]):event J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f M)(rr f a)(rn f D)(rn f I)(rn f U)(rn f V)(rn f C)(rn f oh)(rn f th)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f ctrl)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F0)(rn f Copy)(rn f mark)(rn f flag)R0 Pol).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
 unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(caller1:=ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren):derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)(rr f o))).
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 exact(ArithmeticDevelopedSelectedNormalReturn.at_normal (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx) N(rm f Y)
  caller1 par path kid side mn norm ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift move cod_tree ArithmeticBinderSkeletonCertified.pure_rename)
  ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)old ltac:(lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
End Return.
End ArithmeticDevelopedSelectedTreeReturn.
Print Assumptions ArithmeticDevelopedSelectedTreeReturn.at_tree.
