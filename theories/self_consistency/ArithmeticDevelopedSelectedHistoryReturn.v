(** A selected nested beta pays for both subject reads from the same
    completed operand history, including all sweeps after selection. *)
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
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedPhysicalTreeRows ArithmeticDevelopedRegisteredHistoryRead ArithmeticUniformSweepSite.
Module ArithmeticDevelopedSelectedHistoryReturn.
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
Local Abbreviation hist:=ArithmeticDevelopedRegisteredHistoryRead.history.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma from_parent fn x W o l u m g h ux mx pa hp value answer Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))
 (history:hist G Q v n(s 3)answer)
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(ev0:=ev);destruct ev0 as [[auth ready root decl res paid place my0] level money ih site es kids fr align cp post lhs rhs].
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ es)))).
 eapply(ArithmeticDevelopedRegisteredHistoryRead.at_site (F:=F)(T:=T)(R:=R) ev x(o 0)(o 12)ux mx(o 3)(o 13)(s 3)(s 5)(r 6)(s 3)(r 6)answer _
  ltac:(field(and_left _ _ _ caller))child right_path right right(eq_reflexivity _ _)history).
 intros J f hx move arg.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
 unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(caller1:=ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren):derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)(rr f o))).
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose proof(move _ subject)as pr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in pr.
 exact(ArithmeticDevelopedPhysicalTreeRows.at_classifiers (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx)
  (rn f pa)(rn f hp)(rn f value)(rr f s 3)hx(rn f answer)(rm f Y)caller1 par path kid side pr arg
  ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift move cod_tree ArithmeticBinderSkeletonCertified.pure_rename)
  ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)old ltac:(lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
End Site.
Section Both.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_history fn x W o l u m g h ux mx answer Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (history:hist G Q v n(s 3)answer)
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(ev0:=ev);destruct ev0 as [[auth ready root decl res paid place my0] level money ih site es kids fr align cp post lhs rhs].
 pose(sel:=ArithmeticDevelopedSelectedFiringRows.selected G p s r d kind F0 Copy mark flag fr align cp post body fired).
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ es)))).
 eapply(ArithmeticDevelopedRegisteredHistoryRead.at_site (F:=F)(T:=T)(R:=R) ev (app fn x)W l u m g h(phys s)(tag s)(r 9)(s 3)(r 6)answer _
  ltac:(field(and_left _ _ _ caller))parent pref(ArithmeticUniformSweepSite.real site)right(and_left _ _ _ sel)history).
 intros J f hp move pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 unfold phys in pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
 unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(caller1:=ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren):derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)(rr f o))).
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 exact(from_parent (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx) (phys(rr f s))hp(rn f answer)(rn f answer)(rm f Y)
  caller1 par path kid side pr (ArithmeticDevelopedRegisteredHistoryRead.later history move)
  ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift move cod_tree ArithmeticBinderSkeletonCertified.pure_rename)
  ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)old ltac:(lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
End Both.
End ArithmeticDevelopedSelectedHistoryReturn.
Print Assumptions ArithmeticDevelopedSelectedHistoryReturn.at_history.
