(** Buy the two subject rows of a selected beta from the same completed
    operand history, exposing both compact scripts to classifier proofs. *)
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
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedPhysicalTreeRows ArithmeticDevelopedRegisteredHistoryRead ArithmeticUniformSweepSite ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticDevelopedSelectedSubjectReads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. 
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
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition offer G K n k arg t x raw operand answer goal:=forall J f hp hx,mv G J f->
 derives J(row(rm f K)(rn f n)(rn f k)(rn f arg)(rn f t)(rn f raw)hp(rn f answer))->
 derives J(row(rm f K)(rn f n)(rn f k)(rn f arg)(rn f x)(rn f operand)hx(rn f answer))->derives J(rename_formula f goal).
Section Both.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_selection fn x W o l u m g h ux mx answer goal
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (history:hist G Q v n(s 3)answer)
 (body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9)))
 (go:offer G K n(w 4)(w 5)(app fn x)x(phys s)(s 3)answer goal):derives G goal.
Proof.
 pose(ev0:=ev);destruct ev0 as [[auth ready root decl res paid place my0] level money ih site es kids fr align cp post lhs rhs].
 pose(sel:=ArithmeticDevelopedSelectedFiringRows.selected G p s r d kind F0 Copy mark flag fr align cp post body fired).
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ es)))).
 eapply(ArithmeticDevelopedRegisteredHistoryRead.at_site (F:=F)(T:=T)(R:=R) ev (app fn x)W l u m g h(phys s)(tag s)(r 9)(s 3)(r 6)answer _
  ltac:(field(and_left _ _ _ caller))parent pref(ArithmeticUniformSweepSite.real site)right(and_left _ _ _ sel)history).
 intros J f hp move pr.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ caller)as source;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in source.
 pose proof(move _ right)as edge;rewrite ArithmeticParallelPassObservation.obs_rename in edge.
 eapply(ArithmeticDevelopedRegisteredHistoryRead.at_site (F:=rf f F)(T:=rn f T)(R:=rn f R) ev1 (rn f x)(rn f(o 0))(rn f(o 12))(rn f ux)(rn f mx)(rn f(o 3))(rn f(o 13))
  (rn f(s 3))(rn f(s 5))(rn f(r 6))(rn f(s 3))(rn f(r 6))(rn f answer)_ ltac:(field(and_left _ _ _ source))kid side edge edge(eq_reflexivity _ _)
  (ArithmeticDevelopedRegisteredHistoryRead.later history move)).
 intros L j hx more ar;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ pr)as par;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in par.
 unfold rr in ar;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in ar.
 exact(go L _ (rn j hp)hx(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)par ar).
Qed.
End Both.
End ArithmeticDevelopedSelectedSubjectReads.
Print Assumptions ArithmeticDevelopedSelectedSubjectReads.at_selection.
