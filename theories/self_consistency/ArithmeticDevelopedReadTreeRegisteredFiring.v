(** At a registered source use its actual original typing and copy. The underlying transition supplies the destination stamp at the strict physical predecessor for either origin of the returned lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRootOperand ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedPhysicalOperandSource ArithmeticDevelopedSingleSweepRead ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticRankStampNodes ArithmeticParallelPassObservation
 ArithmeticDevelopedCompactPackage ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedModelSyntax
 ArithmeticDevelopedRegisteredSweepRead ArithmeticDevelopedReadTreePhysicalFirst ArithmeticDevelopedReadTreeFiringRead ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedPhysicalSourceClock ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticTermTowerBounds ArithmeticUniformHistoryStamp ArithmeticUniformSweepWitness ArithmeticUniformSweepBetaSource ArithmeticUniformStampObservers ArithmeticDevelopedHistoryClock ArithmeticFusedOccurrenceCopyPolicy ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticSubstitutionCrossModel ArithmeticUniformSweepSite.
Module ArithmeticDevelopedReadTreeRegisteredFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation read:=ArithmeticDevelopedCompactPackage.offer. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label. Local Abbreviation budget:=ArithmeticDevelopedPhysicalSourceClock.budget.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation end0:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation trn:=ArithmeticUniformSweepWitness.transition.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem subject t W l init il g h
 (node:derives G(reg X Z P w address t l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (bank:budget G(base R0 Pol)p d v Q)(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag)):
 derives G(result true K v n(w 4)(w 5)t).
Proof.
 destruct ev as [[auth ready root decl res paid place my]level cash ih site es kids frm align cp post lhs rhs].
 destruct bank as [e mid len pass window bound time tab previous].
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ node))).
 pose(data:=ArithmeticDevelopedRegisteredSweepRead.substitution G X Z P w I U D V C oh th address t W l init il g h p n(phys s)(tag s)auth level node trail).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert(rep0:derives G(ty Q n D(w 5)V))by(eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|apply eq_reflexivity|apply symmetry;exact level|exact tt]).
 pose(place0:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep0)bound).
 pose(config:=ArithmeticUniformSweepSite.supplied0 site).
 pose(last:=ArithmeticDevelopedReadTreePhysicalFirst.copy G(base R0 Pol)(base R0 Pol)p q d kind s r mark flag site post done).
 eapply(ArithmeticDevelopedRegisteredSweepRead.typed_raw G Q(src mid)n(w 4)D(a 1)(w 5)V t W(phys s)((box w)0)((box w)1)_
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))rep0 typed
   (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place0)))bound
   (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv))data).
 intros J f more raw;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(more _ tab)as tab1;rewrite ArithmeticParallelPassBounds.ready_rename in tab1;unfold end0 in tab1;rewrite ArithmeticTermTowerBounds.iterate_rename in tab1.
 eapply(ArithmeticDevelopedReadTreeFiringRead.run J(base R0 Pol)(rr f p)(rr f q)_ _ _ _ _ (rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(rn f t)(rn f(phys s))(rn f(r 9))(rn f d)(rn f(s 10))
     w1(more _ time)tab1 n1 raw).
 - lift more (and_left _ _ _ (and_right _ _ _ config)) ArithmeticParallelPassObservation.frame_rename.
 - lift more (ArithmeticUniformSweepSite.real site) ArithmeticParallelPassObservation.obs_rename.
 - lift more (and_left _ _ _ config) ArithmeticUniformStampObservers.models_ren.
 - pose proof(more _ previous)as h0;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in h0;unfold end0 in h0;rewrite ArithmeticTermTowerBounds.iterate_rename in h0;exact h0.
 - lift more last ArithmeticUniformHistoryStamp.live_ren.
 - lift more (ArithmeticFusedPathDeclarationProductRanks.compact res) conditions_rename.
 - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
Qed.
End Site.
End ArithmeticDevelopedReadTreeRegisteredFiring.
Print Assumptions ArithmeticDevelopedReadTreeRegisteredFiring.subject.
