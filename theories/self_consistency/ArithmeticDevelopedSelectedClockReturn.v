(** Both grade queries for a nested beta selecting its argument. The source
    pays for the actual operand history, whose normal endpoint follows from
    the simultaneous induction at the preceding number of sweeps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinderSkeletonCertified
 ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyHead
 ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters
 ArithmeticDevelopedClockedWindow ArithmeticDevelopedHistoryClock ArithmeticDevelopedOperandDeadline ArithmeticDevelopedSelectedHistoryReturn
 ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredSweepRead
 ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping ArithmeticFusedPathDeclarationProductRanks ArithmeticRankStampNodes
 ArithmeticFactTransport ArithmeticDevelopedPhysicalStructuralRules ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSelectedQuerySource
 ArithmeticUniformSweepSite ArithmeticProjectedNormalSweeps ArithmeticTermTowerBounds ArithmeticUniformStampObservers ArithmeticParallelPassObservation
 ArithmeticUniformHistoryStamp ArithmeticSourceLocations ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDevelopedPrefixedSpineFrame.
Module ArithmeticDevelopedSelectedClockReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation app:=(binary TApp). Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation result:=ArithmeticDevelopedPhysicalCopyRules.result.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation end0:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.

Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma paid_operand x B l u m g h tower mid len pass goal
 (typed:derives G(ty Q(Succ n)(a 1)x B))(child:derives G(reg X Z P w address x l u m B g h))
 (trail:track G p(a 4)u m n(s 3)(s 5))(window:win G tower mid len v)(bound:derives G(Le(normal_bound Q)(src mid)))
 (time:derives G(Le(Succ d)len))(tab:derives G(ready(end0 v)pass))(smaller:derives G(line(clocked R0 Pol)p(runs(end0 v))(pass 4)d))
 (go:ArithmeticDevelopedClockedWindow.offer G Q v n(s 3)goal):derives G goal.
Proof.
 destruct ev as [[auth yes root decl res paid place my]level money ih site es kids fr align cp post lhs rhs].
 pose(cp0:=ArithmeticDevelopedRegisteredSweepRead.substitution G X Z P w I U D V C oh th address x B l u m g h p n(s 3)(s 5)auth level child trail).
 pose(iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(rep:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert(rep0:derives G(ty Q n D(w 5)V))by(eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|apply eq_reflexivity|apply symmetry;exact level|exact tt]).
 pose(place0:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(size:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep0)bound).
 pose(machine:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site))).
 pose(right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ es)))).
 pose(stamp:=ArithmeticDevelopedOperandDeadline.child G(clocked R0 Pol)p d kind s r F0 fr kids).
 eapply(ArithmeticDevelopedRegisteredSweepRead.typed_raw G Q(src mid)n(w 4)D(a 1)(w 5)V x B(s 3)((box w)0)((box w)1)goal
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))rep0 typed
   (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place0)))bound
   (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies iv))cp0).
 intros J f more raw;rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 refine(ArithmeticDevelopedClockedWindow.walk J(clocked R0 Pol)(rr f p)(rm f Q)_ (ArithmeticSourceLocations.moved f mid)(rn f len)(rn f v)(rn f d)(act f pass)(rr f q)
 (rn f n)(rn f(w 4))(rn f(w 5))(rn f x)(rn f(s 3))(rn f(r 6))(rn f(s 7))_ w1 _ (more _ time)_ _ raw
 ltac:(lift more (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr) ArithmeticUniformStampObservers.models_ren)
 ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)ltac:(lift more right ArithmeticParallelPassObservation.obs_rename)
 ltac:(lift more stamp ArithmeticUniformHistoryStamp.live_ren)_ _).
 - pose proof(more _ bound)as b0;cbn[rename_formula]in b0;rewrite ArithmeticProjectedNormalSweeps.source_ren in b0;exact b0.
 - pose proof(more _ tab)as b0;rewrite ArithmeticParallelPassBounds.ready_rename in b0;unfold end0 in b0;rewrite ArithmeticTermTowerBounds.iterate_rename in b0;exact b0.
 - pose proof(more _ size)as b0;cbn[rename_formula]in b0;rewrite ArithmeticProjectedNormalSweeps.source_ren in b0;exact b0.
 - pose proof(more _ smaller)as h0;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in h0;unfold end0 in h0;rewrite ArithmeticTermTowerBounds.iterate_rename in h0;exact h0.
 - intros L j answer next got;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in got;exact(go L _ answer(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)got).
Qed.
Theorem at_clock fn x W o l u m g h ux mx tower mid len pass Y
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(parent:derives G(reg X Z P w address(app fn x)l u m W g h))
 (pref:track G p(a 4)u m n(phys s)(tag s))(child:derives G(reg X Z P w address x(o 12)ux mx(o 0)(o 3)(o 13)))
 (right_path:track G p(a 4)ux mx n(s 3)(s 5))
 (window:win G tower mid len v)(bound:derives G(Le(normal_bound Q)(src mid)))(time:derives G(Le(Succ d)len))
 (tab:derives G(ready(end0 v)pass))(smaller:derives G(line(clocked R0 Pol)p(runs(end0 v))(pass 4)d))
 (dom_tree:derives G(pure(normal_bound Q)(o 0)))(cod_tree:derives G(pure(normal_bound Q)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 eapply(paid_operand x(o 0)(o 12)ux mx(o 3)(o 13)tower mid len pass _ ltac:(field(and_left _ _ _ caller))child right_path window bound time tab smaller).
 intros J f answer move history.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev move).
 pose proof(move _ parent)as par;unfold address in par;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move pref)as path.
 unfold phys,tag in path;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path.
 pose proof(move _ child)as kid;unfold address in kid;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in kid.
 pose(caller1:=ltac:(lift move caller ArithmeticOriginalApplicationOccurrences.origin_ren):derives J(orig(rx f X)(Succ(rn f n))(rn f(a 1))(rn f fn)(rn f x)(rn f W)(rr f o))).
 pose(side:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move right_path).
 pose proof(move _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 exact(ArithmeticDevelopedSelectedHistoryReturn.at_history (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 (rn f fn)(rn f x)(rn f W)(rr f o)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f ux)(rn f mx) answer(rm f Y)
  caller1 par path kid side history ltac:(lift move dom_tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift move cod_tree ArithmeticBinderSkeletonCertified.pure_rename)
  ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)old ltac:(lift move fired ArithmeticFusedOccurrenceCopyHead.shape_ren)).
Qed.
End Site.
End ArithmeticDevelopedSelectedClockReturn.
Print Assumptions ArithmeticDevelopedSelectedClockReturn.at_clock.
