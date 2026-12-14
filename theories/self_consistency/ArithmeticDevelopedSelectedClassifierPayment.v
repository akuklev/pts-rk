(** The selected argument and its parent have compact subject reads at a
    common normal form. The source requests its result classifier only at
    a product. *)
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
 ArithmeticUniformHistoryStamp ArithmeticSourceLocations ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDevelopedPrefixedSpineFrame
 ArithmeticDevelopedSelectedInputs ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedSelectedSubjectReads ArithmeticDevelopedSelectedClockReturn
 ArithmeticDevelopedDemandedSourceQuery ArithmeticDevelopedDestinationQueries ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedPhysicalTreeRows
 ArithmeticDevelopedRegisteredHistoryRead ArithmeticCapturedBinderRows ArithmeticFusedWindowTypeRead ArithmeticFusedPathDeclarationRecoveredProduct.
Module ArithmeticDevelopedSelectedClassifierPayment.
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

Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation original:=ArithmeticDevelopedSelectedInputs.original.
Local Abbreviation bought:=ArithmeticFusedWindowTypeRead.result.
Local Abbreviation demand:=ArithmeticDevelopedDemandedSourceQuery.demand.
Definition prices K n k arg U W:=And(bought K n k arg U)(demand K n k arg W).
Lemma prices_ren K n k arg U W f:rename_formula f(prices K n k arg U W)=prices(rm f K)(rn f n)(rn f k)(rn f arg)(rn f U)(rn f W).
Proof. unfold prices;cbn[rename_formula];rewrite ArithmeticFusedWindowTypeRead.result_ren,ArithmeticDevelopedDemandedSourceQuery.demand_ren;reflexivity. Qed.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma with_domain fn x W o l u m g h ux mx pa hp value ax hx argval cu hu A Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))(arg:derives G(row K n(w 4)(w 5)x ax hx argval))
 (domain:derives G(row K n(w 4)(w 5)(o 0)cu hu A))(purchase:derives G(demand K n(w 4)(w 5)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 destruct data as [caller parent pref child right_path].
 pose(event0:=ev);destruct event0 as [[auth ready root decl res paid place m0]level money ih site es kids fr align cp post lhs rhs].
 pose(sel:=ArithmeticDevelopedSelectedFiringRows.selected G p s r d kind F0 Copy mark flag fr align cp post body fired).
 pose(ans:=ArithmeticDevelopedSelectedFiringRows.at_children (F:=F)(T:=T)(R:=R) ev fn x W o l u m g h ux mx pa hp value ax hx argval cu hu A caller parent pref child right_path subject arg domain
 (and_left _ _ _ sel)(and_left _ _ _ (and_right _ _ _ sel))).
 pose(loc:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(sorting:=and_left _ _ _ (and_right _ _ _ caller)).
 assert(typed:derives G(ArithmeticTypedEnvironmentSyntax.typing(obs X)(Succ n)(a 1)(app fn x)W))by field(and_left _ _ _ caller).
 apply and_intro.
 - eapply(ArithmeticDevelopedDemandedSourceQuery.from_endpoint G(obs X)K F T R b v ctrl n(w 4)(a 1)D(w 5)(app fn x)W(o 4)p(phys s)(tag s)(r 9)mark res paid loc typed);
   [field sorting|exact purchase|exact ans].
 - exact(ArithmeticDevelopedDestinationQueries.to_checker G(obs X)K F T R b v ctrl n(w 4)(a 1)D(w 5)(app fn x)W p(phys s)(tag s)(r 9)mark Y res paid loc typed my ans).
Qed.
End Site.
Section Rows.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma at_rows fn x W o l u m g h ux mx pa hp value ax hx argval Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (subject:derives G(row K n(w 4)(w 5)(app fn x)pa hp value))(arg:derives G(row K n(w 4)(w 5)x ax hx argval))
 (receipts:derives G(prices K n(w 4)(w 5)(o 0)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 eapply(ArithmeticFusedWindowTypeRead.use G K n(w 4)(w 5)(o 0)_ (and_left _ _ _ receipts));intros J f raw h0 V0 more domain.
 rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 eapply(with_domain (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw h0 V0(rm f Y)).
 - exact(ArithmeticDevelopedSelectedInputs.later more data).
 - pose proof(more _ subject)as sub0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in sub0;exact sub0.
 - lift more arg ArithmeticCapturedBinderRows.row_ren.
 - exact domain.
 - lift more (and_right _ _ _ receipts) ArithmeticDevelopedDemandedSourceQuery.demand_ren.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old;exact old.
 - lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End Rows.
Section History.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Lemma at_history fn x W o l u m g h ux mx answer Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (history:ArithmeticDevelopedRegisteredHistoryRead.history G Q v n(s 3)answer)
 (receipts:derives G(prices K n(w 4)(w 5)(o 0)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 pose(data0:=data);destruct data0 as [caller parent pref child side].
 eapply(ArithmeticDevelopedSelectedSubjectReads.at_selection (F:=F)(T:=T)(R:=R)ev fn x W o l u m g h ux mx answer _ caller parent pref child side history body fired).
 intros J f hp hx more subject arg. rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 rewrite ArithmeticBinaryConstructors.binary_rename in subject;unfold phys in subject;rewrite ArithmeticBinaryConstructors.binary_rename in subject.
 eapply(at_rows (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ hx _ (rm f Y)).
 - exact(ArithmeticDevelopedSelectedInputs.later more data).
 - exact subject.
 - exact arg.
 - lift more receipts prices_ren.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old;exact old.
 - lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End History.
Section Clock.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_clock fn x W o l u m g h ux mx Y
 (data:original G X Z P w a p s fn x W o l u m g h ux mx)
 (bank:ArithmeticDevelopedPhysicalSourceClock.budget G(clocked R0 Pol)p d v Q)
 (receipts:derives G(prices K n(w 4)(w 5)(o 0)W))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(body:derives G(Not(shape true(r 3))))(fired:derives G(shape true(r 9))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 destruct bank as [tower mid len pass window bound time tab smaller].
 pose(data0:=data);destruct data0 as [caller parent pref child side].
 eapply(ArithmeticDevelopedSelectedClockReturn.paid_operand (F:=F)(T:=T)(R:=R)ev x(o 0)(o 12)ux mx(o 3)(o 13)tower mid len pass _
 ltac:(field(and_left _ _ _ caller))child side window bound time tab smaller).
 intros J f answer more history. rewrite ArithmeticDevelopedPhysicalCopyRules.result_ren.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 eapply(at_history (F:=rf f F)(T:=rn f T)(R:=rn f R)ev1 _ _ _ _ _ _ _ _ _ _ _ answer(rm f Y)).
 - exact(ArithmeticDevelopedSelectedInputs.later more data).
 - exact history.
 - lift more receipts prices_ren.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(more _ body)as old;unfold Not in old;cbn[rename_formula]in old;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in old;exact old.
 - lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
End Clock.
End ArithmeticDevelopedSelectedClassifierPayment.
Print Assumptions ArithmeticDevelopedSelectedClassifierPayment.at_clock.
