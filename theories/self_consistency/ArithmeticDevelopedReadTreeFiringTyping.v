(** The registered parent has a typed normal endpoint for its requested classifier, including when the callee body already contains the returned lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRootOperand ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedPhysicalOperandSource ArithmeticDevelopedSingleSweepRead ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticRankStampNodes ArithmeticParallelPassObservation
 ArithmeticDevelopedCompactPackage ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedModelSyntax
 ArithmeticDevelopedReadTreeRegisteredFiring ArithmeticDevelopedSelectedParentRows ArithmeticFusedCompactVariableOrigin ArithmeticFusedPathDeclarationSortRanks ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedSelectedFiringRows ArithmeticDevelopedReadTreeNodes ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticTypedSourcePackets ArithmeticOriginalApplicationOccurrences ArithmeticBinaryConstructors ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedReadTreePhysicalFirst ArithmeticDevelopedReadTreeFiringRead ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedPhysicalSourceClock ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticTermTowerBounds ArithmeticUniformHistoryStamp ArithmeticUniformSweepWitness ArithmeticUniformSweepBetaSource ArithmeticUniformStampObservers ArithmeticDevelopedHistoryClock ArithmeticFusedOccurrenceCopyPolicy ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticSubstitutionCrossModel ArithmeticUniformSweepSite.
Module ArithmeticDevelopedReadTreeFiringTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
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
Local Abbreviation classified:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation read0:=ArithmeticTypedSourcePackets.read. Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (M:=dst F T R)(Q:=obs X)(n:=s 1)(address:=addr n a)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Theorem at_entry t W l init il g h code grade rawW certW C0 goal
 (node:derives G(reg X Z P w address t l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (bank:budget G(base R0 Pol)p d v Q)(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (formed:derives G(ty Q(Succ n)(a 1)W(srt code)))(number:derives G(ArithmeticTypedSourcePackets.nat_value Q code grade))
 (request:derives G(row K n(w 4)(w 5)W rawW certW C0))
 (go:forall J f raw script y,mv G J f->derives J(row(rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(rn f t)raw script y)->
  derives J(read0(rm f K)(rn f n)(rn f(phys s))script y)->derives J(classified(rm f M)(rn f n)(rn f D)y(rn f C0))->
  derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(got:=ArithmeticDevelopedReadTreeRegisteredFiring.subject (F:=F)(T:=T)(R:=R)ev t W l init il g h node trail bank done).
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ got);intros J f raw script y more rec0.
 pose(row0:=ArithmeticDevelopedReadTreeNodes.compact _ _ _ _ _ _ _ _ _ _ rec0).
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 destruct ev1 as [[auth ready root decl res paid0 place my]level money ih site es kids frm align cp post lhs rhs].
 pose proof(more _ node)as en;unfold address in en;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in en.
 pose(trail0:=ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more trail).
 unfold phys,tag in trail0;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trail0.
 pose(nr:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ en)))).
 pose(ty0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ en))).
 pose(loc:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose proof(more _ formed)as form;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in form.
 pose proof(more _ number)as nv;unfold ArithmeticTypedSourcePackets.nat_value in nv;rewrite fact_rename in nv.
 pose proof(more _ request)as rq;rewrite ArithmeticCapturedBinderRows.row_ren in rq.
 pose(typed:=ArithmeticDevelopedSelectedParentRows.typed_at_value res paid0 (rn f n)(rn f(w 4))(rn f(a 1))(rn f D)(rn f(w 5))(rn f t)(rn f W)(rn f code)(rn f grade)
    raw script y(rn f rawW)(rn f certW)(rn f C0)loc nr ty0 form nv row0 rq).
 apply(go J f raw script y more row0).
 - eapply(ArithmeticDevelopedSelectedFiringRows.at_input J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
    (addr(rn f n)(rr f a))(rn f t)(rn f W)(rn f l)(rn f init)(rn f il)(rn f g)(rn f h)(rr f p)(rn f n)(phys(rr f s))(tag(rr f s))(rm f K)raw script y
    auth level en trail0(ArithmeticFusedPathDeclarationProductRanks.compact res)row0).
 - apply and_intro;[exact typed|].
   eapply(ArithmeticFusedPathDeclarationSortRanks.normal J(rm f K)(rm f M)(rn f v)(rn f n)(rn f(w 4))(rn f(w 5))(rn f t)raw script y
    (ArithmeticFusedPathDeclarationProductRanks.compact res)(ArithmeticFusedPathDeclarationProductRanks.normal res)
    (ArithmeticFusedPathDeclarationProductRanks.ksize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)row0).
Qed.
Theorem at_application fn x W o l init il g h rawW certW C0 goal
 (node:derives G(reg X Z P w address(app fn x)l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (bank:budget G(base R0 Pol)p d v Q)(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (caller:derives G(origin X(Succ n)(a 1)fn x W o))(request:derives G(row K n(w 4)(w 5)W rawW certW C0))
 (go:forall J f raw script y,mv G J f->derives J(row(rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(rn f(app fn x))raw script y)->
  derives J(read0(rm f K)(rn f n)(rn f(phys s))script y)->derives J(classified(rm f M)(rn f n)(rn f D)y(rn f C0))->
  derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ caller)).
 eapply(at_entry (app fn x)W l init il g h(o 4)(o 5)rawW certW C0 goal node trail bank done);[field parts|field parts|exact request|exact go].
Qed.
End Site.
End ArithmeticDevelopedReadTreeFiringTyping.
Print Assumptions ArithmeticDevelopedReadTreeFiringTyping.at_application.
