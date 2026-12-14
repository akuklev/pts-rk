(** Construct the sized typing-induction read using the preceding sweep
    clock from the actual source constructor, at any binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeFixed ArithmeticDevelopedNeutralRows ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticProjectedNormalInputs ArithmeticSourceStageSelection ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticParallelPassBounds ArithmeticProjectedRawInput ArithmeticSourceLocations ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedReadTreeTypingHistory ArithmeticDevelopedPhysicalSourceClock ArithmeticDevelopedHistoryClock ArithmeticUniformHistoryStamp ArithmeticUniformStampObservers ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreePrecedingSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation it:=iterate. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Opaque iterate.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation stop:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation acted:=ArithmeticParallelPassBounds.acted.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation bank:=ArithmeticDevelopedPhysicalSourceClock.budget.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Theorem from_source G Q K F T R b v r j n k E D u t W A p d grade (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u t W))
 (source:bank G A p d v Q)(observers:derives G(ArithmeticUniformStampObservers.models p))
 (mark:forall J f raw,mv G J f->
  val J(rn f(it 21(src(ArithmeticDevelopedPhysicalSourceClock.stage _ _ _ _ _ _ source))))(rn f n)(rn f k)(rn f u)(rn f t)raw->
  derives J(live A(rr f p)(rn f d)(rn f n)raw(rn f grade))):
 derives G(result true K v n k u t).
Proof.
 destruct source as [e mid len pass window bound available tables previous].
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ (and_left _ _ _ seen))))bound).
 eapply(ArithmeticDevelopedReadTreeTypingHistory.with_raw G Q K F T R b v r j n k E D u t W(src mid)_ res state bound).
 intros J f raw more data;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
 pose proof(mark J f raw more data)as m.
 pose(w:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in data.
 eapply(ArithmeticDevelopedReadTreeOffsetHistory.from_stamp J A(rr f p)_ _ _ _ (acted f pass)(rm f K)(rn f n)(rn f k)(rn f u)(rn f t)raw(rn f d)(rn f grade)w).
 - exact(more _ (ArithmeticCallBounds.forget_successor _ _ _ available)).
 - pose proof(more _ tables)as tab;rewrite ArithmeticParallelPassBounds.ready_rename in tab;unfold stop in tab;rewrite iterate_rename in tab;exact tab.
 - pose proof(more _ nn)as h;cbn[rename_formula]in h;rewrite ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
 - exact data.
 - lift more observers ArithmeticUniformStampObservers.models_ren.
 - pose proof(more _ previous)as h;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in h;unfold stop in h;rewrite iterate_rename in h;exact h.
 - exact m.
 - lift more (ArithmeticFusedPathDeclarationProductRanks.compact res) conditions_rename.
 - lift more fund ArithmeticDevelopedCompactPackage.funded_ren.
Qed.
End ArithmeticDevelopedReadTreePrecedingSweep.
Print Assumptions ArithmeticDevelopedReadTreePrecedingSweep.from_source.
