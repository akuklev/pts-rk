(** Run the complete physical source window for an arbitrary originally
    typed expression in its actual shifted environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeFixed ArithmeticDevelopedNeutralRows ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticProjectedNormalInputs ArithmeticSourceStageSelection ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticParallelPassBounds ArithmeticProjectedRawInput ArithmeticSourceLocations ArithmeticDevelopedReadTreeOffsetHistory.
Module ArithmeticDevelopedReadTreeTypingHistory.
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
Theorem with_scoped_raw G Q K F T R b v r j n k E D u t A B goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(state:derives G(input Q M F v r(cap Q)j n k E D u t A))(bound:derives G(Le(normal_bound Q)B))
 (go:forall J f raw,mv G J f->ArithmeticProjectedRawInput.scoped J(rn f n)(rn f u)->ArithmeticProjectedRawInput.scoped J(Succ(rn f n))(rn f t)->val J(rn f(it 21 B))(rn f n)(rn f k)(rn f u)(rn f t)raw->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(site:=and_left _ _ _ state).
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen));pose(normal:=and_right _ _ _ (and_left _ _ _ seen)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(replacement:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
   intros J f V move pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))bound).
 pose(tt0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)bound).
 pose(us:=transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ state))(monotone 21 G _ _ bound)).
 pose(models:=ArithmeticTypedSourceTransfer.joint _ _ mm).
 eapply(ArithmeticProjectedNormalInputs.with_inputs G M M n u t _ models models normal replacement).
 intros J f more su st.
 eapply(ArithmeticProjectedRawInput.observe J(rn f(it 21 B))(rn f n)(rn f k)(rn f u)(rn f t)_ su st(more _ cut)
  (more _ (transitive _ _ _ _ nn(increasing 21 G B)))(more _ us)(more _ (transitive _ _ _ _ tt0(increasing 21 G B)))).
 intros L h raw next data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(scope_u:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ next su).
 assert(scope_t:ArithmeticProjectedRawInput.scoped L(Succ(rn h(rn f n)))(rn h(rn f t)))by exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ next st).
 repeat rewrite rename_term_comp in data;repeat rewrite rename_term_comp in scope_u;repeat rewrite rename_term_comp in scope_t.
 exact(go L _ raw(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)scope_u scope_t data).
Qed.
Theorem with_raw G Q K F T R b v r j n k E D u t A B goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(state:derives G(input Q M F v r(cap Q)j n k E D u t A))(bound:derives G(Le(normal_bound Q)B))
 (go:forall J f raw,mv G J f->val J(rn f(it 21 B))(rn f n)(rn f k)(rn f u)(rn f t)raw->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(with_scoped_raw G Q K F T R b v r j n k E D u t A B goal res state bound).
 intros J f raw more scoped scoped_t data;exact(go J f raw more data).
Qed.
Theorem at_input G Q K F T R b v r j n k E D u t A e mid len pass goal (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u t A))
 (window:win G e mid len v)(tables:derives G(ready(stop v)pass))(bound:derives G(Le(normal_bound Q)(src mid)))
 (last:forall J f raw z H,mv G J f->val J(rn f(it 21(src mid)))(rn f n)(rn f k)(rn f u)(rn f t)raw->
   derives J(trace(rn f(stop v))(acted f pass)(rn f n)raw(rn f len)z H)->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(site:=and_left _ _ _ state).
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen));pose(normal:=and_right _ _ _ (and_left _ _ _ seen)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(replacement:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
   intros J f V move pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))bound).
 pose(tt0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)bound).
 pose(us:=transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ state))(monotone 21 G _ _ bound)).
 pose(models:=ArithmeticTypedSourceTransfer.joint _ _ mm).
 eapply(ArithmeticProjectedNormalSweeps.normal G e mid len v pass M M n k u t _ window tables models models replacement normal cut nn tt0 us last).
Qed.
End ArithmeticDevelopedReadTreeTypingHistory.
Print Assumptions ArithmeticDevelopedReadTreeTypingHistory.at_input.
