(** Obtain the declaration certificate from the original retained substitution
    and install it on the same pass that reads its classifier. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSelectedStampWitness
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds
 ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticFusedSelectedIndexedBooked ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticFusedSelectedIndexedSigned ArithmeticFusedSelectedIndexedHigh ArithmeticFusedSelectedIndexedHistory
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedQueryInclusion ArithmeticDevelopedIndexedRead ArithmeticDevelopedBookedRead ArithmeticDevelopedCompactPackage ArithmeticFusedSelectedOperandLookup.
Module ArithmeticDevelopedRegisteredRead.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation offer:=ArithmeticDevelopedBookedRead.offer. Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Abbreviation located:=ArithmeticFusedSelectedIndexedEndpoint.located. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation rules R:=(ArithmeticDevelopedIndexedRead.rules_at true (located Zero Zero Zero) R).
Lemma scheduled R (included:ArithmeticDevelopedQueryInclusion.included seed R) G K e mid len v pass n k C u t y d result
 (window:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))
 (raw:value G(src mid)n k u t y)(deadline:derives G(Le d len))(alg:rules R)(mk:derives G(conditions K))
 (budget:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:offer G K n k u t y result):
 ArithmeticFusedSelectedIndexedHistory.consumer_with true G(shared(dst v)pass)n k C y d result.
Proof.
 intros J f X V move registered.
 eapply(ArithmeticFusedSelectedIndexedBooked.controls_at true(located(rn f k)(rn f C)V)).
 - intro i;apply ArithmeticDevelopedBookedRead.control.
 - eapply(ArithmeticDevelopedIndexedRead.read_located R included J(rename_parameters f K)X _ (moved f mid)(rn f len)(rn f v)(act f pass)
    (rn f n)(rn f k)(rn f C)V(rn f u)(rn f t)(rn f y)(rn f d)(rename_formula f result)).
   + exact(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ move window).
   + pose proof(move _ tables)as h;rewrite ArithmeticParallelPassBounds.ready_rename in h;unfold dst in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   + pose proof(move _ nn)as h;cbn[rename_formula]in h;rewrite ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
   + pose(h:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f move raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in h;exact h.
   + exact(move _ deadline).
   + exact alg.
   + lift move mk conditions_rename.
   + lift move budget ArithmeticDevelopedCompactPackage.funded_ren.
   + intros L g steps z more row;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row;repeat rewrite rename_term_comp in row.
     exact(go L _ steps z(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)row).
   + exact registered.
Qed.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort).
Theorem at_source R (included:ArithmeticDevelopedQueryInclusion.included seed R) G Q F T A v r p q root s D C t U c d e mid len peak pass y K result
 (base:basis G Q F T A(wide v)v r p q root s D C)(depth:derives G(Eq(r 0)(root 0)))(room:derives G(bounds Q(src mid)))
 (classified:derives G(ty Q(Succ(s 0))(s 1)t U))(formation:derives G(ty(target F T A)(Succ(s 0))(s 1)U(srt c)))
 (credit:derives G(Le(r 8)d))(scope:ArithmeticProjectedRawInput.scoped G(s 0)(s 3))(raw:value G(src mid)(s 0)(s 2)(s 3)U y)
 (window:paid G e mid len peak)(tables:derives G(tbl(dst peak)pass))(nn:derives G(Le(s 0)(src mid)))(deadline:derives G(Le d len))
 (alg:rules R)(mk:derives G(conditions K))(budget:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (go:offer G K(s 0)(s 2)(s 3)U y result):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedIndexedHistory.located G Q F T A v r p q root s D C t U c d(src mid)(shared(dst peak)pass)y result
   base depth room classified formation credit(ArithmeticTypedSourceParallelContractum.shared_model G(dst peak)pass tables)scope raw).
 exact(scheduled R included G K e mid len peak pass(s 0)(s 2)(s 1)(s 3)U y d result window tables nn raw deadline alg mk budget go).
Qed.
End ArithmeticDevelopedRegisteredRead.
Print Assumptions ArithmeticDevelopedRegisteredRead.at_source.
