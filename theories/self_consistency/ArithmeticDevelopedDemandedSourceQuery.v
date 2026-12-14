(** Pay for the original result classifier only when a source formation
    query exposes it as a product. Its target query supplies its own read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticFactTransport
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationSortRanks ArithmeticTypingRowDescent ArithmeticFusedZeroHead ArithmeticCapturedPairedBinders
 ArithmeticCapturedBinderRows ArithmeticDevelopedRegisteredCallerGrades ArithmeticDevelopedCallerProductClock ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticDevelopedProductEndpointQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedSweepPriceQuery ArithmeticFusedPathDeclarationRootProduct
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode ArithmeticRankedLookupInterfaces ArithmeticOrderDeductions
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformRankedNodes ArithmeticDevelopedDestinationQueries ArithmeticFusedWindowTypeRead ArithmeticFusedPathDeclarationRecoveredProduct.
Module ArithmeticDevelopedDemandedSourceQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation bought:=ArithmeticFusedWindowTypeRead.result.
Definition demand K n k u W:=Imp(prod W)(bought K n k u W).
Lemma absent G Q N E p n W t l y0 b0 (no:derives G(Not(prod W))):derives G(ArithmeticDevelopedSweepPriceQuery.query Q N E p n W t l(pair y0 b0)).
Proof.
 apply ArithmeticDevelopedSweepPriceQuery.introduce;intros J f y m a b c i cb j ann body more ey em head form grades guard.
 apply false_elim;eapply imp_elim;[|exact(ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ form)].
 pose proof(more _ no)as h;unfold Not in h;cbn[rename_formula]in h;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in h;exact h.
Qed.
Lemma demand_ren K n k u W f:rename_formula f(demand K n k u W)=demand(rm f K)(rn f n)(rn f k)(rn f u)(rn f W).
Proof. unfold demand;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,ArithmeticFusedWindowTypeRead.result_ren;reflexivity. Qed.
Theorem from_endpoint G Q K F T R b v r n k E D arg term0 W code p t l y mark
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(typed:derives G(ty Q(Succ n)E term0 W))(sorted:derives G(ty Q(Succ n)E W(srt code)))
 (purchase:derives G(demand K n k arg W))(endpoint:derives G(ep Q K M E D p n k arg W t l(pair y mark))):
 derives G(sweep Q(Succ n)E p n W t l(pair y mark)).
Proof.
 eapply or_elim;[apply(classical G(prod W))| |apply absent,here].
 pose(row0:=imp_elim _ _ _ (under _ (prod W)_ purchase)(here G(prod W))).
 eapply(ArithmeticFusedWindowTypeRead.use _ K n k arg W _ row0);intros J f raw h V later actual.
 pose(move:=fun B(z:derives G B)=>later B(under G(prod W)B z)).
 rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename.
 eapply(ArithmeticDevelopedDestinationQueries.from_endpoint J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)
  (rn f arg)(rn f term0)(rn f W)(rn f code)raw h V(rr f p)(rn f t)(rn f l)(rn f y)(rn f mark)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res)).
 - lift move paid ArithmeticFusedOperandStamp.row_ren.
 - lift move place ArithmeticFusedOperandScene.scene_ren.
 - lift move typed ArithmeticTypedEnvironmentSyntax.typing_rename.
 - pose proof(move _ sorted)as formed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in formed;exact formed.
 - exact actual.
 - pose proof(move _ endpoint)as got;rewrite ArithmeticDevelopedEndpointPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in got;exact got.
Qed.
End ArithmeticDevelopedDemandedSourceQuery.
Print Assumptions ArithmeticDevelopedDemandedSourceQuery.from_endpoint.
