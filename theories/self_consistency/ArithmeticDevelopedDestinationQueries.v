(** A read of a substituted classifier in the designated checker suffices
    for queries at the original product and in other endpoint checkers. *)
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
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformRankedNodes.
Module ArithmeticDevelopedDestinationQueries.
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
Section WithClock.
Context {G Q K F T R b v r} (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q))).
Lemma component_grades n k E D arg W A B ca i cb j raw h L H
 (place:derives G(scene Q F v r n k E D arg))(normal:derives G(nf M(Succ n)W))
 (shape:derives G(Eq W(pi A B)))(before:derives G(grades Q(Succ n)E A B ca i cb j))
 (actual:derives G(row K n k arg W raw h(pi L H))):derives G(grades M n D L H ca i cb j).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(np:derives G(nf M(Succ n)(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode(Succ n)A B mm np).
 pose(left:=and_left _ _ _ before);pose(right:=and_right _ _ _ before).
 pose(ad:=and_left _ _ _ left);pose(bd:=and_left _ _ _ right).
 pose(oa:=and_intro _ _ _ (and_intro _ _ _ ad(and_left _ _ _ kids))(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq ad)).
 pose(ob:=and_intro _ _ _ (and_intro _ _ _ bd(and_right _ _ _ kids))(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq bd)).
 eapply(ArithmeticDevelopedRegisteredCallerGrades.from_components G Q K M F T R b v r(ord Q)n k E D arg A B ca i cb j raw h L H res paid
   (ArithmeticOrderDeductions.reflexive _ _)place oa ob(and_right _ _ _ left)(and_right _ _ _ right)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actual)];eqs|exact(and_right _ _ _ actual)].
Qed.
End WithClock.
Lemma at_source G Q K F T R b v r n k E D arg W raw h V p t l y mark A B ca i cb j ann body
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(normal:derives G(nf M(Succ n)W))
 (shape:derives G(Eq W(pi A B)))(before:derives G(grades Q(Succ n)E A B ca i cb j))
 (actual:derives G(row K n k arg W raw h V))(known:derives G(sweep M n D p n V t l(pair y mark)))
 (head:derives G(Eq y(lam ann body)))(guard:derives G(keeps p n t l y mark)):derives G(rd(pars p)n y mark i j).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k arg W A B raw h V _
   (ArithmeticFusedPathDeclarationProductRanks.compact res)shape actual).
 intros J f q move children;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(end0:=and_left _ _ _ (and_right _ _ _ children)).
 pose proof(move _ actual)as row0;rewrite ArithmeticCapturedBinderRows.row_ren in row0.
 assert(run:derives J(row(rm f K)(rn f n)(rn f k)(rn f arg)(rn f W)(rn f raw)(rn f h)(pi(q 5)(q 6)))).
 { apply and_intro;[exact(and_left _ _ _ row0)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ row0)];eqs]. }
 pose proof(move _ shape)as shape1;cbn[rename_formula]in shape1;rewrite ArithmeticBinaryConstructors.binary_rename in shape1.
 pose(prices:=@component_grades J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r) (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res)
  ltac:(lift move paid ArithmeticFusedOperandStamp.row_ren)(rn f n)(rn f k)(rn f E)(rn f D)(rn f arg)(rn f W)(rn f A)(rn f B)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f raw)(rn f h)(q 5)(q 6)
  ltac:(lift move place ArithmeticFusedOperandScene.scene_ren)ltac:(lift move normal ArithmeticHereditaryNormalSyntax.normal_rename)shape1 ltac:(lift move before ArithmeticRankedLookupInterfaces.grades_ren)run).
 pose proof(move _ known)as answer;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in answer.
 pose proof(move _ head)as fired;cbn[rename_formula]in fired;rewrite ArithmeticBinaryConstructors.binary_rename in fired.
 exact(ArithmeticDevelopedSweepPriceQuery.use J(rm f M)(rn f n)(rn f D)(rr f p)(rn f n)(rn f V)(rn f t)(rn f l)(rn f y)(rn f mark)
  (q 5)(q 6)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f ann)(rn f body)answer fired end0 prices ltac:(lift move guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)).
Qed.
Theorem from_endpoint G Q K F T R b v r n k E D arg term0 W code raw h V p t l y mark
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(typed:derives G(ty Q(Succ n)E term0 W))(sorted:derives G(ty Q(Succ n)E W(srt code)))
 (actual:derives G(row K n k arg W raw h V))(endpoint:derives G(ep Q K M E D p n k arg W t l(pair y mark))):
 derives G(sweep Q(Succ n)E p n W t l(pair y mark)).
Proof.
 pose(known:=ArithmeticDevelopedEndpointPriceQuery.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ endpoint sorted actual).
 pose(normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 apply ArithmeticDevelopedSweepPriceQuery.introduce;intros J f y0 m0 A B ca i cb j ann body move ey eb head shape prices guard.
 pose proof(move _ known)as stored;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in stored.
 pose(now:=ArithmeticDevelopedProductEndpointQuery.change_key _ _ _ _ _ _ _ _ _ _ _ (ArithmeticCallCongruence.pair_equal _ _ _ _ _ ey eb)stored).
 eapply(at_source J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f arg)
   (rn f W)(rn f raw)(rn f h)(rn f V)(rr f p)(rn f t)(rn f l)y0 m0 A B ca i cb j ann body).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res).
 - lift move paid ArithmeticFusedOperandStamp.row_ren.
 - lift move place ArithmeticFusedOperandScene.scene_ren.
 - lift move normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact shape.
 - exact prices.
 - lift move actual ArithmeticCapturedBinderRows.row_ren.
 - exact now.
 - exact head.
 - exact guard.
Qed.
Lemma match_grades G M Y n D A B a0 i0 b0 j0 a i b j
 (mm:derives G(conditions M))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (known:derives G(grades M n D A B a0 i0 b0 j0))(requested:derives G(grades Y n D A B a i b j)):
 derives G(grades M n D A B a0 i b0 j).
Proof.
 pose(ids:=ArithmeticFusedPathDeclarationRootProduct.compare G M Y n D A B a0 i0 b0 j0 a i b j
   (ArithmeticTypedSourceTransfer.joint _ _ mm)my known requested).
 pose(left:=and_left _ _ _ known);pose(right:=and_right _ _ _ known).
 apply and_intro;apply and_intro.
 - exact(and_left _ _ _ left).
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ left)];repeat first[split|apply eq_reflexivity|exact(and_left _ _ _ ids)|exact tt].
 - exact(and_left _ _ _ right).
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ right)];repeat first[split|apply eq_reflexivity|exact(and_right _ _ _ ids)|exact tt].
Qed.
Lemma at_output G Q K F T R b v r n k E D arg W code raw h A B Y a i c j p t l y mark ann body
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(normal:derives G(nf M(Succ n)W))(formed:derives G(ty Q(Succ n)E W(srt code)))
 (actual:derives G(row K n k arg W raw h(pi A B)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (requested:derives G(grades Y n D A B a i c j))(known:derives G(sweep M n D p n(pi A B)t l(pair y mark)))
 (head:derives G(Eq y(lam ann body)))(guard:derives G(keeps p n t l y mark)):
 derives G(rd(pars p)n y mark i j).
Proof.
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(src:=and_intro _ _ _ (and_intro _ _ _ formed normal)(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq formed)).
 pose(out:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R b v r(ord Q)W n k E D arg code raw h(pi A B)
   res paid place(ArithmeticOrderDeductions.reflexive _ _)src actual).
 pose(nout:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k arg W raw h(pi A B)
 (ArithmeticFusedPathDeclarationProductRanks.compact res)mm(ArithmeticFusedPathDeclarationProductRanks.ksize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)actual).
 pose(occ:=and_intro _ _ _ (and_intro _ _ _ out nout)(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mm out)).
 eapply(ArithmeticDevelopedCallerProductClock.at_product G M(ord M)n D(pi A B)(srt code)A B _ mm(ArithmeticOrderDeductions.reflexive _ _)occ(eq_reflexivity _ _)).
 intros J f prev ca ai cb bi cd ci move age fields;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(prices:=ArithmeticDevelopedDeclaredComponentGrades.source_grades _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fields).
 pose(chosen:=match_grades J(rm f M)(rm f Y)(rn f n)(rn f D)(rn f A)(rn f B)ca ai cb bi(rn f a)(rn f i)(rn f c)(rn f j)
 ltac:(lift move mm conditions_rename)ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)prices ltac:(lift move requested ArithmeticRankedLookupInterfaces.grades_ren)).
 pose proof(move _ known)as query;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticCallSyntax.pair_rename in query.
 pose proof(move _ head)as fired;cbn[rename_formula]in fired;rewrite ArithmeticBinaryConstructors.binary_rename in fired.
 exact(ArithmeticDevelopedSweepPriceQuery.use J(rm f M)(rn f n)(rn f D)(rr f p)(rn f n)(pi(rn f A)(rn f B))(rn f t)(rn f l)(rn f y)(rn f mark)
  (rn f A)(rn f B)ca(rn f i)cb(rn f j)(rn f ann)(rn f body)query fired(eq_reflexivity _ _)chosen ltac:(lift move guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)).
Qed.
Theorem to_checker G Q K F T R b v r n k E D arg term0 W p t l y mark Y
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(typed:derives G(ty Q(Succ n)E term0 W))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (endpoint:derives G(ep Q K M E D p n k arg W t l(pair y mark))):
 derives G(ep Q K Y E D p n k arg W t l(pair y mark)).
Proof.
 pose(normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 apply ArithmeticDevelopedEndpointPriceQuery.introduce_at_output.
 intros J f code raw h A B ca i cb j y0 m0 ann body move sorted actual grades0 ey eb head guard.
 pose proof(move _ endpoint)as stored;rewrite ArithmeticDevelopedEndpointPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in stored.
 pose(known:=ArithmeticDevelopedEndpointPriceQuery.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stored sorted actual).
 pose(now:=ArithmeticDevelopedProductEndpointQuery.change_key _ _ _ _ _ _ _ _ _ _ _ (ArithmeticCallCongruence.pair_equal _ _ _ _ _ ey eb)known).
 exact(at_output J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f arg)
   (rn f W)code raw h A B(rm f Y)ca i cb j(rr f p)(rn f t)(rn f l)y0 m0 ann body
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res)ltac:(lift move paid ArithmeticFusedOperandStamp.row_ren)
   ltac:(lift move place ArithmeticFusedOperandScene.scene_ren)ltac:(lift move normal ArithmeticHereditaryNormalSyntax.normal_rename)
   sorted actual ltac:(lift move my ArithmeticTypedSourceTransfer.models_rename)grades0 now head guard).
Qed.
End ArithmeticDevelopedDestinationQueries.
Print Assumptions ArithmeticDevelopedDestinationQueries.from_endpoint.
Print Assumptions ArithmeticDevelopedDestinationQueries.to_checker.
