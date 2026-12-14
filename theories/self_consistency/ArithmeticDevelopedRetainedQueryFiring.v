(** Recover source-query prices at a retained ordinary beta, using the
    operator child's own read for the strict induction inequality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticSelectedStampWitness ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLambdaView ArithmeticLiftedPassProgram ArithmeticStampCopyProgram
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedPathDeclarationNestedReturn ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticLiftedPassCases ArithmeticDevelopedRawRetainedReturn ArithmeticDevelopedRawLowerReturn ArithmeticDevelopedRetainedBodyClock ArithmeticDevelopedFrameClassifierReturn
 ArithmeticSelectedLambdaComparison ArithmeticDevelopedCertifiedShift ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedLowerSortReturn ArithmeticRankedLookupInterfaces
 ArithmeticFusedOperandStamp ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticTypingRowDescent
 ArithmeticCapturedBetaEndpoint ArithmeticRankedOccurrenceInduction ArithmeticSourceStageSelection ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticTreeCodes ArithmeticDevelopedRegisteredLeaf
 ArithmeticFusedOccurrenceCopyHead ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingOffsetParameters ArithmeticLiftedPassFunctionality ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedCompactPackage ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedRetainedQueryFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation gr:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Abbreviation scope p n t:=(fact(p 3)(Succ(p 1))Scope[n;t]). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rd p:=(ArithmeticFusedOccurrenceCopyInterface.reading(pars p)). Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation label:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation edge:=ArithmeticLiftedPassCases.observations. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Lemma in_stamp G q n t head fee al bl i j (h:derives G(ArithmeticFusedOccurrenceCopyInterface.reading q n t(bind head fee al bl)i j)):
 derives G(Eq i fee).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyInterface.language G true q t(bind head fee al bl)n i j);[exact h|].
 intros J f s more fits side;pose proof(and_left _ _ _ (and_right _ _ _ side))as mark.
 unfold bind in mark;rewrite !ArithmeticCallSyntax.pair_rename in mark.
 apply symmetry;exact(ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ mark)).
Qed.
Theorem at_view G X Z K F T R budget v r n k E D fn x W o U L H a i b j p q grid (s:nat->term)
 d e gh agf outG outF A t B u al bl ag bg dom ah bh
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D(lam(s 7)(s 11))))(old:derives G(orig X(Succ n)E fn x W o))
 (outer:derives G(signed X Z n D(lam(s 7)(s 11))U(label beta s)))(weak:derives G(link k U(pi(o 0)(o 1))))
 (cash:derives G(ArithmeticDevelopedCompactPackage.funded v K))(cut:derives G(Le k n))
 (result:derives G(Eq W(pi L H)))(request:derives G(gr Q(Succ n)E L H a i b j))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M gh)(ms:derives G(rank(src X)))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(model(grid 3)(grid 2)(Succ(grid 3))))
 (marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (op:derives G(part p d n(s 7)(s 11)(label beta s)gh al bl ag bg dom ah bh))
 (cost:derives G(rd p n(lam(s 7)(s 11))(label beta s)(o 3)(o 5)))
 (arg:derives G(row p d n(s 8)(s 10)(s 15)agf))(sc:derives G(scope p n(s 8)))(step:derives G(edge grid beta s))(out:derives G(row q e n(s 12)(s 13)outG outF))
 (body:derives G(Eq(s 11)(lam A t)))(last:derives G(Eq(s 12)(lam B u))):
 derives G(rd q n(s 12)(s 13)i j).
Proof.
 pose(header:=and_left _ _ _ op);pose(price:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ header)).
 pose(grade:=in_stamp G(pars p)n(lam(s 7)(s 11))(s 14)(s 15)(s 16)(s 17)(o 3)(o 5)cost).
 pose(id0:=transitivity _ _ _ _ grade price).
 assert(low:derives G(Le(Succ(o 3))gh))by(eapply ArithmeticOrderDeductions.left_equality;[apply successor,symmetry;exact id0|field op]).
 pose(cal:=ArithmeticDevelopedRetainedBodyClock.calibrate G X Z K F T R budget v r n k E D fn x W o U L H a i b j gh(s 7)(s 11)(s 14)(s 15)(s 16)(s 17)p
  res paid place old outer weak cash cut result request ih low ms mp).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ header)).
 pose(br:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op))).
 pose(child:=ArithmeticDevelopedFrameClassifierReturn.change_mark G p d(Succ n)(s 11)bl(s 17)bg bg bh(symmetry _ _ _ mark)(eq_reflexivity _ _)br).
 pose(known:=ArithmeticDevelopedRawLowerReturn.realize G p d(Succ n)(s 11)(s 17)bg bh A t i j mp child body cal).
 exact(ArithmeticDevelopedRawRetainedReturn.at_operator_view G p q grid s n d e gh agf outG outF A t B u i j al bl ag bg dom ah bh mp mq raw marks op arg sc step out body last known).
Qed.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rm:=rename_parameters.
Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Definition firing p grid (s:nat->term) n d gh agf outG outF al bl ag bg dom ah bh oi oj:=
 And(bank p)(And(model(grid 3)(grid 2)(Succ(grid 3)))(And(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4))
 (And(part p d n(s 7)(s 11)(label beta s)gh al bl ag bg dom ah bh)(And(rd p n(lam(s 7)(s 11))(label beta s)oi oj)
 (And(row p d n(s 8)(s 10)(s 15)agf)(And(scope p n(s 8))(And(edge grid beta s)(row p d n(s 12)(s 13)outG outF)))))))).
Lemma firing_ren p grid s n d gh agf outG outF al bl ag bg dom ah bh oi oj f:
 rename_formula f(firing p grid s n d gh agf outG outF al bl ag bg dom ah bh oi oj)=
 firing(rr f p)(rr f grid)(rr f s)(rn f n)(rn f d)(rn f gh)(rn f agf)(rn f outG)(rn f outF)(rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f ah)(rn f bh)(rn f oi)(rn f oj).
Proof.
 unfold firing;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.models_ren,model_rename,ArithmeticStampCopyProgram.model_rename,ArithmeticUniformLambdaView.parts_ren,
 ArithmeticFusedPathDeclarationNestedReturn.read_ren,!ArithmeticUniformStampObservers.row_ren,fact_rename,ArithmeticLiftedPassFunctionality.observations_ren,ArithmeticBinaryConstructors.binary_rename.
 cbn[label];unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity.
Qed.
Local Ltac site_fields m res paid place old outer weak cash cut ih ms fired:=first[
 exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)|lift m paid ArithmeticFusedOperandStamp.row_ren|
 solve[let a:=fresh in pose proof(m _ place)as a;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in a;exact a]|
 lift m old ArithmeticOriginalApplicationOccurrences.origin_ren|
 solve[let a:=fresh in pose proof(m _ outer)as a;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in a;cbn[label]in a;unfold bind in a;rewrite !ArithmeticCallSyntax.pair_rename in a;exact a]|
 solve[let a:=fresh in pose proof(m _ weak)as a;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in a;exact a]|
 lift m cash ArithmeticDevelopedCompactPackage.funded_ren|exact(m _ cut)|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|
 exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m ms)|lift m fired firing_ren].
Theorem at_sweep G X Z K F T R budget v r n k E D fn x W o U p grid (s:nat->term)
 d gh agf outG outF al bl ag bg dom ah bh F0 L0
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D(lam(s 7)(s 11))))(old:derives G(orig X(Succ n)E fn x W o))
 (outer:derives G(signed X Z n D(lam(s 7)(s 11))U(label beta s)))(weak:derives G(link k U(pi(o 0)(o 1))))
 (cash:derives G(ArithmeticDevelopedCompactPackage.funded v K))(cut:derives G(Le k n))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M gh)(ms:derives G(rank(src X)))
 (fired:derives G(firing p grid s n d gh agf outG outF al bl ag bg dom ah bh(o 3)(o 5)))
 (body:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(s 11))):
 derives G(sweep Q(Succ n)E p n W F0 L0(pair(s 12)(s 13))).
Proof.
 apply ArithmeticDevelopedSweepPriceQuery.introduce;intros J f y b L H ca i cb j A t more ey eb begin0 result request guard.
 pose(pp:=rr f p).
 pose(last:=transitivity _ _ _ _ ey begin0).
 pose proof(more _ body)as oldhead;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in oldhead.
 eapply(ArithmeticFusedOccurrenceCopyInterfaceUse.point J(pars pp)(rn f n)(rn f(s 12))(rn f(s 13))y b i j (symmetry _ _ _ ey)(symmetry _ _ _ eb)).
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head J true(rn f(s 11))_ oldhead).
 intros I g A0 t0 ext head;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(h:=fun z=>g(f z));pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext).
 pose proof(move _ fired)as facts;rewrite firing_ren in facts.
 assert(same:forall z,rr g pp z=rr h p z)by(intro z;exact(rename_term_comp(p z)g f)).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (pars(rr g pp))(pars(rr h p)) _ _ _ _ _ ltac:(intros [|[|[|u]]];unfold pars,ArithmeticUniformStampObservers.rank_size;repeat rewrite same;reflexivity)),!rename_term_comp.
 rewrite rename_term_comp in head.
 eapply(at_view I(rx h X)(rn h Z)(rm h K)(rf h F)(rn h T)(rn h R)(rn h budget)(rn h v)(rr h r)(rn h n)(rn h k)(rn h E)(rn h D)(rn h fn)(rn h x)(rn h W)(rr h o)
 (rn h U)(rn g L)(rn g H)(rn g ca)(rn g i)(rn g cb)(rn g j)(rr h p)(rr h p)(rr h grid)(rr h s)(rn h d)(rn h d)(rn h gh)(rn h agf)(rn h outG)(rn h outF)A0 t0(rn g A)(rn g t)
 (rn h al)(rn h bl)(rn h ag)(rn h bg)(rn h dom)(rn h ah)(rn h bh)).
 all:try solve[site_fields move res paid place old outer weak cash cut ih ms fired|field facts|exact head].
 - exact(move (Le k n) cut).
 - pose proof(ext _ result)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in e;exact e.
 - pose proof(ext _ request)as price;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticCapturedBetaEndpoint.model_comp in price;
   change(rn g(Succ(rn f n)))with(Succ(rn g(rn f n)))in price;rewrite !rename_term_comp in price;exact price.
 - pose proof(ext _ last)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in e;exact e.
Qed.
End ArithmeticDevelopedRetainedQueryFiring.
Print Assumptions ArithmeticDevelopedRetainedQueryFiring.at_view.
Print Assumptions ArithmeticDevelopedRetainedQueryFiring.at_sweep.
