(** The source product determines both grades even when the registered
    argument normalized in the destination checker. Read the earlier
    operand's physical label at those grades using its original query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticFusedCompactVariableOrigin ArithmeticFusedOperandScene ArithmeticFusedOperandStamp
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedCompactPackage ArithmeticDevelopedCertifiedShift
 ArithmeticTypingRowDescent ArithmeticSelectedStampWitness ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticProductFormationRead ArithmeticDomainSyntax ArithmeticDevelopedRegisteredInputTyping
 ArithmeticDevelopedEnclosingCutoffRead ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticRankedLookupInterfaces ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedReadTreeFiringLambda
 ArithmeticOriginalApplicationOccurrences ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalStructuralRules ArithmeticProjectedSweepWindow ArithmeticSourceLocations ArithmeticTypedModelSyntax ArithmeticDevelopedClassifierTables ArithmeticFusedPathDeclarationSquarePrice ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticDevelopedBookedChart ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedHistoryClock ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredChildren ArithmeticOrderDeductions ArithmeticDigitBounds.
Module ArithmeticDevelopedRegisteredArgumentPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation src:=ArithmeticSelectedStampWitness.obs. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation symb:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation req:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation funds:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

Definition offer G Q n D A p y l goal := forall J f L H a i b j, mv G J f ->
 derives J(Eq(rn f A)(pi L H)) -> derives J(ranks(rm f Q)(rn f n)(rn f D)L H a i b j) ->
 derives J(rd(symb(rr f p))(rn f n)(rn f y)(rn f l)i j) -> derives J(rename_formula f goal).

Local Lemma cast_shift G k a b t (row:derives G(wk k a t))(eq0:derives G(Eq a b)):derives G(wk k b t).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact row|];intros J f m move parts;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ parts)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ parts)];repeat first[split|exact tt|apply eq_reflexivity|exact(move _ eq0)].
Qed.

Local Lemma formed_head G Q M n D z A S0 goal (mq:derives G(conditions Q))(mm:derives G(conditions M))
 (into:derives G(ArithmeticTypedSourceTransfer.includes Q M))(formed:derives G(ty Q n D A S0))
 (value:derives G(typed M n D z A))(lambda:derives G(head z))
 (use:forall J f L H a i b j,mv G J f -> derives J(Eq(rn f A)(pi L H)) ->
     derives J(ranks(rm f Q)(rn f n)(rn f D)L H a i b j) -> derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply (ArithmeticDevelopedRegisteredLeaf.split_head G true z _ lambda);intros J f L body more literal.
 eapply (ArithmeticProductFormationRead.at_lambda J(rm f Q)(rm f M)(rn f n)(rn f D)(rn f z)(rn f A)L body(rn f S0)_
    ltac:(lift more mq conditions_rename) ltac:(lift more mm conditions_rename)
    ltac:(lift more into ArithmeticTypedSourceTransfer.includes_rename) ltac:(lift more formed ArithmeticTypedEnvironmentSyntax.typing_rename)
    ltac:(lift more value ArithmeticFusedCompactVariableOrigin.typed_ren) literal).
 intros K g H a i b j later prod grades;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite rename_term_comp in prod;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in grades.
 exact(use K _ (rn g L) H a i b j (ArithmeticSourceStageSelection.compose _ _ _ _ _ more later) prod grades).
Qed.

Theorem at_product G X K F T R budget peak ctrl n k E D u W C A cod fn x code S0 p t l y b z I script goal
 (Q:=src X)(M:=dst F T R)(rs:res G Q K M F T R budget peak ctrl)
 (prior:derives G(stamp Q K M F peak ctrl(ord Q)))(place:derives G(scene Q F peak ctrl n k E D u))
 (money:derives G(funds peak K))(cut:derives G(Le k n))
 (repl:derives G(ty Q n D u(pi A cod)))(link:derives G(wk k(pi A cod)(pi W C)))
 (op:derives G(ty Q(Succ n)E fn(pi W C)))(wtype:derives G(ty Q(Succ n)E W(srt code)))(arg:derives G(ty Q(Succ n)E x W))
 (formed:derives G(ty Q n D A S0))(endpoint:derives G(typed M n D z A))(mi:derives G(conditions I))(known:derives G(read I n y script z))
 (issued:derives G(req Q(Succ n)E p n W t l(pair y b)))(step:derives G(keep p n t l y b))(physical:derives G(head y))
 (use:offer G Q n D A p y b goal):derives G goal.
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose (lambda:=ArithmeticDevelopedReadTreeFiringLambda.read_lambda G I n y script z mi physical known).
 eapply (formed_head G Q M n D z A S0 _ mq (ArithmeticFusedPathDeclarationProductRanks.normal rs)
    (ArithmeticFusedPathDeclarationProductRanks.incl rs) formed endpoint lambda).
 intros J f L H ca i cb j more prod grades.
 pose(full:=ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ prod (eq_reflexivity J(rn f cod))).
 pose proof(more _ repl)as r0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in r0.
 pose proof(more _ link)as w0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in w0.
 pose proof(more _ op)as op0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in op0.
 pose proof(more _ wtype)as wt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in wt.
 pose proof(more _ issued)as ask;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in ask.
 pose (bank:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs).
 apply (use J f L H ca i cb j more prod grades).
 eapply (ArithmeticDevelopedEnclosingCutoffRead.ArithmeticDevelopedEnclosingCutoffHead.at_function J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f peak)(rr f ctrl)
   (rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f W)(rn f C)L H(rn f cod)(rn f fn)(rn f x)(rn f code)(rm f Q)ca i cb j(rr f p)(rn f t)(rn f l)(rn f y)(rn f b)
   bank ltac:(lift more prior ArithmeticFusedOperandStamp.row_ren) ltac:(lift more place ArithmeticFusedOperandScene.scene_ren)
   (ArithmeticFusedPathDeclarationProductRanks.compact bank) (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize bank))
   ltac:(lift more money ArithmeticDevelopedCompactPackage.funded_ren)).
 - eapply ArithmeticFactTransport.transport;[|exact r0];eqs.
 - exact op0.
 - exact wt.
 - lift more arg ArithmeticTypedEnvironmentSyntax.typing_rename.
 - exact (more _ cut).
 - exact (cast_shift _ _ _ _ _ w0 full).
 - exact (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mq conditions_rename)).
 - exact grades.
 - exact ask.
 - lift more step ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
 - lift more physical ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
Theorem at_registered G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p q b (v o:nat->term)
 fn x result uf lf ux lx e mid rem pass d g flag code z M O N H E0 goal
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (E:=a 1)(src:=ArithmeticProjectedSweepWindow.source mid)(initial:=ArithmeticSourceLocations.at_model mid)
 (available:ArithmeticDevelopedPhysicalStructuralRules.budget G X Z P w I U D V C oh th K Y E F T R budget peak ctrl)
 (money:derives G (funds peak K))(level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))(step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (right:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a x (o 12) ux lx (o 0) (o 3) (o 13)))
 (rt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) ux lx n (v 2) (v 4))
 (instance:Q=ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill initial) O N H E0)
 (fits:derives G (ArithmeticFusedPathDeclarationSquarePrice.bounds initial src))
 (win:ArithmeticProjectedSweepWindow.paid G e mid (Succ rem) peak)
 (tables:derives G (ArithmeticParallelPassBounds.ready (ArithmeticProjectedSweepWindow.end_value peak) pass)) (time:derives G (Le d rem))
 (edge:derives G (ArithmeticParallelPassObservation.obs q n (v 2) (v 8)))
 (child:derives G (ArithmeticDevelopedBookedChart.booked p q d n (v 8) (v 10) g flag))
 (A Pol:ArithmeticRankedOccurrenceInduction.motive)(tree:derives G (ArithmeticFusedOccurrenceCopyTreeLive.good A p n (v 8) (v 10)))
 (past:derives G (ArithmeticDevelopedHistoryClock.line (ArithmeticFusedOccurrenceCopyPolicy.observed A Pol) p
     (ArithmeticParallelPassBounds.runs (ArithmeticProjectedSweepWindow.end_value peak)) (pass 4) d))
 (mm:derives G (conditions M))(known:derives G (ArithmeticTypedSourcePackets.read M n (v 8) code z))
 (issued:derives G(req Q(Succ n)E p n(o 0)(v 2)(v 4)(pair(v 8)(v 10))))
 (kept:derives G(keep p n(v 2)(v 4)(v 8)(v 10)))(physical:derives G(head(v 8)))
 (use:offer G Q n D(v 7)p(v 8)(v 10)goal):derives G goal.
Proof.
 pose (received:=ArithmeticDevelopedRegisteredInputTyping.at_read G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p q b v o fn x result
    uf lf ux lx e mid rem pass d g flag code z M O N H E0 available money level machine step original left lt chosen right rt instance fits
    win tables time edge child A Pol tree past mm known).
 eapply (ArithmeticDevelopedRegisteredInputTyping.selected_product G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p b v o
    fn x result uf lf _ available level machine step original left lt chosen).
 intros J f B c more rep link formed.
 destruct available as [grant ready root decl rs prior site my].
 pose (place:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level) site).
 assert (cut:derives G(Le(w 4)n)) by(eapply ArithmeticOrderDeductions.right_equality;[exact(and_left _ _ _ (and_right _ _ _ place))|apply ArithmeticDigitBounds.extend_left]).
 pose proof(more _ original)as old;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old.
 pose (parts:=and_left _ _ _ (and_right _ _ _ old)).
 pose proof(more _ issued)as ask;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in ask.
 pose proof(more _ received)as value;rewrite ArithmeticDevelopedRegisteredInputTyping.judgment_ren in value.
 eapply(at_product J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f peak)(rr f ctrl)
  (rn f n)(rn f(w 4))(rn f E)(rn f D)(rn f(w 5))(rn f(o 0))(rn f(o 1))(rn f(v 7))B(rn f fn)(rn f x)(rn f(o 2))(srt c)
  (rr f p)(rn f(v 2))(rn f(v 4))(rn f(v 8))(rn f(v 10))(rn f z)(rm f M)(rn f code)_
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)
  ltac:(lift more prior ArithmeticFusedOperandStamp.row_ren) ltac:(lift more place ArithmeticFusedOperandScene.scene_ren)
  ltac:(lift more money ArithmeticDevelopedCompactPackage.funded_ren) (more _ cut) rep link
  ltac:(EAProofTactics.ProjectField.field parts) ltac:(EAProofTactics.ProjectField.field parts) ltac:(EAProofTactics.ProjectField.field parts)
  formed (and_left _ _ _ value) ltac:(lift more mm conditions_rename) ltac:(lift more known ArithmeticTypedSourcePackets.read_rename)
  ask ltac:(lift more kept ArithmeticFusedOccurrenceCopySweepCode.keeps_ren) ltac:(lift more physical ArithmeticFusedOccurrenceCopyHead.shape_ren)).
 intros L g0 U0 V0 ca i cb j later eq0 grd actual;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change (derives L(ranks(rm g0(rm f Q))(rn g0(rn f n))(rn g0(rn f D))U0 V0 ca i cb j)) in grd.
 rewrite rename_term_comp in eq0;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in grd.
 pose (fg:=fun h=>g0(f h)).
 assert (same:forall h,rr g0(rr f p)h=rr fg p h)by(intro h;apply rename_term_comp).
 rewrite (ArithmeticFusedOccurrenceCopyInterface.reading_ext (symb(rr g0(rr f p)))(symb(rr fg p)) _ _ _ _ _
    ltac:(intros [|[|[|h]]];unfold symb,ArithmeticUniformStampObservers.rank_size;repeat rewrite same;reflexivity)),!rename_term_comp in actual.
 exact(use L _ U0 V0 ca i cb j (ArithmeticSourceStageSelection.compose _ _ _ _ _ more later) eq0 grd actual).
Qed.
End ArithmeticDevelopedRegisteredArgumentPrices.
Print Assumptions ArithmeticDevelopedRegisteredArgumentPrices.at_product.
Print Assumptions ArithmeticDevelopedRegisteredArgumentPrices.at_registered.
