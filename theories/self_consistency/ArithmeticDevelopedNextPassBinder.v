(** Read the two prices from the actual output binder. The stamped body
    constructor fixes its root grade in any rank graph and at any depth. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairDeductions ArithmeticTreeDeductions
 ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexCases
 ArithmeticRankedRedexProgram ArithmeticRankedGradeFunctionality ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame
 ArithmeticUniformRankedNodes ArithmeticRankedCompactRows ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticDevelopedObservedNode ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedNextPassBinder.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation graph:=ArithmeticRankedRedexCases.model_at. Local Abbreviation row:=ArithmeticRankedRedexCases.entry.
Local Abbreviation src:=ArithmeticRankedRedexCases.source. Local Abbreviation mark:=ArithmeticRankedRedexCases.stamp.
Local Abbreviation grade:=ArithmeticRankedRedexCases.grade. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Ltac equalities:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma at_row G w d n t l v flag A k u g i al (mw:derives G(graph w))(node:derives G(row w d n t l v flag))
 (term0:derives G(Eq t(lam A(src k u))))(label:derives G(Eq l(bind g i al(mark k u)))):
 derives G(rd w n t l i(grade k u)).
Proof.
 eapply(ArithmeticRankedRedexCases.invert _ _ _ _ _ _ _ _ _ mw node).
 intros J f more kind s room dep level subj lab price hf tests kids.
 pose proof(more _ term0)as t0;cbn[rename_formula]in t0;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticRankStampShiftFrame.source_rename in t0.
 pose(typed:=transitivity _ _ _ _ subj t0).
 destruct kind as [[]|[]|[]];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact typed];discriminate].
 pose proof(more _ label)as l0;cbn[rename_formula]in l0;unfold bind in l0;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticRankStampShiftFrame.stamp_rename in l0.
 pose(stamped:=transitivity _ _ _ _ lab l0).
 pose(dom:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ stamped)).
 pose(bmark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ stamped)).
 pose(term1:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ typed).
 pose(rank1:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mw).
 pose(bg:=ArithmeticRankedGradeFunctionality.against J(rr f w)(s 0)(Succ(s 1))(s 3)(s 5)(s 7)(s 9)k(rr f u)
    rank1(snd kids)(symmetry _ _ _ term1)(symmetry _ _ _ bmark)).
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren,ArithmeticRankStampShiftFrame.grade_rename.
 pose proof(more _ node)as rt;unfold row in rt;rewrite ArithmeticRankedRedexProgram.fact_rename in rt.
 eapply(ArithmeticFusedOccurrenceCopyInterface.from_rows J(rr f w)(s 0)(rn f n)(rn f t)(rn f l)(s 11)(Succ Zero)
    (s 2)(s 3)(s 4)(s 5)(rn f i)(grade k(rr f u))(s 6)(s 8)(s 9)).
 - apply symmetry;exact subj.
 - eapply transitivity;[apply symmetry;exact lab|];apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact dom]|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact rt];equalities.
 - eapply ArithmeticFactTransport.transport;[|exact(fst kids)];equalities.
 - pose(depth:=successor _ _ _ level);eapply ArithmeticFactTransport.transport;[|exact(snd kids)];equalities.
Qed.
Theorem output G Q p n t l A k s g i al (model:derives G(graph(pars p)))(observed:derives G(ArithmeticDevelopedObservedNode.now p n t l))
 (term0:derives G(Eq t(lam A(src k s))))(label:derives G(Eq l(bind g i al(mark k s)))):
 derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed Q)true p n t l i(grade k s)).
Proof.
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda.
 eapply(ArithmeticDevelopedObservedNode.open_node G p n t l _ observed);intros J f d v h more node.
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren,ArithmeticRankStampShiftFrame.grade_rename.
 eapply(at_row J(pars(rr f p))d(rn f n)(rn f t)(rn f l)v h(rn f A)k(rr f s)(rn f g)(rn f i)(rn f al)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more model).
 - exact node.
 - pose proof(more _ term0)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticRankStampShiftFrame.source_rename in z;exact z.
 - pose proof(more _ label)as z;cbn[rename_formula]in z;unfold bind in z;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticRankStampShiftFrame.stamp_rename in z;exact z.
Qed.
End ArithmeticDevelopedNextPassBinder.
Print Assumptions ArithmeticDevelopedNextPassBinder.at_row.
Print Assumptions ArithmeticDevelopedNextPassBinder.output.
