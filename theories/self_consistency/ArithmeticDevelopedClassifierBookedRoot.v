(** The actual at_booking input has grade zero. Comparing just its raw term
    and stamp to the physical input determines the retained body's grade,
    even in a different observer, at a different depth or a different age. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticMaximumFunctionality ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticUniformSweepBeta
 ArithmeticUniformSweepWitness ArithmeticUniformContractumSupply ArithmeticDevelopedClassifierFiring ArithmeticDevelopedClassifierAddressed
 ArithmeticDevelopedClassifierBinary ArithmeticDevelopedClassifierOperatorCap ArithmeticDevelopedBookedChart ArithmeticDevelopedRigidReturn
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyActiveDeadline
 ArithmeticDevelopedReturnCases ArithmeticDevelopedReturnPrices ArithmeticFactTransport ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice.
Module ArithmeticDevelopedClassifierBookedRoot.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ClassifierCopyBranches.grant).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation plain:=ArithmeticRankedRedexCases.entry.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation flat t:=(Not(ArithmeticFusedOccurrenceCopyHead.shape true t)).
Local Abbreviation core:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q)Q).

Local Lemma zero_neutral G p d n t l g h
 (M:derives G(ArithmeticRankedRedexCases.model_at p))(rt:derives G(plain p d n t l g h))(fee:derives G(Eq g Zero)):
 derives G(flat t).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G p d n t l g h _ M rt).
 intros J f m k z bounds ed en et el eg eh tests kids.
 unfold Not;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 destruct k as [[]|[]|[]];try solve[refine(ArithmeticDevelopedRigidReturn.not_lambda J _ _ _ _ (symmetry _ _ _ et));discriminate].
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply forward;[apply arithmetic,order_zero|]. eapply right_equality;[exact(transitivity _ _ _ _ eg(m _ fee))|exact(and_left _ _ _ tests)].
Qed.
Section Actual.
Context {G pol p0 q0 limit n raw mark flag p q d old s r}
 (booking:derives G(ArithmeticDevelopedBookedChart.booked p0 q0 limit n raw mark Zero flag))
 (site:ArithmeticUniformSweepSite.site G(clocked Q pol)p q d(op old)s(r 9))
 (raw_at:derives G(Eq(appl s)raw))(stamp_at:derives G(Eq(lab s)mark)).
Local Lemma grade:derives G(Eq(s 10)Zero).
Proof.
 pose(data:=and_right _ _ _ booking).
 pose(obs:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ data))).
 pose(rt:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(bank:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site)).
 exact(ArithmeticDevelopedClassifierOperatorCap.match_grade G (pars p) (pars p0) (s 0) (s 1) limit n (appl s) (lab s) raw mark (s 10) Zero Zero flag
  (and_left _ _ _ (and_right _ _ _ bank))(and_left _ _ _ (and_right _ _ _ obs))
  (and_left _ _ _ (ArithmeticUniformSweepSite.parent site))rt raw_at stamp_at).
Qed.
Theorem body_at_booking L (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (aligned:derives G(ArithmeticUniformSweepBetaSource.align s r)):
 ArithmeticDevelopedClassifierAddressed.body_prices (G:=G)(p:=p)(s:=s)(r:=r).
Proof.
 pose(md:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(rt:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(fee:=transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ aligned))grade).
 pose(neg:=zero_neutral G(pars p)d(Succ(s 1))(r 3)(r 11)(r 13)(r 16)
   (and_left _ _ _ (and_right _ _ _ md))(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rt))))fee).
 intros J f i j more bi bj body ask;apply false_elim;pose proof(more _ neg)as nf.
 unfold Not in nf;cbn [rename_formula]in nf;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in nf.
 exact(imp_elim _ _ _ nf body).
Qed.

Theorem unselected_at_booking L C a h
 (edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked Q pol)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(aligned:derives G(ArithmeticUniformSweepBetaSource.align s r))
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (miss:derives G(Not(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C)Zero(r 3))))
 (addressed:ArithmeticDevelopedClassifierAddressed.requests G p L s r d C a):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(appl s)(lab s)(s 10)Zero(r 9)a h).
Proof.
 exact(ArithmeticDevelopedClassifierAddressed.unselected_input site edges kids fr cp post addressed miss (body_at_booking L fr aligned)).
Qed.

Theorem last_at_booking L C a h
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocked Q pol)p d old s r))
 (fr:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (window:derives G(Le(Succ d)limit))(one_left:derives G(Le limit(Succ Zero))):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(appl s)(lab s)(s 10)Zero(r 9)a h).
Proof.
 pose(paid:=ArithmeticDiscreteOrder.reflects _ _ _ (transitive _ _ _ _ window one_left)).
 pose(last:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ paid(zero _ _)).
 pose(md:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(rt:=and_left _ _ _ post).
 eapply ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree;[exact(ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ site)|
   exact(ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ kids)|exact fr|exact cp|exact post| |].
 - eapply ArithmeticDevelopedClassifierBinary.zero_tree;[exact(and_left _ _ _ (and_right _ _ _ md))|].
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rt)];repeat first[split|exact tt|apply eq_reflexivity|exact last].
 - eapply ArithmeticDevelopedReturnPrices.returns;[exact md|exact rt|].
   eapply ArithmeticDevelopedReturnCases.nonlambda.
   exact(zero_neutral G(pars p)d(s 1)(r 9)a(s 10)h(and_left _ _ _ (and_right _ _ _ md))(and_left _ _ _ rt)grade).
Qed.
End Actual.
End ArithmeticDevelopedClassifierBookedRoot.
Print Assumptions ArithmeticDevelopedClassifierBookedRoot.body_at_booking.
Print Assumptions ArithmeticDevelopedClassifierBookedRoot.last_at_booking.
Print Assumptions ArithmeticDevelopedClassifierBookedRoot.unselected_at_booking.
