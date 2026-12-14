(** Lift the reduced, addressed demands through the actual position table
    and renamed beta frame, then run the receiver's contractum induction. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticUniformStampObservers
 ArithmeticOffsetSubstitutionSetup ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepProvenance ArithmeticRankedRedexProgram ArithmeticLiftedPassEdges
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionStart ArithmeticFusedOccurrenceCopyRootedDeadline
 ArithmeticFusedOccurrenceCopyResidual ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedFilteredDeadline
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyRequests ArithmeticRankedOccurrenceInduction
 ArithmeticFusedOccurrenceCopyCapturedQuery ArithmeticFusedOccurrenceCopyDeadline ArithmeticUniformSweepEffects
 StructuralCodes ArithmeticEquality ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticLiftedPassInvariant ArithmeticDevelopedRegisteredPrices
 ArithmeticDevelopedRigidReturn ArithmeticFusedOccurrenceCopySpineReturn ArithmeticDevelopedNormalReturn ArithmeticDevelopedReturnPrices ArithmeticDevelopedClassifierBinary ArithmeticDevelopedClassifierOperators.
Module ArithmeticDevelopedClassifierRoot.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn := rename_term.
Local Abbreviation rp := ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cb := ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation rank := ArithmeticUniformStampObservers.rank_size.
Local Abbreviation frame := ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation work := ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert := ArithmeticUniformContractumSupply.certified.
Local Abbreviation basis := ArithmeticFusedOccurrenceCopyRootedDeadline.basis.
Local Abbreviation model p Z := (ArithmeticFusedOccurrenceCopyPosition.model (ArithmeticFusedOccurrenceCopyPosition.size (rank p)) Z).
Local Abbreviation seed := ArithmeticFusedOccurrenceCopyPositionStart.seed.

Section Questions.
Variable initial:ArithmeticRankedOccurrenceInduction.motive.
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant initial).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Definition addressed_for G p box L s r Z base := forall J u p' box' L' s' r' Z' base', mv G J u ->
 (forall i,p' i=rn u(p i)) -> (forall i,box' i=rn u(box i)) -> L'=rp u L ->
 (forall i,s' i=rn u(s i)) -> (forall i,r' i=rn u(r i)) -> Z'=rn u Z ->
 (forall i,base' i=rn u(base i)) -> (ArithmeticDevelopedClassifierOperators.charges_for initial) J p' box' L' s' r' Z' base'.
Definition requests_for G p L s r d C a := forall K f Z, mv G K f ->
 derives K(model (ren f p) Z) -> derives K(seed(ren f p)(ren f s)(ren f r)(rn f a) Z) ->
 addressed_for K (ren f p) (cb(ren f p)(ren f s)(ren f r)(rn f d)(rn f C)) (rp f L)
   (ren f s)(ren f r) Z (basis(ren f r)(rn f a)).
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key Q true).
Local Abbreviation base := (ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive Q).
Local Lemma operand_here G p q old s r L d
 (S:ArithmeticUniformSweepSite.site G base p q d (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (V:derives G(ArithmeticUniformSweepProvenance.call base p d old s r))(F:frame G p old s d r L):
 (ArithmeticDevelopedClassifierOperators.operand_step_for initial) G p s r.
Proof.
 intros i j bi bj;apply imp_intro.
 eapply (ArithmeticFusedOccurrenceCopyCapturedQuery.returned _ grant p q old s r L d i j);
 [eapply ArithmeticUniformSweepEffects.under_site;exact S|apply under;exact V|
 eapply ArithmeticFusedOccurrenceCopyDeadline.under_frame;exact F|apply under;exact bi|apply under;exact bj|apply here].
Qed.
Local Lemma operand_ext G p s r p' s' r'
 (ep:forall i,p' i=p i)(es:forall i,s' i=s i)(er:forall i,r' i=r i):
 (ArithmeticDevelopedClassifierOperators.operand_step_for initial) G p s r -> (ArithmeticDevelopedClassifierOperators.operand_step_for initial) G p' s' r'.
Proof.
 intros f i j bi bj;unfold rank in bi,bj;repeat rewrite ep in bi,bj.
 unfold key;rewrite !(ArithmeticRankedOccurrenceInduction.test_ext Q p' p _ _ _ _ _ _ ep);
 repeat rewrite es;repeat rewrite er;exact(f i j bi bj).
Qed.
Section Firing.
Context {G P p q d old s r L C a h}
 (S:ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p q d
    (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p d old s r))
 (F:frame G p old s d r L)(cp:derives G(cert(work p s r d)C a h))(N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q) Q).
Lemma at_operators_for (pay:requests_for G p L s r d C a):
 ArithmeticFusedOccurrenceCopyRootedDeadline.operators G grant p L s r d C a.
Proof.
 intros K f Z more tbl start J u p' box' L' s' r' Z' base' lift ep eb eL es er eZ eB.
 subst L'. pose(fr:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more F).
 pose proof(more _ cp)as copy;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,
   (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ f)) in copy.
 pose(M:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ fr copy)).
 pose(fr2:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ lift fr).
 pose(fr':=ArithmeticFusedOccurrenceCopyResidual.reframe J _ old _ _ _ _ p' s' r' ep es er fr2).
 assert(mm:derives J(ArithmeticOccurrenceCopyDescent.models box')).
 { pose proof(lift _ M)as models;rewrite ArithmeticOccurrenceCopyDescent.models_ren in models.
   unfold ArithmeticOccurrenceCopyDescent.models;repeat rewrite eb;exact models. }
 eapply (ArithmeticDevelopedClassifierOperators.operators_for initial);[exact fr'|exact mm|].
 eapply (ArithmeticDevelopedClassifierOperators.charge_demands_for initial);[exact fr'|exact mm| |].
 - apply (operand_ext _ _ _ _ _ _ _ ep es er).
   pose(rel:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
   pose(sr:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ more rel).
   pose(ss:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ lift sr).
   pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
   pose proof(more (ArithmeticUniformSweepProvenance.call base p d old s r) kids)as v1;rewrite ArithmeticLiftedPassEdges.call_ren in v1.
   pose proof(lift _ v1)as v2;rewrite ArithmeticLiftedPassEdges.call_ren in v2.
   eapply operand_here;[exact ss|exact v2|exact fr2].
 - exact(pay K f Z more tbl start J u p' box' _ s' r' Z' base' lift ep eb eq_refl es er eZ eB).
Qed.
Theorem result_tree_for (pay:requests_for G p L s r d C a):derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p(s 1)(r 9)a).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyRootedDeadline.at_firing G grant p q old s d r L C a h);
 [exact (ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S)|exact E|
 exact(ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V)|exact F|exact cp|exact N|exact(at_operators_for pay)].
Qed.
End Firing.
End Questions.
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Definition addressed:=addressed_for ArithmeticFusedSelectedOperandLookup.motive.
Definition requests:=requests_for ArithmeticFusedSelectedOperandLookup.motive.
Section Firing.
Context {G P p q d old s r L C a h}
 (S:ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p q d
    (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V:derives G(ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P) p d old s r))
 (F:frame G p old s d r L)(cp:derives G(cert(work p s r d)C a h))(N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive Q) Q).
Definition at_operators (pay:requests G p L s r d C a):=
 at_operators_for ArithmeticFusedSelectedOperandLookup.motive S V F cp pay.
Definition result_tree (pay:requests G p L s r d C a):=
 result_tree_for ArithmeticFusedSelectedOperandLookup.motive S E V F cp N pay.
Theorem binary_result (pay:requests G p L s r d C a) (product:bool) x y
 (root:derives G(Eq(r 9)(ArithmeticCheckerProgram.binary
     (if product then StructuralCodes.TPi else StructuralCodes.TApp) x y))):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(ArithmeticUniformSweepBetaSource.app s)
   (ArithmeticUniformSweepBetaSource.label s)(s 10)Zero(r 9)a h).
Proof.
 eapply ArithmeticDevelopedClassifierBinary.binary_from_tree;[exact S|exact V|exact F|exact cp|exact N|exact root|exact(result_tree pay)].
Qed.
Theorem unmarked (pay:requests G p L s r d C a)(flat:derives G(Eq h Zero)):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(ArithmeticUniformSweepBetaSource.app s)
   (ArithmeticUniformSweepBetaSource.label s)(s 10)Zero(r 9)a h).
Proof. eapply ArithmeticDevelopedClassifierBinary.unmarked_at_operators;[exact S|exact E|exact V|exact F|exact cp|exact N|exact(at_operators pay)|exact flat]. Qed.
(** The tree includes every descendant. Only the unary return at this
    outer application refers to a literal lambda and its two seed prices. *)
Theorem with_root_prices (pay:requests G p L s r d C a)
 (prices:ArithmeticDevelopedReturnPrices.compares G (ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)
  p d(s 1)(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s)(r 9)a(s 10)):
 derives G(ArithmeticUniformSweepWitness.transition core p(s 1)(ArithmeticUniformSweepBetaSource.app s)
   (ArithmeticUniformSweepBetaSource.label s)(s 10)Zero(r 9)a h).
Proof.
 pose(site:=ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
 pose(kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
 pose(parent:=ArithmeticUniformSweepSite.parent site).
 pose(tables:=ArithmeticLiftedPassInvariant.graphs _ (ArithmeticFusedOccurrenceCopySweep.enrich core) _ _ (ArithmeticUniformSweepSite.enabled site)).
 pose(edge:=ArithmeticDevelopedRegisteredPrices.registered G grant p q d old s r L C a h site E kids F cp N).
 pose(app0:=ArithmeticDevelopedRigidReturn.not_lambda G StructuralCodes.TApp (ArithmeticTreeCodes.pair_term(s 2)(s 3))
        (ArithmeticUniformSweepBetaSource.app s) ltac:(discriminate)(eq_reflexivity _ _)).
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G Q p q d old s r L C a h site kids F cp N (result_tree pay)).
 eapply ArithmeticFusedOccurrenceCopySpineReturn.response;[exact tables|exact edge|exact(and_left _ _ _ parent)|].
 eapply ArithmeticDevelopedNormalReturn.answers;[exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
    exact tables|exact edge|exact parent|exact app0|].
 eapply ArithmeticDevelopedReturnPrices.returns;[exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
    exact(and_left _ _ _ N)|exact prices].
Qed.
End Firing.
End ArithmeticDevelopedClassifierRoot.
Print Assumptions ArithmeticDevelopedClassifierRoot.at_operators.
Print Assumptions ArithmeticDevelopedClassifierRoot.result_tree.
Print Assumptions ArithmeticDevelopedClassifierRoot.binary_result.
Print Assumptions ArithmeticDevelopedClassifierRoot.unmarked.
Print Assumptions ArithmeticDevelopedClassifierRoot.with_root_prices.
