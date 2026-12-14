(** The ordinary syntax predecessor supplies a booked argument read and the
    answers at its recorded label. A monitored predecessor additionally
    supplies the source query issued for that label. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticScopeViews
 ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceLocations
 ArithmeticRankedRedexProgram ArithmeticUniformSweep ArithmeticUniformSweepSite ArithmeticUniformSweepInduction
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticDevelopedBookedChart ArithmeticDevelopedCompactPackage ArithmeticDevelopedPhysicalOperandJoint
 ArithmeticDevelopedMonitoredSweep ArithmeticDevelopedSweepPredecessor ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedHistoryMonitor
 ArithmeticDevelopedEarlierOperand ArithmeticDevelopedEnclosingCutoffLift ArithmeticDevelopedEarlierCalleeRead ArithmeticDevelopedOperandClock
 ArithmeticDevelopedHistoryClock ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedClassifierWindow ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticLiftedPassCases
 ArithmeticLiftedPassProgram ArithmeticFusedSelectedFiringSource.
Module ArithmeticDevelopedRegisteredArgumentSite.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rm := rename_parameters. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fixed := ArithmeticUniformSweepInduction.fixed. Local Abbreviation family := ArithmeticUniformSweepInduction.pass.
Local Abbreviation app := (binary TApp). Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation op := ArithmeticRankedRedexProgram.Application. Local Abbreviation booked := ArithmeticDevelopedBookedChart.booked.
Local Abbreviation live := ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation valid := ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation grid := ArithmeticLiftedPassStorage.fields. Local Abbreviation scoped := ArithmeticUniformSweepInduction.scope.
Local Abbreviation step := ArithmeticLiftedPassCases.observations. Local Abbreviation beta := ArithmeticLiftedPassProgram.Beta.
Local Abbreviation win := ArithmeticProjectedSweepWindow.paid. Local Abbreviation start := ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation finish := ArithmeticProjectedSweepWindow.end_value. Local Abbreviation ready := ArithmeticParallelPassBounds.ready.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded. Local Abbreviation runs := ArithmeticParallelPassBounds.runs.
Local Abbreviation need := ArithmeticDevelopedPhysicalQueryMotive.request. Local Abbreviation keep := ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation norm := ArithmeticFusedSelectedFiringSource.normalizes.
Local Opaque iterate.

Theorem ordinary G A Pol e old s out (v b:nat->term) tape mid len peak pass K goal
 (p:=fixed e)(q:=family e)(d:=e 4)(n:=v 0)(base:=ArithmeticFusedOccurrenceCopyPolicy.observed A Pol)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:ArithmeticUniformSweepSite.site G base p q d (op old) s out)
 (prefix:derives G (ArithmeticDevelopedSweepPredecessor.prefix base e (app (s 2) (s 3))))
 (own:derives G (valid (grid p)))(other:derives G (valid b))(recorded:derives G (step b beta v))
 (depth:derives G (Eq n (s 1)))(place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (label:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4)))(physical:derives G (ArithmeticParallelPassObservation.obs q n (v 2) (v 8)))
 (window:win G tape mid (Succ len) peak)(tables:derives G (ready (finish peak) pass))(time:derives G (Le d len))
 (size:derives G (Le (Add n (v 2)) (start mid)))(past:derives G (ArithmeticDevelopedHistoryClock.line base p (runs (finish peak)) (pass 4) d))
 (mk:derives G (conditions K))(money:derives G (funded peak K))
 (use:forall J f g flag, mv G J f ->
   derives J (booked (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 8)) (rn f (v 10)) g flag) ->
   derives J (live A (rr f p) (rn f n) (rn f (v 8)) (rn f (v 10))) ->
   derives J (norm (rm f K) (rn f n) (rn f (v 8))) ->
   derives J (ArithmeticFusedOccurrenceCopyMotive.answers A (rr f p) (rn f n) (rn f (v 2)) (rn f (v 4))
     (rn f (v 8)) (rn f (v 10))) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 pose (next:=ArithmeticDevelopedClassifierWindow.child mid (ArithmeticSourceLocations.seed mid)
      (ArithmeticSourceLocations.raw mid) (ArithmeticSourceLocations.normal mid) (ArithmeticSourceLocations.worker mid) (ArithmeticSourceLocations.entry mid)).
 assert (window1:win G tape next len peak).
 { apply ArithmeticDevelopedClassifierWindow.predecessor;[exact window|].
   eapply transitive;[exact (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ window)|apply increasing]. }
 pose (sup:=ArithmeticUniformSweepSite.supplied0 outer).
 pose (syntax:=and_left _ _ _ (and_left _ _ _ sup)).
 pose (scope0:=and_left _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3)
      (s 1) (s 2) (s 3) syntax (ArithmeticUniformSweepSite.source_scoped outer))).
 assert (inner:derives G (scoped p n (app (v 1) (v 2)))).
 { eapply ArithmeticFactTransport.transport;[|exact scope0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 pose (sr:=and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) n (v 1) (v 2) syntax inner)).
 assert (raw:ArithmeticProjectedRawInput.scoped G n (v 2)) by (exists (p 1),(p 3);exact (syntax,sr)).
 assert (size1:derives G (Le (Add n (v 8)) (start next))) by
   exact (ArithmeticDevelopedEarlierCalleeRead.sweep_size G (finish peak) pass q n (v 2) (v 8) (start mid)
     tables (and_left _ _ _ (and_right _ _ _ sup)) (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window) size raw physical).
 eapply (ArithmeticDevelopedEarlierOperand.at_grandchild G A Pol e old s out v b _ aligned outer prefix depth place label physical
    own other (and_left _ _ _ (and_right _ _ _ recorded))).
 intros J f g h flag more sc done0.
 pose proof (more _ (ArithmeticUniformSweepSite.enabled outer)) as permit;rewrite ArithmeticUniformSweepSite.allowed_ren in permit.
 pose (paid:=ArithmeticDevelopedPhysicalOperandJoint.post_chart J A Pol (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 2)) (rn f (v 4)) g h _ _ _
   ltac:(lift more sup ArithmeticUniformSweepSite.supplied_ren) permit (ArithmeticLiftedPassInvariant.graphs _ _ _ _ permit) sc done0).
 apply (use J f g flag more (and_left _ _ _ paid) (and_right _ _ _ paid)).
 - pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold finish in tb;rewrite iterate_rename in tb.
   pose proof (more _ past) as prior;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in prior;
     unfold finish in prior;rewrite iterate_rename in prior.
   pose proof (more _ size1) as bound;cbn [rename_formula rename_term] in bound;unfold start in bound;rewrite iterate_rename in bound.
   assert (yscope:ArithmeticProjectedRawInput.scoped J (rn f n) (rn f (v 8))) by
     (exists (rn f (p 1)),(rn f (p 3));split;[lift more syntax ArithmeticCheckerFacts.model_rename|exact sc]).
   exact (ArithmeticDevelopedOperandClock.booked_read J (rm f K) A Pol (rr f p) (rr f q) _ (ArithmeticSourceLocations.moved f next)
     (rn f len) (rn f peak) (ArithmeticParallelPassBounds.acted f pass) _ _ _ _ _ _
     (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window1) tb (more _ time) yscope bound
     (and_left _ _ _ paid) (and_right _ _ _ paid) prior ltac:(lift more mk conditions_rename) ltac:(lift more money ArithmeticDevelopedCompactPackage.funded_ren)).
 - eapply ArithmeticFusedOccurrenceCopyMotive.extract_edge;do 2 eapply and_left;do 2 eapply and_right;exact done0.
Qed.

Theorem at_child G A Pol X Z P w K0 Y addr D dep k arg e old s out (v b:nat->term) tape mid len peak pass K goal
 (p:=fixed e)(q:=family e)(d:=e 4)(n:=v 0)(base:=ArithmeticFusedOccurrenceCopyPolicy.observed A Pol)
 (M:=ArithmeticDevelopedPhysicalQueryMotive.monitor base X Z P w K0 Y addr D dep k arg)
 (aligned:ArithmeticUniformSweep.aligned e)(outer:ArithmeticUniformSweepSite.site G base p q d (op old) s out)
 (prefix:derives G (ArithmeticDevelopedSweepPredecessor.prefix M e (app (s 2) (s 3))))
 (own:derives G (valid (grid p)))(other:derives G (valid b))(recorded:derives G (step b beta v))
 (depth:derives G (Eq n (s 1)))(place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (label:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4)))(physical:derives G (ArithmeticParallelPassObservation.obs q n (v 2) (v 8)))
 (window:win G tape mid (Succ len) peak)(tables:derives G (ready (finish peak) pass))(time:derives G (Le d len))
 (size:derives G (Le (Add n (v 2)) (start mid)))(past:derives G (ArithmeticDevelopedHistoryClock.line M p (runs (finish peak)) (pass 4) d))
 (mk:derives G (conditions K))(money:derives G (funded peak K))
 (use:forall J f g flag, mv G J f ->
   derives J (booked (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 8)) (rn f (v 10)) g flag) ->
   derives J (live A (rr f p) (rn f n) (rn f (v 8)) (rn f (v 10))) ->
   derives J (norm (rm f K) (rn f n) (rn f (v 8))) ->
   derives J (rename_formula f (need X Z P w K0 Y addr D dep k arg p n (v 2) (v 4) (v 8) (v 10))) ->
   derives J (rename_formula f (keep p n (v 2) (v 4) (v 8) (v 10))) -> derives J (rename_formula f goal)) :
 derives G goal.
Proof.
 pose (base_prefix:=ArithmeticDevelopedMonitoredSweep.forget_prefix G e _ prefix).
 pose (base_past:=ArithmeticDevelopedHistoryMonitor.preceding G p _ _ d past).
 pose (request:=ArithmeticDevelopedEnclosingCutoffLift.at_right_query G A Pol X Z P w K0 Y addr D dep k arg e old s out v b
       aligned outer prefix own other recorded depth place label physical).
 eapply (ordinary G A Pol e old s out v b tape mid len peak pass K _ aligned outer base_prefix own other recorded
   depth place label physical window tables time size base_past mk money).
 intros J f g flag more booked0 live0 norm0 answered.
 exact (use J f g flag more booked0 live0 norm0 (more _ (and_left _ _ _ request)) (more _ (and_right _ _ _ request))).
Qed.
End ArithmeticDevelopedRegisteredArgumentSite.
Print Assumptions ArithmeticDevelopedRegisteredArgumentSite.at_child.
Print Assumptions ArithmeticDevelopedRegisteredArgumentSite.ordinary.
