(** Reprice a physical observation by running the original sweep at its
    source footprint. The observed table need not have that footprint. *)
From SubstitutionBinders Require Import Ops.

From PTSrk.SelfConsistency Require Import ArithmeticParallelPassBudget ArithmeticParallelPassExistence
 ArithmeticParallelPassInduction ArithmeticParallelPassModels ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassFunctionality ArithmeticParallelPassObservation ArithmeticParallelPassData
 ArithmeticParallelPassBounds ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticFactTransport ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation share := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.

(** The continuation gets the original scope of this very x, in the actual
    reexecution model, and an EA bound for depth plus x. *)
Theorem observed G w V R p n u x Z (source : derives G (model V R (Succ V)))
 (scope : derives G (fact R (Succ V) Scope [n;u]))
 (cost : derives G (Le (Add n u) w)) (physical : derives G (frame p))
 (observation : derives G (obs p n u x))
 (use : forall J f H S, ArithmeticSourceModelWitnesses.extends G J f ->
   derives J (model H S (Succ H)) -> derives J (fact S (Succ H) Scope [rn f n;rn f x]) ->
   derives J (Le (Add (rn f n) (rn f x)) (it 26 (rn f w))) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G w). intros K g q m _ ready.
 pose proof (m _ source) as sm. rewrite model_rename in sm.
 pose proof (m _ scope) as sc. rewrite fact_rename in sc.
 pose proof (m _ cost) as bound. cbn [rename_formula rename_term] in bound.
 pose (src := ArithmeticParallelPassExistence.scoped _ _ _ _ _ _ _ sm ready bound sc).
 pose (run := ArithmeticParallelPassInduction.total _ _ _ _ _ ready bound src).
 eapply (ArithmeticParallelPassData.open_result _ _ _ _ _ _ run).
 intros J h y more data. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (j := fun i => h (g i)). pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof (more _ ready) as rd. rewrite ArithmeticParallelPassBounds.ready_rename in rd.
 pose proof (both _ physical) as pm. rewrite ArithmeticParallelPassObservation.frame_rename in pm.
 pose proof (both _ observation) as ob. rewrite ArithmeticParallelPassObservation.obs_rename in ob.
 pose proof (more _ bound) as b. cbn [rename_formula rename_term] in b.
 pose (actual := and_left _ _ _ (and_right _ _ _ data)).
 pose (generated := ArithmeticTypedSourceParallelContractum.shared_model _ _ _ rd).
 assert (same : derives J (Eq y (rn j x))).
 { eapply (ArithmeticParallelPassFunctionality.observed _ _ _ _ _ _ _ generated pm); [apply or_right;exact actual|].
   rewrite !rename_term_comp. exact ob. }
 pose (outscope := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose (height := ArithmeticParallelPassBudget.sweep_price J _ _ y
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) b)
   (and_left _ _ _ data)).
 eapply (use J j _ _ both).
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd))).
 - eapply ArithmeticFactTransport.transport; [|exact outscope].
   split; [rewrite rename_term_comp;apply eq_reflexivity|split; [exact same|exact tt]].
 - rewrite !rename_term_comp in height. eapply left_equality; [|exact height].
   apply ArithmeticEquality.addition; [apply eq_reflexivity|exact same].
Qed.
Print Assumptions observed.
