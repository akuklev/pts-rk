(** Check which observer can occupy the compact input of the actual argument
    pricing rule at the peak that funds the classifier induction. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticExponentLaws
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer
 ArithmeticSourceModelWitnesses ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationProductRanks
 ArithmeticDevelopedClassifierStageInduction ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceBetaCommonRoom ArithmeticSourceApplicationObservations ArithmeticFusedContractedPriceOrigins.
Module ReviewObserverBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation ceiling := ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation bounds := ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Opaque iterate.
Local Ltac numeral := apply Nat.leb_le;vm_compute;reflexivity.

Theorem single_observer G peak K (stage:derives G (radius peak K)) (compact:derives G (bounds K (ceiling peak))) :
 derives G Bot.
Proof.
 pose (top:=iterate 1150 peak).
 eapply imp_elim;[exact (ArithmeticDiscreteOrder.successor_impossible G top)|].
 eapply transitive;[exact (ArithmeticExponentLaws.lower G top)|].
 eapply transitive with (iterate 3413 peak).
 - change (derives G (Le (iterate 1151 peak) (iterate 3413 peak)));apply height_monotone;numeral.
 - eapply transitive;[exact (and_left _ _ _ stage)|exact (and_left _ _ _ compact)].
Qed.

Theorem at_stage G e mid rem peak extra K pass raw Q N F T R budget ctrl
 (account:ArithmeticDevelopedClassifierStageInduction.account G e mid rem peak extra K pass raw)
 (pricing:ArithmeticFusedPathDeclarationProductRanks.resources G Q K N F T R budget peak ctrl) :
 derives G Bot.
Proof.
 exact (single_observer G peak K (ArithmeticDevelopedClassifierStageInduction.reserve account)
    (ArithmeticFusedPathDeclarationProductRanks.ksize pricing)).
Qed.

Definition working_observer G peak K goal := forall J f I, ArithmeticSourceModelWitnesses.extends G J f ->
    derives J (conditions I) -> derives J (funded (rn f peak) I) ->
    derives J (bounds I (ceiling (rn f peak))) -> derives J (ArithmeticTypedSourceTransfer.includes I (rm f K)) ->
    derives J (rename_formula f goal).

Theorem allocate_working_observer G peak K goal (stage:derives G (radius peak K)) (mk:derives G (conditions K))
 (use:working_observer G peak K goal) : derives G goal.
Proof.
 eapply (ArithmeticDevelopedCompactPackage.allocate G peak goal);intros J f I more model small cash.
 pose (room:=height_monotone 1106 1150 ltac:(numeral) J (rn f peak)).
 assert (window:derives J (bounds I (ceiling (rn f peak)))).
 { apply and_intro;eapply transitive;[exact (and_left _ _ _ small)|exact room|exact (and_right _ _ _ small)|exact room]. }
 apply (use J f I more model cash window).
 pose proof (more _ mk) as large;rewrite conditions_rename in large.
 pose proof (more _ stage) as full;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in full.
 pose (fits:=height_monotone 1106 3413 ltac:(numeral) J (rn f peak)).
 apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ model)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ large)|]].
 apply and_intro;eapply transitive;[exact (and_left _ _ _ small)|eapply transitive;[exact fits|exact (and_left _ _ _ full)]|
       exact (and_right _ _ _ small)|eapply transitive;[exact fits|exact (and_right _ _ _ full)]].
Qed.
Local Lemma room : 384 + 3413 <= 16384.
Proof. numeral. Qed.

Theorem beta_observer G e a b c r d i j w p wa wc wt wx v q l h u z goal
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i j w p wa wc wt wx v q l h u z)
 (use:working_observer G v (ArithmeticSourceLocations.at_model b) goal):derives G goal.
Proof.
 pose (bill:=ArithmeticFusedContractedPriceOrigins.beta 3413 room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (resources:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 exact (allocate_working_observer _ _ _ _ (and_right _ _ _ bill)
    (ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ resources) use).
Qed.

Theorem application_observer G b e mid stop r d h C p w s mode v q j l u z goal
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j l u z)
 (use:working_observer G v (ArithmeticSourceLocations.at_model stop) goal):derives G goal.
Proof.
 pose (bill:=ArithmeticFusedContractedPriceOrigins.application 3413 room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (resources:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 exact (allocate_working_observer _ _ _ _ (and_right _ _ _ bill) (and_left _ _ _ (and_right _ _ _ resources)) use).
Qed.
End ReviewObserverBudget.
Print Assumptions ReviewObserverBudget.single_observer.
Print Assumptions ReviewObserverBudget.at_stage.
Print Assumptions ReviewObserverBudget.allocate_working_observer.
Print Assumptions ReviewObserverBudget.beta_observer.
Print Assumptions ReviewObserverBudget.application_observer.
