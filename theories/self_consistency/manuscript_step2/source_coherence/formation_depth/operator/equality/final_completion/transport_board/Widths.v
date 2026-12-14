(** The wide binder slot pays both output carriers of the observed cut. *)
From ManuscriptTransportBoard Require Boards.
From ManuscriptChangedBinders Require Funding.
From ManuscriptMeasuredRebase Require Public.
From ManuscriptMeasuredRoot Require Start.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFormationOperator Require Staged.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Theorem from_allowance G q cap z (space:le G(Planning.allowance q cap)z):
 derives G(And(Le(Start.raw_width q cap)z)(Le(Start.depth_width q cap)z)).
Proof.
 pose(storage:=ArithmeticScopeCarrier.carrier_bound _ _ _ space).
 pose(depth:=transitive _ _ _ _ (Staged.store_floor G(Start.depth_width q cap))storage).
 exact(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(Start.raw_width q cap))depth)depth).
Qed.
Theorem at_slot G z cap (fit:le G cap z):
 let q:=Public.Q(Funding.source z)cap in
 derives G(And(Le(Start.raw_width q cap)(Funding.middle z))(Le(Start.depth_width q cap)(Funding.middle z))).
Proof. apply from_allowance,Funding.boards,fit. Qed.
Print Assumptions at_slot.
