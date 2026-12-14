(** A common receiving digit for all rebuilt nodes at bounded height.
    b bounds all transformed rule locals; cap bounds their chosen heights. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require GraftBudget MeasuredGraft.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptHeightEquality Require Formation.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBoundedDigits.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation px:=Workspace.price.
Definition limit_height:=ArithmeticTermTowerBounds.height(GraftBudget.limit(Var 0)(Var 1)).
Eval vm_compute in limit_height.
Lemma local G b z cap (bfit:derives G(Le b z))(hfit:derives G(Le cap z)):
 derives G(Le(GraftBudget.limit(px b)cap)(it (limit_height+256)z)).
Proof.
 pose(v:=fun i=>match i with 0=>px b|_=>cap end).
 assert(small:Workspace.small G v(px z)).
 { intros [|i];[exact(ArithmeticTermTowerBounds.monotone 256 _ _ _ bfit)|
   exact(transitive _ _ _ _ hfit(ArithmeticTermTowerBounds.increasing 256 G z))]. }
 pose(cost:=ArithmeticTermTowerBounds.expression_bound (GraftBudget.limit(Var 0)(Var 1)) G v(px z)small).
 unfold limit_height;rewrite ArithmeticTermTowerBounds.iterate_add;exact cost.
Qed.
Theorem at_mark G e q b cap h base
 (frame:derives G(PriorOccurrence.frame e))
 (mark:derives G(ArithmeticBoundedDigits.digitF(e 14)(e 13)(Formation.stop e)q))
 (bfit:derives G(Le b(it base(e 16))))(hfit:derives G(Le cap(it base(e 16))))
 (less:derives G(Le(Succ h)cap))(slots:base+(limit_height+256)<=814*76):
 (derives G(GraftBudget.room(px b)q h)*derives G(Le(Succ h)q))%type.
Proof.
 pose(funds:=Formation.reserve G e q (limit_height+256+base) 76 ltac:(lia) ltac:(lia) frame mark).
 pose(r:=local _ _ _ _ bfit hfit).
 refine(MeasuredGraft.fixed _ _ _ _ _ _ less _).
 - eapply transitive;[exact hfit|];eapply transitive;[|exact funds].
   apply ArithmeticTermTowerBounds.height_monotone;lia.
 - eapply transitive;[exact r|]. rewrite <-ArithmeticTermTowerBounds.iterate_add;exact funds.
Qed.
Print Assumptions local.
Print Assumptions at_mark.
