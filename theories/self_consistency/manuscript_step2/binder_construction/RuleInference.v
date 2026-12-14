(** Closed EA deduction for the guard-only interface used by source sites. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require Geometry Sites SourceTree Induction.
From OriginalCutAllocation Require AtRoot.
From TreePilot Require Complete Steps.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Opaque Sites.booked.
Definition cost := (601+Sites.levels)%nat.
Lemma table G Q : derives G(Le (ArithmeticFiniteSetActions.capacity (Succ(Induction.output_width(Sites.booked Q))))
 (iterate cost Q)).
Proof. unfold cost;rewrite iterate_add;eapply transitive;[apply Induction.table_price|apply monotone,Sites.price]. Qed.
Definition inference q Q R v := Imp (And(model Q R (Succ Q))(And(Geometry.depths R Q v)(Sites.trees q R Q v)))
 (And(Le (ArithmeticFiniteSetActions.capacity (Succ(Induction.output_width(Sites.booked Q))))(iterate cost Q))
    (SourceTree.result q v (Sites.booked Q))).
Theorem deduction G q Q R v : derives G(inference q Q R v).
Proof. apply imp_intro,and_intro;[apply table|].
 eapply Sites.construct;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Qed.
Theorem bounded_inference q Q R v : bounded(inference q Q R v).
Proof. unfold inference,Geometry.depths,Geometry.roots,Geometry.all_rows,Sites.trees,SourceTree.result,
 AtRoot.returned,Complete.witness,Steps.has;cbn [map fst snd formulas].
 repeat first [apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded|
   apply bounded_imp|apply bounded_and|apply bounded_ex|apply bounded_le|apply bounded_eq].
Qed.
Theorem closed q : derives [] (Nat.iter 24 All (inference q (Var 22)(Var 23)Var)).
Proof. cbn [Nat.iter];do 24 apply all_intro;apply deduction. Qed.
Eval vm_compute in cost.
Print Assumptions table.
Print Assumptions bounded_inference.
Print Assumptions closed.
