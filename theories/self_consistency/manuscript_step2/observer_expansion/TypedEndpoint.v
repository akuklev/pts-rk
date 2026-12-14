(** Arbitrary typed beta expansion with an internally constructed destination observer. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverExpansion Require TypedBank Redex Rows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Definition base W V A:=pair_term W (pair_term V A).
Definition width W V A:=TypedBank.width V (base W V A).
Definition output W R V a E A b u q:=BEx (ArithmeticFiniteSetActions.capacity (Succ (width W V A)))
 (And (ObservationProgram.model (sh (width W V A)) (sh R) (Succ (sh W)) (Var 0))
 (Redex.expanded (sh (width W V A)) (Var 0) (sh a) (sh E) (sh A) (sh b) (sh u) (sh q))).
Theorem construct G W R V H a E A b u y q d
 (raw:derives G (model W R (Succ W))) (incoming:derives G (ObservationProgram.model V R (Succ W) H))
 (C:derives G (fact R (Succ W) Substitute [Zero;u;b;y])) (O:derives G (observes V H a E y q d)) (Q:derives G (fact H (Succ V) Scope [q])):
 derives G (output W R V a E A b u q).
Proof.
 pose (B:=base W V A).
 assert (wfit:derives G (Le W B)) by (apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound).
 assert (vfit:derives G (Le V B)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 assert (ann:derives G (Le A B)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 assert (inc:derives G (Le V (width W V A))).
 { eapply transitive;[exact (TypedBank.fits_pool _ _ _ vfit)|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|
 eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply (TypedBank.room _ V B),reflexive]]]. }
 unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ObservationProgram.build_table G (width W V A) R (Succ W))].
 apply and_intro;[apply here|].
 match goal with |-derives (?mat::_) _=>pose (mv:=Rows.under_block 1 G (ArithmeticFiniteSetActions.capacity (Succ (width W V A))) mat) end.
 eapply (TypedBank.from_contractum _ (sh W) (sh R) (sh V) (sh H) _ _ (sh B) _ _ _ _ _ (sh y) _ (sh d)).
 - TypedBank.lift_fact mv raw.
 - TypedBank.lift_fact mv incoming.
 - apply here.
 - exact (mv _ wfit).
 - exact (mv _ vfit).
 - exact (mv _ ann).
 - unfold width,sh;rewrite TypedBank.width_ren;apply reflexive.
 - TypedBank.lift_fact mv C.
 - TypedBank.lift_fact mv O.
 - eapply Rows.copy;[exact (mv _ inc)|TypedBank.lift_fact mv incoming|apply here|TypedBank.lift_fact mv Q].
Qed.
Definition sentence:=let W:=Var 11 in let R:=Var 10 in let V:=Var 9 in let H:=Var 8 in
 let a:=Var 7 in let E:=Var 6 in let A:=Var 5 in let b:=Var 4 in let u:=Var 3 in
 let y:=Var 2 in let q:=Var 1 in let d:=Var 0 in Nat.iter 12 All
 (Imp (model W R (Succ W)) (Imp (ObservationProgram.model V R (Succ W) H)
 (Imp (fact R (Succ W) Substitute [Zero;u;b;y]) (Imp (observes V H a E y q d)
 (Imp (fact H (Succ V) Scope [q]) (output W R V a E A b u q)))))).
Theorem universal:derives [] sentence.
Proof. do 12 apply all_intro;do 5 apply imp_intro;eapply construct;
 first [apply here|apply under,here|do 2 apply under;apply here|do 3 apply under;apply here|do 4 apply under;apply here].
Qed.
Print Assumptions construct.
Print Assumptions universal.
