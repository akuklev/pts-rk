(** The registered readback budget also pays for observing the body of
    the physical lambda, using the same bound as its parent occurrence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticHereditaryNormalSetup ArithmeticDevelopedSignedNormal ArithmeticDevelopedComponentChecker.
Module ArithmeticDevelopedBodyBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation room:=ArithmeticDevelopedComponentChecker.price. Local Abbreviation price:=ArithmeticDevelopedSignedNormal.price.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation ht:=ArithmeticTermTowerBounds.height.
Local Abbreviation sc:=ArithmeticScopePolynomialRecovery.capacity. Local Abbreviation fl:=ArithmeticRawNormalRecoverySyntax.limit.
Local Abbreviation query n t:=(invoke Scope[Succ n;t]).
Lemma heights:ht(sc(query(Var 0)(Var 1)))<=552 /\ ht(fl(query(Var 0)(Var 1)))<=552.
Proof. vm_compute;split;lia. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem at_body G M w n t (nw:derives G(Le n w))(tw:derives G(Le t w))(paid:derives G(room M w)):
 derives G(price M(Succ n)t).
Proof.
 pose(sigma:=fun k=>match k with 0=>n|_=>t end).
 assert(fit:forall k,derives G(Le(sigma k)w))by(intros [|k];assumption).
 pose proof(ArithmeticTermTowerBounds.expression_bound(sc(query(Var 0)(Var 1)))G sigma w fit)as left.
 pose proof(ArithmeticTermTowerBounds.expression_bound(fl(query(Var 0)(Var 1)))G sigma w fit)as right.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in left.
 rewrite ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst in right.
 apply and_intro;[eapply transitive;[exact left|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,heights|exact(and_left _ _ _ paid)]]|
 eapply transitive;[exact right|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,heights|exact(and_right _ _ _ paid)]]].
Qed.
Theorem at_lambda G M w n F A t(nw:derives G(Le n w))(bound:derives G(Le F w))(fired:derives G(Eq F(binary TLam A t)))(paid:derives G(room M w)):
 derives G(price M(Succ n)t).
Proof.
 eapply at_body;[exact nw| |exact paid].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply left_equality;[exact fired|exact bound]].
Qed.
End ArithmeticDevelopedBodyBudget.
Print Assumptions ArithmeticDevelopedBodyBudget.at_lambda.
