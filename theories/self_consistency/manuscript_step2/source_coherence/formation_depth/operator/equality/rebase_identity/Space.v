(** Width of the small raw checker used for both syntax fields at any crossing. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From BinderConstruction Require Index Recover.
From PTSrk.SelfConsistency Require Import ArithmeticPolynomialShiftSyntax ArithmeticNaturalHeadRecovery
 ArithmeticTermTowerBounds ArithmeticScopeConstructors ArithmeticRawSubstitutionModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation height := ArithmeticTermTowerBounds.height.
Definition field_height := height (ArithmeticPolynomialShiftSyntax.capacity (Var 0)(Var 1)).
Definition index_height := height (invoke Natural[Var 0;Var 1]).
Definition scope_height := height (invoke Scope[Var 0;unary TVar(Var 1)]).
Definition levels := Nat.max field_height (Nat.max index_height scope_height).
Definition middle z := it levels z.
Definition target_levels := height (ArithmeticRawSubstitutionModelSyntax.target (Var 0)).
Definition price z := it (target_levels + levels) z.
Lemma price_levels : target_levels + levels = 188.
Proof. reflexivity. Qed.
Lemma fits : levels + target_levels <= 256.
Proof. vm_compute;lia. Qed.
Lemma cost G t a z (h:height t <= levels)(bounds:Workspace.small G a z):
 derives G(Le (subst_term a t)(middle z)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound,bounds|
 apply ArithmeticTermTowerBounds.height_monotone,h]. Qed.
Lemma substitution G z:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target(middle z))(price z)).
Proof.
 pose(a:=fun _ : nat => middle z).
 pose(p:=ArithmeticTermTowerBounds.expression_bound (ArithmeticRawSubstitutionModelSyntax.target(Var 0)) G a (middle z) (fun _=>reflexive _ _)).
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in p.
 eapply transitive;[exact p|].
 unfold middle,price. rewrite ArithmeticTermTowerBounds.iterate_add. apply reflexive.
Qed.
Print Assumptions substitution.
