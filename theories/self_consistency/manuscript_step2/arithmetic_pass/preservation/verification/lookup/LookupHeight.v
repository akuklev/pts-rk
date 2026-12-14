From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTermTowerBounds
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition charges := (ArithmeticTermTowerBounds.height (ArithmeticScopeCarrier.scope_limit (Var 0)),
  ArithmeticTermTowerBounds.height (ArithmeticShiftEnvelopes.limit (Var 0)),
  ArithmeticTermTowerBounds.height (ArithmeticSubstitutionTransportCarrier.limit (Var 0))).
Example heights : charges = (54,33,74). Proof. vm_compute; reflexivity. Qed.
Definition budget b v := let z0 := it 54 v in let z1 := it 33 z0 in let z2 := it 256 z1 in
 And (Le (ArithmeticScopeCarrier.scope_limit b) z0)
 (And (Le (ArithmeticShiftEnvelopes.limit z0) z1)
 (And (Le (ArithmeticSubstitutionTransportCarrier.limit z1) z2) (Le z2 (it 343 v)))).
Lemma local_budget G b v (B:derives G(Le b v)):derives G(budget b v).
Proof.
 unfold budget; apply and_intro.
 - pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit (Var 0)) G (fun _=>b) v (fun _=>B)) as p.
   rewrite ArithmeticScopeCarrier.scope_limit_subst in p; exact p.
 - apply and_intro.
   + pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticShiftEnvelopes.limit (Var 0)) G
       (fun _=>it 54 v) (it 54 v) (fun _=>reflexive _ _)) as p.
     rewrite ArithmeticShiftEnvelopes.limit_subst in p; exact p.
   + apply and_intro.
     * set (z:=it 33 (it 54 v)).
       pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticSubstitutionTransportCarrier.limit (Var 0)) G
         (fun _=>z) z (fun _=>reflexive _ _)) as p.
       rewrite ArithmeticSubstitutionTransportCarrier.limit_subst in p.
       eapply transitive; [exact p|apply ArithmeticTermTowerBounds.height_monotone; vm_compute; lia].
     * rewrite <- !ArithmeticTermTowerBounds.iterate_add; apply reflexive.
Qed.
Theorem uniform : derives [] (All (All (Imp (Le (Var 1) (Var 0)) (budget (Var 1) (Var 0))))).
Proof. do 2 apply all_intro; apply imp_intro,local_budget,here. Qed.
Print Assumptions uniform.
