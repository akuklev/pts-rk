(** A one-way inclusion suffices to transport the literal consistency sentence
    to another downward-closed guard. Every matrix quantifier is relativized. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticDomainSyntax ArithmeticDomainDeductions ArithmeticLogicalDeductions
  ArithmeticPredicateAbsoluteness ArithmeticCheckerArithmetization
  ArithmeticDoubleTowerDomain ArithmeticCutCheckerTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.
Local Abbreviation D := ArithmeticDoubleTowerDomain.domain.

Theorem restrict_checker_cut (E : formula)
    (downward : forall G i j, derives G
      (Imp (domain_at E i) (Imp (Le (Var j) (Var i)) (domain_at E j))))
    (included : derives [] (All (Imp (domain_at E 0) (domain_at D 0))))
    (step2 : derives [] ArithmeticCutCheckerTrace.consistency) :
    derives [] (relativize E C).
Proof.
  rewrite ArithmeticCutCheckerTrace.consistency_shape in step2.
  pose proof (fresh_all [] _ step2) as outer.
  pose proof (fresh_all [] _ included) as include_zero.
  pose proof (imp_elim _ _ _ (under [] _ _ include_zero) (here [] (domain_at E 0))) as dp.
  pose proof (imp_elim _ _ _ (under [] _ _ outer) dp) as inner.
  pose proof (fresh_all _ _ inner) as both.
  cbn [map] in both; unfold shift_formula in both; rewrite at_rename in both.
  apply all_intro, imp_intro, all_intro, imp_intro; cbn [map].
  unfold shift_formula; rewrite at_rename.
  pose (g := [domain_at E 0; domain_at E 1]).
  assert (ew : derives g (domain_at E 0)) by apply here.
  assert (ep : derives g (domain_at E 1)) by (apply under, here).
  assert (dw : derives g (domain_at D 0)) by
    (eapply imp_elim; [apply under, under; exact include_zero|exact ew]).
  pose proof (renaming _ _ S dp) as dp1; cbn [map] in dp1; rewrite !at_rename in dp1.
  pose proof (under _ (domain_at E 0) _ dp1) as dp2.
  apply imp_intro; eapply imp_elim.
  - apply under; eapply imp_elim; [apply under; exact both|exact dw].
  - eapply forward; [apply ArithmeticCutCheckerTrace.matrix_equivalence; apply under; eassumption|].
    eapply backward; [|apply here]. apply under.
    eapply (ArithmeticPredicateAbsoluteness.bounded_absolute E downward A 2 A_scope g).
    intros [|[|i]] bound; [exact ew|exact ep|lia].
Qed.
Print Assumptions restrict_checker_cut.
