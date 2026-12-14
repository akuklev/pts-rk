(** The project's exact cut sentence implies its unrestricted trace sentence
    in EA extended by totality of that very domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticCutCheckerTrace
 ArithmeticCheckerArithmetization ArithmeticDoubleTowerDomain ArithmeticDomainDeductions
 ArithmeticDomainSyntax ArithmeticLogicalDeductions ArithmeticScopedRenaming ArithmeticFormulaScopes
 ArithmeticOrderDeductions ArithmeticPredicateAbsoluteness ElementaryArithmeticSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.
Local Abbreviation D:=ArithmeticDoubleTowerDomain.domain.
Definition total_domain:=All(domain_at D 0).
Lemma shift_total:shift_formula total_domain=total_domain.
Proof.
 unfold shift_formula,total_domain;cbn[rename_formula];rewrite at_rename;reflexivity.
Qed.
Lemma belongs G i(h:derives G total_domain):derives G(domain_at D i).
Proof. pose proof(all_elim _ _ (Var i) h)as x;rewrite at_inst in x;exact x. Qed.
Theorem remove_cut (step2:derives [] ArithmeticCutCheckerTrace.consistency):
 derives [total_domain] C.
Proof.
 rewrite ArithmeticCutCheckerTrace.consistency_shape in step2.
 apply all_intro,all_intro;cbn[map];rewrite !shift_total.
 pose(g:=[total_domain]).
 pose(total:=here [] total_domain).
 pose(p:=fresh_all _ _ (ArithmeticOrderDeductions.closed g _ step2)).
 cbn[g map]in p;rewrite shift_total in p.
 pose(second:=fresh_all _ _ (imp_elim _ _ _ p (belongs _ 0 total))).
 cbn[map]in second;rewrite shift_total in second.
 pose(none:=imp_elim _ _ _ second (belongs _ 0 total)).
 apply imp_intro;eapply imp_elim;[apply under;exact none|].
 eapply forward;[apply ArithmeticCutCheckerTrace.matrix_equivalence;apply under;apply belongs;exact total|apply here].
Qed.
Print Assumptions remove_cut.

(** The manuscript's stronger bounded-soundness premise feeds the same
    public sentence. Its rejection only requires the input code in D. *)
Definition witnessed_soundness:=All(Imp(domain_at D 0)(Not BottomPredicate)).
Theorem from_witnessed_soundness (bs:derives [] witnessed_soundness):
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof.
 rewrite ArithmeticCutCheckerTrace.consistency_shape;apply all_intro,imp_intro.
 pose(rejection:=imp_elim _ _ _ (under [] (domain_at D 0) _ (fresh_all [] _ bs))(here [] (domain_at D 0))).
 pose proof(renaming _ _ S rejection)as rr.
 pose proof(renaming _ _ S (here [] (domain_at D 0)))as gp;rewrite at_rename in gp.
 apply all_intro,imp_intro,imp_intro.
 eapply imp_elim;[apply under,under;exact rr|].
 eapply imp_elim;[eapply ArithmeticCutCheckerTrace.restricted_trace;[apply under,here|apply under,under;exact gp]|apply here].
Qed.
Print Assumptions from_witnessed_soundness.
