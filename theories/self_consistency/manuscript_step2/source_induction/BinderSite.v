(** Close the syntax registers of product equality with the original clause. *)
From SourceInduction Require Export ProductRule.
From BinderConstruction Require ProductSite RawRows.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Lemma clause_data G Q R v (guards:derives G (product_guards v R Q)):derives G (ProductSite.guards R Q v).
Proof. unfold ProductSite.guards,ArithmeticClauseInvariant.values.
 cbn [ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerProgram.make ArithmeticHornProofs.premises map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst;exact guards. Qed.

Theorem collect_sites : collector 160.
Proof.
 intros G Q R W S v Z sm guards dst fits use. eapply (at_model G (it 160 Q));intros J f T mf _ mid.
 rewrite ArithmeticTermTowerBounds.iterate_rename in mid.
 moved mf sm m. moved mf dst d0. moved mf fits le0.
 pose proof (mf _ guards) as gd;rewrite product_guards_ren in gd.
 eapply (ProductSite.collect J (rn f Q) (rn f R) T (action f v) (fun _=>Zero) (fun _=>Zero) _ m mid (clause_data _ _ _ _ gd)).
 intros K h dd X Y K1 mh site0. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 moved mh mid m1. moved mh d0 dst1. moved mh le0 le1.
 pose proof (ProductSite.copy_site _ _ _ _ _ _ m1 dst1 le1 site0) as done.
 eapply (use _ _ dd X Y K1 (chain _ _ _ _ _ mf mh)).
 unfold action;repeat rewrite <-(rename_term_comp _ h f). exact done.
Qed.
Theorem original_product_equality k (enough:795<=k):builder k original _ shape12.
Proof. exact (product_equality_builder k 160 enough collect_sites). Qed.
Print Assumptions collect_sites.
Print Assumptions original_product_equality.
