From SubstitutionBinders Require Import Ops.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation mem B M j:=(Projected.member M(Succ B)j).
Definition result W R T dn E j h X g:=And(mem W T(tj dn E(unary TVar j)X))
 (BEx W (And(fact(sh R)(Succ(sh W))Lookup[sh E;sh h;Var 0])
   (mem(sh W)(sh T)(ej(sh dn)(sh E)(sh X)(Var 0)(sh(unary TSort g)))))).
Lemma result_ren W R T dn E j h X g f:rename_formula f(result W R T dn E j h X g)=
 result(rn f W)(rn f R)(rn f T)(rn f dn)(rn f E)(rn f j)(rn f h)(rn f X)(rn f g).
Proof.
 unfold result,BEx. cbn [rename_formula]. rewrite !Complete.member_ren,fact_rename,ArithmeticTypedSourceTreeViews.tj_rename,
  ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename.
 cbn [rename_term map lift_rename]. rewrite !ArithmeticFormulaActions.rename_shift,ArithmeticArgumentPruning.unary_rename. reflexivity.
Qed.
Lemma pack G W R T dn E j h X Y g
 (lookup:derives G(fact R(Succ W)Lookup[E;h;Y]))
 (rows:derives G(And(mem W T(ej dn E X Y(unary TSort g)))(mem W T(tj dn E(unary TVar j)X)))):
 derives G(result W R T dn E j h X g).
Proof.
 apply and_intro;[exact(and_right _ _ _ rows)|]. apply(ex_intro _ _ Y).
 unfold inst. cbn [subst_formula]. rewrite fact_subst. unfold Projected.member. cbn [subst_formula].
 rewrite ArithmeticFiniteSetActions.member_subst. cbn [map subst_term replace_zero].
 unfold ej,unary,atom,ArithmeticTreeCodes.pair_term. cbn [subst_term replace_zero].
 rewrite !ArithmeticEquality.instantiate_shift_term. apply and_intro;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 lookup))|].
 apply and_intro;[exact lookup|exact(and_left _ _ _ rows)].
Qed.
Print Assumptions pack.
