(** The classifier is the result of the original raw cut. One physical proof
    key then carries the paired judgment and the rewrite of the old body key. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptOperandWalk Require WalkGoal.
From ManuscriptOperandWeakening Require Result.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachPrincipal Require RootTest.
From ManuscriptReachDeletion Require Contract.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition classifier (p a:env) T:=And (Layout.cut p(a 16)(a 6)T)
 (Contract.written p(RootTest.layout a Zero T)).
Definition result (p a:env):=BEx(p 20)(classifier(mapped shift_term p)(mapped shift_term a)(Var 0)).
Lemma classifier_ren p a T f:rename_formula f(classifier p a T)=classifier(act f p)(act f a)(rn f T).
Proof.
 unfold classifier,Layout.cut;cbn [rename_formula];rewrite fact_rename,Contract.written_ren;reflexivity.
Qed.
Lemma result_ren p a f:rename_formula f(result p a)=result(act f p)(act f a).
Proof.
 unfold result,BEx;cbn[rename_formula];rewrite classifier_ren.
 unfold classifier,Contract.written,Contract.proof,RootTest.layout,Layout.data,Layout.cut,mapped;
 cbn [nth lift_rename rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity.
Qed.
Lemma written_sub p a T f : subst_formula f(Contract.written p(RootTest.layout a Zero T))=
 Contract.written(mapped(subst_term f)p)(RootTest.layout(mapped(subst_term f)a)Zero(subst_term f T)).
Proof.
 unfold Contract.written,BEx,Contract.proof,Rewrite.row;cbn [subst_formula];
 rewrite WalkGoal.pair_sub,fact_subst;cbn [map];unfold mapped,RootTest.layout,Layout.data;
 cbn [nth subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity.
Qed.
Lemma put G p a hb T (fits:derives G(Le T(p 20)))
 (cut:derives G(Layout.cut p(a 16)(a 6)T))
 (row:derives G(Contract.written p(RootTest.layout a hb T))):derives G(result p a).
Proof.
 apply(ex_intro _ _ T);unfold inst;cbn[subst_formula];unfold classifier,Layout.cut;
 cbn[subst_formula];rewrite fact_subst,written_sub;cbn[map subst_term].
 unfold Contract.written,Contract.proof,RootTest.layout,Layout.data,mapped;cbn[nth].
 rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fits(and_intro _ _ _ cut row)).
Qed.
