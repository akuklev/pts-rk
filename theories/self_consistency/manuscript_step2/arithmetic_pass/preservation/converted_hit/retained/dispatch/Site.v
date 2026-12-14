(** The negative alternative identifies the same generated key in the
    paired body, its strict source bound, and the domain test. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPricedDiagnostic Require Rows.
From ManuscriptPricedReturn Require Judgment.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedDispatch Require Split Residual.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition test k:=Domain.good k k.
Lemma action x s:subst_formula s(test x)=test(subst_term s x).
Proof. apply Domain.good_sub. Qed.
Definition residual:=Residual.result test.
Definition result:=Split.result test.
Lemma result_ren e a t f:rename_formula f(result e a t)=result(act f e)(act f a)(act f t).
Proof. apply Split.result_ren. Qed.
Lemma small e a t:bounded(result e a t).
Proof. apply bounded_or;[apply Judgment.small|apply Residual.small,Domain.small]. Qed.
Theorem read G U n D E F u marks j op Z (known:derives G(residual U n D E F u marks j op))
 (use:forall J f,TypingViews.moves G J f->forall v,
 Rows.view J(Rows.params(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op))v->
 derives J(Not(Domain.good(v 8)(v 8)))->derives J(rename_formula f Z)):derives G Z.
Proof. exact(Residual.read test action _ _ _ _ _ _ _ _ _ _ _ known use). Qed.
Print Assumptions small.
Print Assumptions read.
