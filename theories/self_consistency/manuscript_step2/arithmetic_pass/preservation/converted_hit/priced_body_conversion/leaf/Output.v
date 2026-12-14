(** The family cut and the paired proof share a receiver. The height is
    attached to the proof key present in both typing and label rows. *)
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPricedBodyConversion Require Same Cost.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPassCertificateCost Require Double.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).

Definition use G (a:env) d h h0 Z := forall J f,TypingViews.moves G J f->forall U P H L Y q,
 Receiver.worlds J U P H L->
 derives J(Same.cut U P(rn f(a 11))(rn f(a 8))Y)->
 derives J(Cost.bound(Ledger.height(rn f d)(rn f h))(rn f h0)q)->
 derives J(CertificateLabels.paired U L U H(rn f(a 0))(rn f(a 1))(rn f(a 2))
   q(rn f(a 13))(rn f(a 14))Y(rn f(a 9)))->derives J(rename_formula f Z).

Lemma move G J f a d h h0 Z (m:TypingViews.moves G J f)(go:use G a d h h0 Z):
 use J(act f a)(rn f d)(rn f h)(rn f h0)(rename_formula f Z).
Proof.
 intros I g mv U P H L Y q bank cut cost pair.
 unfold mapped in cut,pair;rewrite !ArithmeticEquality.rename_term_comp in cut.
 rewrite !ArithmeticEquality.rename_term_comp in cost.
 rewrite !ArithmeticEquality.rename_term_comp in pair.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) U P H L Y q bank cut cost pair).
Qed.
Print Assumptions move.
