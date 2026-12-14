(** Open both Code rows, the forward signed row and its parent ticket at once. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPricedSubjectSite Require Subject Fees.
From ManuscriptPricedSubject Require Result.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptHitCommon Require Edge.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPassCertificateCost Require Composition.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=TypingProgram.ap.
Theorem visit G (e a:RoundLogic.env) l r x Z (row:derives G(Subject.result e a l r x))
 (use:forall J f,moves G J f->forall new key,
 derives J(Composition.ticket(rn f(e 20))(rn f(HitTyping.app_cert a))key)->
 derives J(Edge.rows(rn f(e 6))(rn f(e 7))(rn f(a 0))(rn f(ap(a 7)(a 8)))(rn f x)
               (rn f(ap l r))new key)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Result.read _ _ _ _ _ _ _ _ _ row);intros J f m y first last got.
 eapply(Endpoint.open_answer _ _ _ _ _ _ _ _ got);intros I j mv key price tree.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ first)as p;pose proof(mv _ last)as q;rewrite erases_ren in p,q.
 repeat rewrite ArithmeticEquality.rename_term_comp in p.
 repeat rewrite ArithmeticEquality.rename_term_comp in q.
 repeat rewrite ArithmeticEquality.rename_term_comp in tree.
 rewrite ArithmeticEquality.rename_term_comp in price.
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)(rn j y)key).
 - exact price.
 - exact(and_intro _ _ _ p(and_intro _ _ _ q tree)).
Qed.
Print Assumptions visit.
