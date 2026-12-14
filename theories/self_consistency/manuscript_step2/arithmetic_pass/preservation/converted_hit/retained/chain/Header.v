(** Inspect one actual old abstraction. The body equality names the next
    key in the supplied spine, and the grade is the old caller's grade. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptDeletionWalk Require Rules Abstraction LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptRetainedRoot Require Visit.
From ManuscriptRetainedChain Require Spine Reached.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem inspect G p x w layers kind s Z (site:Reached.site G p x w)
 (root:derives G(Eq(x 0)(Spine.code(S layers)kind s)))
 (use:forall J f,moves G J f->forall a,
  derives J(Eq(Rules.coords intro_lam a 0)(rn f(x 0)))->
  derives J(Eq(a 11)(rn f(x 6)))->
  derives J(Eq(Abstraction.body_row a 0)(Spine.code layers kind(Spine.rest(act f s))))->
  LambdaRule.packet J(act f p)a(act f w)->
  derives J(Request.test State.formula(act f p)(Rules.coords intro_lam a)(act f w))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Visit.inspect G p x w(s 0)(s 1)(s 2)(s 3)(s 4)(Spine.code layers kind(Spine.rest s))Z
  (Reached.fixed site)(Reached.old site)(Reached.typing site)(Reached.service site)(Reached.fits site)root).
 intros J f m a eqs slots packet guard.
 apply(use J f m a(eqs 0 ltac:(lia))(eqs 6 ltac:(lia))).
 - pose proof(slots 5 ltac:(lia))as child;cbn [List.nth]in child;rewrite Spine.code_ren in child;exact child.
 - exact packet.
 - exact guard.
Qed.
Print Assumptions inspect.
