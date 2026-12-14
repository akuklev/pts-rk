(** Native induction constructs an EA deduction for each finite spine
    of symbolic abstraction headers, at any reachable deletion cutoff. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptDeletionWalk Require Rules.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedChain Require Spine Reached Point Node Header.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem build layers kind:Node.level layers kind.
Proof.
 induction layers as [|n ih];intros G p x w s d h site prices eq.
 - exact(Point.leaf _ _ _ _ _ _ kind s site prices eq).
 - eapply(Header.inspect G p x w n kind s _ site eq);intros J f m a key grade child data reached.
   rewrite Step.selected_ren.
   pose(there:=Reached.move _ _ _ _ _ _ m site).
   pose(cost:=Point.prices_at _ _ _ _ _ _ _ (Step.move _ _ _ _ _ _ _ _ m prices)key).
   apply(Point.grade_at J(act f p)(Rules.coords TypingProgram.intro_lam a)(act f x)(act f w)(rn f d)(rn f h)grade).
   exact(Node.from_packet J(act f p)a(act f w)(Spine.rest(act f s))(rn f d)(rn f h)n kind ih
     (Reached.ambient there)(Reached.old there)data reached cost child).
Qed.
Print Assumptions build.
