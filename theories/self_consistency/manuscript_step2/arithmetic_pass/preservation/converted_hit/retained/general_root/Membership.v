(** The local source variable is at zero and the fixed membership bound
    is at ambient register 33, one place later in the traversal formula. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedWalk Require Access.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition predicate := Domain.good(Var 34)(Var 0).
Lemma literal p c:Access.good predicate p c=Domain.good(p 33)c.
Proof. unfold Access.good,ArithmeticFusedSymbolicVectorClock.value,predicate;rewrite Domain.good_sub;reflexivity. Qed.
Theorem laws : Access.laws predicate.
Proof.
 constructor.
 - apply Domain.small.
 - intros G p a;rewrite !literal;apply Domain.lambda_child.
 - intros G p a;rewrite literal;apply Domain.no_app.
 - intros G p a;rewrite literal;apply Domain.no_conv.
Qed.
Print Assumptions laws.
