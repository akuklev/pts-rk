(** Install the prescribed key directly in both physical body rows. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPrincipalLambda Require Body.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Lemma replace G e c B i j p k (eqn:derives G(Eq p k))(body:derives G(Body.stored e c B i j p)):
 derives G(Body.stored e c B i j k).
Proof.
 pose(F:=Body.stored(mapped(rn S)e)(rn S c)(rn S B)(rn S i)(rn S j)(Var 0)).
 pose proof(eq_subst G p k F)as move. unfold F,inst in move;rewrite !Body.stored_sub in move.
 unfold Body.stored,mapped in move;rewrite !ArithmeticEquality.instantiate_shift_term in move;exact(move eqn body).
Qed.
Print Assumptions replace.
