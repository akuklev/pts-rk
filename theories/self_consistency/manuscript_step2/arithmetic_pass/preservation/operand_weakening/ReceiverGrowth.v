(** The existing funded signed-shift interface strictly increases typing
    width. This is a bound on that interface and its successive calls. *)
From ManuscriptErasureShift Require Import Resources.
From ManuscriptArithmeticPass Require Workspace.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem strict G a (F:derives G(funded a)):derives G(Le(Succ(a 0))(a 10)).
Proof.
 pose(M:=base _ _ F).
 eapply transitive;[apply ArithmeticPairSquaring.lower|].
 eapply transitive;[apply ArithmeticTermTowerBounds.increasing|].
 eapply transitive;[exact(shift_ctor_room _ _ M)|].
 eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(six_room _ _ M)].
Qed.
Print Assumptions strict.
