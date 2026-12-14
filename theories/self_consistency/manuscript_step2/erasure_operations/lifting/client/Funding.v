(** Pay the donor callback's additional numeric guard once over the two input
    widths. This proof also applies if the substitution frame has a larger digit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticNaturalTotality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require Frame.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptErasureLifting Require Rebase.
From ManuscriptErasureLiftingClient Require Import Provider.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem guard G e z (V:derives G(Le(e 1)z))(W:derives G(Le(e 3)z)):
 derives G(Le(Rebase.ceiling(bound e))(ArithmeticTermTowerBounds.iterate 32 z)).
Proof.
 pose(a:=fun i=>nth i[e 1;e 3]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(Rebase.ceiling(Add(Var 0)(Var 1))) G a z
 ltac:(intros [|[|j]];first[exact V|exact W|destruct j;apply zero]))as h.
 unfold Rebase.ceiling,Storage.exponent in h;cbn[subst_term]in h;rewrite ArithmeticNaturalTotality.ambient_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem funded G e z (f:derives G(ManuscriptErasureSubstitute.Frame.frame e))(v:derives G(Le(e 1)z))(w:derives G(Le(e 3)z))
 (digit:derives G(Le(ArithmeticTermTowerBounds.iterate 32 z)(e 6))):derives G(subst_formula e(resources Var)).
Proof. rewrite res_sub;exact(and_intro _ _ _ f(transitive _ _ _ _(guard G e z v w)digit)). Qed.
Print Assumptions funded.
