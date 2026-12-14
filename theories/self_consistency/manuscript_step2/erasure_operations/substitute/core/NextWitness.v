(** Bounded package for the new raw/six tables and erased operand. Its
    original Shift row names the very same operand as the new Code row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticLocalAssignments ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require Import RawWrites CarryState.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition fields z F n k w u (a:nat->term):=
 And(shifted(a 0)(a 1)w(a 3))(state z F(Succ n)(Succ k)u(a 3)(a 0)(a 1)(a 2)).
Definition matrix:=fields(window(Var 4)(Var 5)(Var 6)(Var 7)(Var 8))(Var 9)(Var 10)(Var 11)(Var 12)(Var 13)Var.
Definition args z F n k w u:=[top z;maximum z;radix z;physical z;base z;F;n;k;w;u].
Definition packet L z F n k w u:=locals 4 L matrix(args z F n k w u)(fun _=>Zero).
Lemma at_matrix a z F n k w u :
 RoundLogic.call matrix(front 4 a++args z F n k w u)(fun _=>Zero)=fields z F n k w u a.
Proof. unfold matrix,RoundLogic.call,fields,shifted,original;cbn [subst_formula];rewrite fact_subst,state_sub;destruct z;reflexivity. Qed.
Lemma packet_ren L z F n k w u f:rename_formula f(packet L z F n k w u)=
 packet(rn f L)(map_window(rn f)z)(rn f F)(rn f n)(rn f k)(rn f w)(rn f u).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma put G L z F n k w u a (B:forall j,j<4->derives G(Le(a j)L)) (d:derives G(fields z F n k w u a)):
 derives G(packet L z F n k w u).
Proof. eapply RoundLogic.introduce;[exact B|rewrite at_matrix;exact d]. Qed.
Lemma take G L z F n k w u Z (d:derives G(packet L z F n k w u))
 (use:forall J f a,moves G J f->(forall j,j<4->derives J(Le(a j)(rn f L)))->
 derives J(fields(map_window(rn f)z)(rn f F)(rn f n)(rn f k)(rn f w)(rn f u)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ d);intros J f m a B row.
 change(derives J(RoundLogic.call matrix(front 4 a++args(map_window(rn f)z)(rn f F)(rn f n)(rn f k)(rn f w)(rn f u))(fun _=>Zero)))in row.
 apply(use _ _ _ m B);rewrite <-at_matrix;exact row. Qed.
Print Assumptions put.
