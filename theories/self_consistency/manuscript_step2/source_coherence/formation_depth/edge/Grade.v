(** Select the product grade in the receiving checker from the two
    original numeral rows. Both witnesses fit the smaller syntax budget. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationEdge Require Import ProductEdge.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductGrade ArithmeticMaximumFunctionality
 ArithmeticSourceModelWitnesses ArithmeticNumericEnvelopes ArithmeticPairSquaring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ceil:=ArithmeticTypedSourceProductGrade.ceiling.
Local Abbreviation rr Q R op xs:=(fact R(Succ Q)op xs).
Theorem select G Q R B a b av bv Z (M:derives G(model Q R(Succ Q)))
 (space:derives G(Le(Workspace.price B)Q))
 (na:derives G(rr Q R Natural[a;av]))(nb:derives G(rr Q R Natural[b;bv]))
 (ac:derives G(Le a B))(bc:derives G(Le b B))(ax:derives G(Le av B))(bx:derives G(Le bv B))
 (use:forall J f m v,mv G J f->derives J(Le m(Workspace.price(rn f B)))->
 derives J(Le v(Workspace.price(rn f B)))->derives J(rr(rn f Q)(rn f R)Natural[m;v])->
 derives J(rr(rn f Q)(rn f R)Maximum[Succ(rn f av);rn f bv;v])->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(e:=regs[a;b;av;bv]).
 assert(small:Workspace.small G e B).
 { intros [|[|[|[|i]]]];first[exact ac|exact bc|exact ax|exact bx|destruct i;apply zero]. }
 assert(cap:derives G(Le(ceil a b)(Workspace.price B))).
 { exact(Workspace.pay G (ceil(Var 0)(Var 1)) e B ltac:(vm_compute;lia) small). }
 assert(sc:derives G(Le(Succ av)(Workspace.price B)))by
   exact(Workspace.pay G (Succ(Var 2)) e B ltac:(vm_compute;lia) small).
 pose(vc:=transitive _ _ _ _ bx(ArithmeticTermTowerBounds.increasing 256 G B)).
 assert(g:derives G(ArithmeticTypedSourceProductGrade.grade Q R av bv(ceil a b))).
 { eapply ArithmeticTypedSourceProductGrade.construct;[exact M|exact na|exact nb| | |];
   eapply transitive;[|exact space| |exact space| |exact space].
   - exact(Workspace.pay G (ArithmeticNumericEnvelopes.head_limit(Succ(Var 2))) e B ltac:(vm_compute;lia) small).
   - exact(Workspace.pay G (invoke Maximum[Succ(Var 2);Var 3;Succ(Var 2)]) e B ltac:(vm_compute;lia) small).
   - exact(Workspace.pay G (invoke Maximum[Succ(Var 2);Var 3;Var 3]) e B ltac:(vm_compute;lia) small). }
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact g].
 match goal with |- derives (?F::?C) _ =>
  pose(move:=ArithmeticSourceModelWitnesses.under_block 2 G Q F);
  pose(val:=here C F)
 end.
 pose(N:=and_left _ _ _ (and_right _ _ _ val)).
 pose(X:=and_right _ _ _ (and_right _ _ _ val)).
 pose proof(move _ M)as rm;rewrite model_rename in rm.
 pose proof(move _ cap)as ct;cbn[rename_formula]in ct;unfold Workspace.price in ct;rewrite ArithmeticTermTowerBounds.iterate_rename in ct.
 pose proof(move _ sc)as st;cbn[rename_formula]in st;unfold Workspace.price in st;rewrite ArithmeticTermTowerBounds.iterate_rename in st.
 pose proof(move _ vc)as bt;cbn[rename_formula]in bt;unfold Workspace.price in bt;rewrite ArithmeticTermTowerBounds.iterate_rename in bt.
 eapply(use _ _ (Var 1)(Var 0) move);[exact(transitive _ _ _ _ (and_left _ _ _ val) ct)| |exact N|exact X].
 eapply ArithmeticMaximumFunctionality.least;[eapply ArithmeticMaximumFunctionality.maximum_view;[exact rm|exact X]|exact st|exact bt].
Qed.
Print Assumptions select.
