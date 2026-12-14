(** Project the two literal rows of a shifted original source constructor.
    The binder increment is read from the original Shift clause. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodeView ArithmeticCallArguments ArithmeticCallSyntax
 ArithmeticShiftConstructors ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition shift W R k t u:=fact R(Succ W)Shift[k;t;u].
Lemma ren W R k t u f:rename_formula f(shift W R k t u)=shift(rn f W)(rn f R)(rn f k)(rn f t)(rn f u).
Proof. apply fact_rename. Qed.
Theorem split G q W R k s t u Z (raw:derives G(model W R(Succ W)))
 (edge:derives G(shift W R k(binary(tag q)s t)u))
 (use:forall J f x y,mv G J f -> derives J(Eq(rn f u)(binary(tag q)x y))->
   derives J(shift(rn f W)(rn f R)(rn f k)(rn f s)x)->
   derives J(shift(rn f W)(rn f R)(next q(rn f k))(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(view:=ArithmeticShiftNodeView.node_view _ q _ _ _ _ _ _ raw edge).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 apply(use _ _ (Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G W _));
 first[exact(and_left _ _ _(here _ _))|exact(and_left _ _ _(and_right _ _ _(here _ _)))|exact(and_right _ _ _(and_right _ _ _(here _ _)))].
Qed.
Theorem named G q W R k s t x y (raw:derives G(model W R(Succ W)))
 (edge:derives G(shift W R k(binary(tag q)s t)(binary(tag q)x y))):
 derives G(And(shift W R k s x)(shift W R(next q k)t y)).
Proof.
 eapply split;[exact raw|exact edge|]. intros J f v w m node left right.
 rewrite binary_rename in node. cbn[rename_formula];rewrite !ren,next_rename.
 pose(back:=symmetry _ _ _ node).
 apply and_intro.
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)
     (binary_first _ _ _ _ _ _ back)left).
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)
     (binary_second _ _ _ _ _ _ back)right).
Qed.
Lemma address G k x y B W (ck:derives G(Le k B))(cx:derives G(Le x B))(cy:derives G(Le y B))
 (room:derives G(Le(Workspace.price B)W)):derives G(Le(invoke Shift[k;x;y])W).
Proof.
 pose(a:=fun i=>nth i[k;x;y]Zero).
 assert(small:Workspace.small G a B)by(intros [|[|[|i]]];first[exact ck|exact cx|exact cy|destruct i;apply zero]).
 pose proof(Workspace.pay G(invoke Shift[Var 0;Var 1;Var 2])a B ltac:(vm_compute;lia)small)as v.
 rewrite ArithmeticCallSyntax.invoke_subst in v;exact(transitive _ _ _ _ v room).
Qed.
Print Assumptions named.
