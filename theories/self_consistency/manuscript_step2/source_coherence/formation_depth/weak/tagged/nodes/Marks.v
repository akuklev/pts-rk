(** Offset on the second tagger output. A lambda retains the two numerical
    ranks in its marks, and follows only its body below the increased cutoff. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticStructuralCallBounds ArithmeticOffsetShiftProgram ArithmeticCallBounds.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptShiftNodes Require Node Edges Space Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Definition children G X K k d op (a b l r:env):Type:=match op with
 |sort_case|product_case=>unit
 |variable_case=>derives G(Edges.edge X K k d(unary TVar(a 4))(unary TVar(b 4)))
 |lambda_case=>derives G(Edges.edge X K(Succ k)d(l 3)(r 3))
 |application_case=>(derives G(Edges.edge X K k d(l 1)(r 1))*derives G(Edges.edge X K k d(l 3)(r 3)))%type
 |conversion_case=>derives G(Edges.edge X K k d(l 1)(r 1)) end.
Lemma zero_row G Q S c i (src:derives G(ArithmeticCheckerFacts.model Q S(Succ Q)))(num:derives G(fact S(Succ Q)Natural[c;i])):
 derives G(fact S(Succ Q)Natural[nc 0;Zero]).
Proof.
 apply ArithmeticNumericConstructors.zero;[exact src|].
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ num))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive].
Qed.
Theorem selected G W H Q F S X K k d op a b ps qs l r
 (M:Edges.table G W Q S X K k d)(ns:Edges.numbers G Q S op a)(rs:Edges.ranks G op a b)
 (num:derives G(fact S(Succ Q)Natural[nc 0;Zero]))(ih:children G X K k d op a b l r)
 (pair:derives G(Endpoint.result W H Q F X K k d op a b ps qs l r)):
 derives G(Edges.edge X K k d(Node.marks op a l)(Node.marks op b r)).
Proof.
 pose(lo:=transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 2(and_left _ _ _(and_left _ _ _ pair)))(Space.original _ W Q)).
 pose(hi:=transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 2(and_left _ _ _(and_left _ _ _(and_right _ _ _ pair))))(Space.target _ W Q)).
 destruct op;cbn [Node.marks TaggedReplay.labels]in lo,hi|-*.
 - exact(Edges.sort G W Q S X K k d (nc 0)(nc 0)Zero M lo num(eq_reflexivity _ _)).
 - exact ih.
 - exact(Edges.sort G W Q S X K k d (nc 0)(nc 0)Zero M lo num(eq_reflexivity _ _)).
 - apply(Edges.join _ _ _ _ _ _ _ _ LamNode _ _ _ _ M lo hi);[|exact ih].
   exact(Edges.grades G W Q S X K k d (a 7)(a 8)(b 7)(b 8)(a 9)(a 10) M
    (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(first_bound G TLam _ _))lo)
    (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(first_bound G TLam _ _))hi)
    (fst ns)(snd ns)(fst rs)(snd rs)).
 - exact(Edges.join _ _ _ _ _ _ _ _ AppNode _ _ _ _ M lo hi(fst ih)(snd ih)).
 - exact ih.
Qed.
Print Assumptions selected.
