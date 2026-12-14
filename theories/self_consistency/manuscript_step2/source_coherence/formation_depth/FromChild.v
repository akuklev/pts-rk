(** Actual unary original sites, starting in the incoming original table.
    The written child alone supplies both its register bounds and its
    physical height. No old height-table row is an input. *)
From Stdlib Require Import List.
From ManuscriptFormationDepth Require Import SymbolicRules Symbolic.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import CostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition inputs (s:SymbolicRules.step) (a:env):=match s with
 |SymbolicRules.extend=>get[a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7;a 7]
 |SymbolicRules.sort=>get[a 0;a 1;a 2;Zero;a 4;a 5;Zero;a 7;a 7] end.
Lemma fields G W R s a (rows:facts G W R(guards s a))(p:derives G(fact R(Succ W)Tree[a 7;premise s a])):
 Workspace.small G(inputs s a)W.
Proof.
 destruct s;cbn[guards facts]in rows.
 - destruct rows as [length [context [scope [grade [next _]]]]].
   intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];
    first[exact(Workspace.field _ _ _ _ _ 0 length)|exact(Workspace.field _ _ _ _ _ 1 context)|
      exact(Workspace.field _ _ _ _ _ 1 length)|exact(Workspace.field _ _ _ _ _ 0 next)|
      exact(Workspace.field _ _ _ _ _ 1 scope)|exact(Workspace.field _ _ _ _ _ 0 grade)|
      exact(Workspace.field _ _ _ _ _ 1 grade)|exact(Workspace.field _ _ _ _ _ 0 p)|destruct i;apply zero].
 - destruct rows as [length [context [index _]]].
   intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];
    first[apply zero|exact(Workspace.field _ _ _ _ _ 0 length)|exact(Workspace.field _ _ _ _ _ 1 context)|
      exact(Workspace.field _ _ _ _ _ 1 length)|exact(Workspace.field _ _ _ _ _ 0 index)|
      exact(Workspace.field _ _ _ _ _ 1 index)|exact(Workspace.field _ _ _ _ _ 0 p)|destruct i;apply zero].
Qed.
Theorem from_child G W R Q S V H s a
 (source:derives G(model W R(Succ W)))(dest:derives G(model Q S(Succ Q)))(height:derives G(Depth.model V H))
 (raw_room:derives G(Le(Workspace.price W)Q))(depth_room:derives G(Le(Workspace.price(Workspace.price W))V))
 (rows:facts G W R(guards s a))(p:derives G(fact R(Succ W)Tree[a 7;premise s a])):
 derives G(And(fact S(Succ Q)Tree[root s a;subject s a])(Depth.tree V H(root s a)(Succ(a 7)))).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W Q R S op xs
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)raw_room)source dest).
 pose(h:=Original.from_tree _ _ _ _ _ _ _ source height
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (Workspace.price W))depth_room)p).
 pose(b:=fields _ _ _ _ _ rows p).
 assert(cs:forall qs,facts G W R qs->facts G Q S qs).
 { induction qs as [|[op xs]qs ih];intros v;[exact tt|exact(copy op xs(fst v),ih(snd v))]. }
 destruct s.
 - exact(Symbolic.construct G Q S V H W SymbolicRules.extend (inputs SymbolicRules.extend a) dest height b raw_room depth_room (cs _ rows)(copy _ _ p)h).
 - exact(Symbolic.construct G Q S V H W SymbolicRules.sort (inputs SymbolicRules.sort a) dest height b raw_room depth_room (cs _ rows)(copy _ _ p)h).
Qed.
Theorem sponsored G j r p rest:
 derives G(Le(Succ p)(pair_term j(pair_term r(codes(p::rest))))).
Proof.
 eapply transitive;[apply ArithmeticPairDeductions.left_bound|].
 eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Print Assumptions from_child.
Print Assumptions sponsored.
