(** Follow the original body's application-free grammar through the actual
    captured lambda path and both projections of every product. The
    grammar may have been allocated before the current checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax
 ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicSortedPathInvariant ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSortedEdge ArithmeticFusedSymbolicSortedSite
 ArithmeticFusedSymbolicPathPrices ArithmeticParallelPassObservation ArithmeticFusedSymbolicSortedVariable ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSourceTreePaths.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation grammar:=ArithmeticBinderSkeletonGrammar.model.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Definition marked W X t:=And(Le t W)(member X t).
Lemma marked_ren W X t f:rename_formula f(marked W X t)=marked(rn f W)(rn f X)(rn f t).
Proof. unfold marked;cbn[rename_formula];rewrite ArithmeticFiniteSetActions.member_rename;reflexivity. Qed.
Lemma marked_bounded W X t:bounded(marked W X t).
Proof. apply bounded_and;[apply bounded_le|apply ArithmeticBoundedDigits.digit_bounded]. Qed.
Definition children k W X a b:=match k with PiNode|LamNode=>And(marked W X a)(marked W X b)|AppNode=>Bot end.
Lemma child G W X t k a b (m:derives G(grammar W X))(p:derives G(marked W X t))(sh:derives G(Eq t(binary(tag k)a b))):
 derives G(children k W X a b).
Proof.
 pose(bound:=left_equality _ _ _ _ sh(and_left _ _ _ p)).
 pose(left:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (first_bound G(tag k)a b))bound).
 pose(right:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (second_bound G(tag k)a b))bound).
 pose(ch:=ArithmeticBinderSkeletonGrammar.classify G W X k a b m left right(ArithmeticBinderSkeletonSyntax.member_eq _ _ _ _ sh(and_right _ _ _ p))).
 destruct k;[| |exact ch];apply and_intro;[apply and_intro;[exact left|exact(and_left _ _ _ ch)]|apply and_intro;[exact right|exact(and_right _ _ _ ch)]|
 apply and_intro;[exact left|exact(and_left _ _ _ ch)]|apply and_intro;[exact right|exact(and_right _ _ _ ch)]].
Qed.

Definition full_input:=marked(Var 18)(Var 19)(Var 5).
Definition product_input:=marked(Var 13)(Var 14)(Var 5).
Definition env (W X:term) (i:nat):=match i with 0=>W|_=>X end.
Lemma full_value env0 D s:val 18 full_input env0(ArithmeticFusedSymbolicPathPrices.slots D s)=marked(env0 0)(env0 1)(s 4).
Proof. unfold val,full_input,marked;cbn[subst_formula];rewrite ArithmeticFiniteSetActions.member_subst;reflexivity. Qed.
Lemma product_value env0 s:val 13 product_input env0 s=marked(env0 0)(env0 1)(s 5).
Proof. unfold val,product_input,marked;cbn[subst_formula];rewrite ArithmeticFiniteSetActions.member_subst;reflexivity. Qed.
Theorem retained G Q p q root D0 s D W X (m:derives G(grammar W X))(base:derives G(marked W X(root 4)))
 (hist:derives G(ArithmeticFusedSymbolicSiteGraph.path Q p q(ArithmeticFusedSymbolicSiteGraph.vertex root D0)s D)):derives G(marked W X(s 4)).
Proof.
 pose proof(full_value(env W X)D s)as eq0;cbn[env]in eq0;rewrite <-eq0.
 eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D full_input(env W X));[apply marked_bounded|rewrite full_value;exact base|exact hist|].
 intros J f u E a v more old next prev;rewrite full_value in prev|-*.
 exact(and_right _ _ _ (child J(rn f W)(rn f X)(u 4)LamNode a(v 4)ltac:(lift more m ArithmeticBinderSkeletonGrammar.model_rename)prev
 (and_left _ _ _ (and_right _ _ _ next)))).
Qed.
Theorem projected G Q Z p root s W X (m:derives G(grammar W X))(base:derives G(marked W X(root 5)))
 (site:derives G(ArithmeticFusedSymbolicSortedSite.state Q Z p root))(hist:derives G(ArithmeticFusedSymbolicSortedGraph.path Q Z p(ArithmeticFusedSymbolicSortedGraph.vertex root)s)):
 derives G(marked W X(s 5)).
Proof.
 pose proof(product_value(env W X)s)as eq0;cbn[env]in eq0;rewrite <-eq0.
 eapply(ArithmeticFusedSymbolicSortedPathInvariant.travel G Q Z p root s product_input(env W X));[apply marked_bounded|exact site|rewrite product_value;exact base|exact hist|].
 intros J f cod u v a b more old new edge prev;rewrite product_value in prev|-*.
 pose(md:=ltac:(lift more m ArithmeticBinderSkeletonGrammar.model_rename):derives J(grammar(rn f W)(rn f X))).
 pose(side:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge))).
 destruct cod;[exact(and_right _ _ _ (child J _ _ (u 5)PiNode a(v 5)md prev(and_left _ _ _ side)))|
 exact(and_left _ _ _ (child J _ _ (u 5)PiNode(v 5)a md prev(and_left _ _ _ side)))].
Qed.
Theorem no_projected_application G Q Z p root W X (m:derives G(grammar W X))(base:derives G(marked W X(root 5)))
 (site:derives G(ArithmeticFusedSymbolicSortedSite.state Q Z p root)):
 ArithmeticFusedSymbolicSortedVariable.application G Q Z p(ArithmeticFusedSymbolicSortedGraph.vertex root).
Proof.
 intros J f s a b more state0 hist shape;rewrite ArithmeticFusedSymbolicSortedGraph.vertex_ren in hist.
 pose(md:=ltac:(lift more m ArithmeticBinderSkeletonGrammar.model_rename):derives J(grammar(rn f W)(rn f X))).
 pose(pr:=projected J(rename_parameters f Q)(rename_parameters f Z)(rr f p)(rr f root)s(rn f W)(rn f X)md ltac:(lift more base marked_ren)
 ltac:(lift more site ArithmeticFusedSymbolicSortedSite.state_ren)hist).
 apply false_elim;exact(child J _ _ (s 5)AppNode a b md pr shape).
Qed.
End ArithmeticFusedSourceTreePaths.
Print Assumptions ArithmeticFusedSourceTreePaths.retained.
Print Assumptions ArithmeticFusedSourceTreePaths.no_projected_application.
