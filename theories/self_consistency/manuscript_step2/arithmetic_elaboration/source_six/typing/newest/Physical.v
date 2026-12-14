(** Keep the very same operand slot when reading the original formation
    and its height. The tags at that slot can then be read independently. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Newest AppView MeasuredRow.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptGeneratedComparison Require PhysicalRead.
From ManuscriptSourceSix Require SignedChildren.
From ManuscriptComparisonNodes Require SelectedNode NodeView TaggedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation newest:=(unary TVar(nc 0)).
Local Abbreviation app:=SubjectTags.application_case.
Definition readout Q O V H q d C y b h:=And(fact O(Succ Q)Tree[q;tj d C y(U b)])(DepthView.below V H q h).
Lemma literal G Q O V H tags d C b f u y p q h (c:=Newest.code d C b f u y(codes[p;q]))
 (raw:derives G(model Q O(Succ Q)))(dim:derives G(Depth.model V H))(tg:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (tree:derives G(fact O(Succ Q)Tree[c;Newest.claim d C f u y]))(parent:derives G(Depth.tree V H c h)):
 derives G(readout Q O V H q d C y b h).
Proof.
 eapply(Newest.at_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw dim tg tree parent).
 intros J g p' q' m shape _ typed _ smaller _.
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in shape;cbn[map]in shape.
 pose(slot:=SignedChildren.field J 1 [p';q'][rn g p;rn g q] ltac:(cbn;lia)eq_refl shape).
 unfold readout;cbn[rename_formula];rewrite fact_rename,DepthView.below_ren;cbn[map];rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ slot(eq_reflexivity _ _)typed)|].
 eapply(PhysicalRead.enter J true _ _ _ _ _ smaller).
 intros I g2 k mv strict Hk;rewrite DepthView.below_ren.
 exact(DepthView.put _ _ _ _ _ k strict
   (two_equal _ _ _ _ _ _ _ _ (mv _ slot)(eq_reflexivity _ _)Hk)).
Qed.
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Definition key (a t:nat->term) b:=Newest.code(a 0)(a 1)b(a 6)(a 7)(a 8)(codes[t 7;t 8]).
Lemma root G e tags c d C s T x l a t b
 (view:CaseContext.site G e tags c d C s T x l app a t)
 (dom:derives G(Eq(a 4)(U b)))(body:derives G(Eq(a 5)newest)):derives G(Eq(key a t b)c).
Proof.
 eapply ArithmeticEquality.transitivity;[|exact(SelectedNode.raw_root view)].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[|apply eq_reflexivity].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   repeat first[apply eq_reflexivity|exact(symmetry _ _ _ dom)|exact(symmetry _ _ _ body)|apply ArithmeticCallCongruence.pair_equal].
Qed.
Local Arguments root {G e tags c d C s T x l a t b}.
Theorem at_node G e tags c d C s T x l a t b h
 (view:CaseContext.site G e tags c d C s T x l app a t)
 (dom:derives G(Eq(a 4)(U b)))(body:derives G(Eq(a 5)newest))
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(dim:derives G(Depth.model(e 18)(e 19)))
 (tg:derives G(SubjectTags.model(Storage.ceiling(e 0))tags))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d C s T]))(parent:derives G(Depth.tree(e 18)(e 19)c h)):
 derives G(readout(e 0)(e 1)(e 18)(e 19)(t 8)d C T b h).
Proof.
 pose(physical:=root view dom body).
 pose(full:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ physical)(symmetry _ _ _ (SelectedNode.original_judgment view))tree).
 pose(ht:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ physical)(eq_reflexivity _ _)parent).
 pose(P:=literal G(e 0)(e 1)(e 18)(e 19)tags(a 0)(a 1)b(a 6)(a 7)(a 8)(t 7)(t 8)h raw dim tg full ht).
 destruct(CaseContext.fields view)as [dd [cc [_ yy]]].
 apply and_intro;[|exact(and_right _ _ _ P)].
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _
   dd cc yy(eq_reflexivity _ _))(and_left _ _ _ P)).
Qed.
Print Assumptions at_node.

Theorem formation G e tags c d C s T x l a t b
 (view:CaseContext.site G e tags c d C s T x l app a t)
 (dom:derives G(Eq(a 4)(U b)))(body:derives G(Eq(a 5)newest))
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(dim:derives G(Depth.model(e 18)(e 19)))
 (tg:derives G(SubjectTags.model(Storage.ceiling(e 0))tags))(room:derives G(Le(Workspace.price(e 0))(e 18)))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d C s T])):
 derives G(MeasuredRow.pack(e 0)(e 1)(e 18)(e 19)(tj d C T(U b))c).
Proof.
 pose(id:=root view dom body).
 pose(full:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ id)(symmetry _ _ _ (SelectedNode.original_judgment view))tree).
 pose(packed:=Newest.formation G(e 0)(e 1)(e 18)(e 19)tags(a 0)(a 1)b(a 6)(a 7)(a 8)(codes[t 7;t 8])
   raw dim tg room full).
 destruct(CaseContext.fields view)as [dd [cc [_ yy]]].
 pose(JE:=ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dd cc yy(eq_reflexivity G(U b))).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ packed);intros J f p h m tr ht cap.
 rewrite MeasuredRow.ren.
 eapply(MeasuredRow.put _ _ _ _ _ _ _ p h);[|exact ht|].
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(m _ JE)tr).
 - eapply ArithmeticOrderDeductions.right_equality;[exact(m _ id)|exact cap].
Qed.
Print Assumptions formation.
