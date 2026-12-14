(** Open the actual product node used as reference. Only its measured
    independent peer and the usual comparison window are supplied. *)
From Stdlib Require Import List Lia.
From ManuscriptCompoundWeak Require Site Readback.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptSourceTyping Require ProductLift Faithful.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallArguments ArithmeticEquality
 ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticTypedSourceApplicationRules ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pc:=SubjectTags.product_case.
Local Abbreviation U:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sym:=ArithmeticEquality.symmetry.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.params {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section Node.
Context {G e H q ds C s t S x l a b}
 (node:CaseContext.site G e H q ds C(pi(U s)t)S x l pc a b).

Theorem view p T F m h k n z
 (selected:Readback.measured G e H ds C(pi(U s)t)p T F m h)
 (principal:derives G(row(e 0)(e 1)Tree[q;tj ds C(pi(U s)t)S]))
 (height:derives G(Depth.tree(e 18)(e 19)q k))(window:Readback.window G e H ds n h k z):
 Site.view G e b H s t p F.
Proof.
 pose(key:=sym _ _ _(SelectedNode.root node)).
 destruct(CaseContext.fields node)as [d [ctx [terms _]]].
 pose(A:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ terms).
 pose(B:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ terms).
 refine(Site.Build_view _ _ _ _ _ _ _ _ ds C T m h S k n z(a 3) _ _ _).
 - constructor;[exact selected|eapply two_equal;[exact key|apply eq_reflexivity|exact principal]|
   eapply two_equal;[exact key|apply eq_reflexivity|exact height]|exact window].
 - eapply two_equal;[apply eq_reflexivity| |exact(SelectedNode.children node 0 ltac:(cbn;lia))].
   eapply ArithmeticTypedSourceApplicationRules.tj_equal;[exact d|exact ctx|exact A|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(sym _ _ _(SelectedNode.params node 4 ltac:(cbn;lia)))].
 - eapply two_equal;[apply eq_reflexivity| |exact(SelectedNode.children node 1 ltac:(cbn;lia))].
   eapply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|
    exact(ArithmeticBinaryConstructors.binary_equal G GExtend _ _ _ _ ctx A)|exact B|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(sym _ _ _(SelectedNode.params node 5 ltac:(cbn;lia)))].
Qed.

Theorem ranks W R i j
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(dest:derives G(model W R(Succ W)))
 (room:derives G(Le(e 0)W))(left:derives G(Eq(a 8)i))(right:derives G(Eq(a 9)j)):
 derives G(Site.grades W R b i j).
Proof.
 pose(nums:=ProductLift.numbers _ _ _ _ (SelectedNode.premises node)).
 apply and_intro.
 - eapply two_equal;[exact(sym _ _ _(SelectedNode.params node 4 ltac:(cbn;lia)))|exact left|].
   exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room raw dest(and_left _ _ _ nums)).
 - eapply two_equal;[exact(sym _ _ _(SelectedNode.params node 5 ltac:(cbn;lia)))|exact right|].
   exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room raw dest(and_left _ _ _(and_right _ _ _ nums))).
Qed.
End Node.

Lemma formed G e H ds C t grade p F l g h
 (old:derives G(Faithful.formed(e 0)(e 1)H ds C t grade p F l g))
 (height:derives G(Depth.tree(e 18)(e 19)p h)):
 Readback.measured G e H ds C t p(U grade)F l h.
Proof. constructor;[exact(and_left _ _ _ old)|exact(and_right _ _ _(and_right _ _ _ old))|exact height]. Qed.
Print Assumptions view.
Print Assumptions ranks.
