(** Substitution for a newest-variable codomain at an original application.
    The family and result formations may both end in conversions. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptSourceSix Require VariableSelection TaggerFunction.
From ManuscriptComparisonCases Require Comparison CaseContext PairLevel LeafSelected.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptNewestApplication Require SelectedCut.
From ManuscriptFormationHeight Require Depth.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticNumericConstructors ArithmeticSubstitutionVariableValues
 ArithmeticTypedSourceApplicationRules ArithmeticCallArguments ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation var:=(unary TVar).
Local Abbreviation U:=(unary TSort).
Local Abbreviation app:=SubjectTags.application_case.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Section Site.
Context {G e tags c d C s T x l a t}
 (view:CaseContext.site G e tags c d C s T x l app a t).
Variables D E ac bc A B cp cq i j r W R:term.
Let v:=ApplicationBridge.registers a t D E ac bc A B cp cq i j r.
Let Q:=e 0. Let O:=e 1.
Theorem at_full q ay X hy gy h k z M N
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)(t 8)h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (chosen:derives G(Faithful.formed Q O tags d C T ay q X hy gy))
 (body:derives G(Eq(a 5)(var(nc 0))))
 (scope_model:derives G(model M N(Succ M)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Workspace.price M)W))(scope:derives G(row M N Scope[a 2;t 11]))
 (qw:derives G(Le Q W))(family_full:derives G(Eq B(var(nc 0)))):derives G(ApplicationWrite.cut W R v X).
Proof.
 pose(raw:=Resources.original _ _ (and_left _ _ _ md)).
 pose(fields:=ApplicationPair.inspect _ _ _ _(SelectedNode.premises view)).
 pose(old:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fields)))).
 pose(copied:=ArithmeticModelCarrier.original_fact G Q W O R _ _ qw raw dst old).
 pose(literal:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)(eq_reflexivity _ _)body(eq_reflexivity _ _)copied).
 assert(zero_ix:derives G(row W R Natural[nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact dst|].
   eapply transitive;[|exact room];exact(Workspace.pay G (invoke Natural[Zero;Zero])(fun _=>M)M ltac:(vm_compute;lia)(fun _=>reflexive G M)). }
 pose(value:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ dst zero_ix literal).
 destruct(CaseContext.fields view)as [dc [cc [_ result]]].
 pose(subject:=ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ value)result).
 pose(arg:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)
 (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dc cc subject(eq_reflexivity _ _))(SelectedNode.children view 1 ltac:(cbn;lia))).
 pose(depth:=two_equal _ _ _ _ _ _ _ _ dc(eq_reflexivity _ _)(CaseContext.number _ _ _ _ _(SelectedNode.premises view))).
 pose(compare:=Comparison.from_trees G e tags h k z(t 8)q d C T(a 4)(U ay)(t 11)(t 12)X hy(a 2)md span paid digit hp hq arg
 (and_left _ _ _ chosen)depth(SelectedNode.tag_rows view 1 _ eq_refl)(and_left _ _ _(and_right _ _ _(and_right _ _ _ chosen)))).
 pose(written:=SelectedCut.selected G M N W R(a 2)(t 11)scope_model dst room scope).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ family_full)|exact(and_left _ _ _ compare)|exact written].
Qed.
Theorem selected p ax m fa ft q ay X hy gy h k z M N
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)(t 8)h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (family:CaseContext.site G e tags p(a 3)(binary GExtend(a 1)(a 4))(a 5)(U ax)B m SubjectTags.variable_case fa ft)
 (chosen:derives G(Faithful.formed Q O tags d C T ay q X hy gy))
 (body:derives G(Eq(a 5)(var(nc 0))))
 (scope_model:derives G(model M N(Succ M)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Workspace.price M)W))(scope:derives G(row M N Scope[a 2;t 11]))
 (qw:derives G(Le Q W)):derives G(ApplicationWrite.cut W R v X).
Proof.
 pose(full:=LeafSelected.data G e tags p(a 3)(binary GExtend(a 1)(a 4))(a 5)(U ax)B m true fa ft family).
 pose(family_full:=ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ full)
   (ArithmeticEquality.transitivity _ _ _ _ (fst(snd(snd(CaseContext.fields family)))) body)).
 exact(at_full q ay X hy gy h k z M N md span paid digit hp hq chosen body scope_model dst room scope qw family_full).
Qed.
Theorem from_formation p ax m fg q ay X hy gy h k z M N
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)(t 8)h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (family:derives G(Faithful.formed Q O tags(a 3)(binary GExtend(a 1)(a 4))(a 5)ax p B m fg))
 (chosen:derives G(Faithful.formed Q O tags d C T ay q X hy gy))
 (body:derives G(Eq(a 5)(var(nc 0))))
 (scope_model:derives G(model M N(Succ M)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(Workspace.price M)W))(scope:derives G(row M N Scope[a 2;t 11]))
 (qw:derives G(Le Q W)):derives G(ApplicationWrite.cut W R v X).
Proof.
 pose(raw:=Resources.original _ _ (and_left _ _ _ md)).
 pose(tags_model:=and_left _ _ _(and_right _ _ _ md)).
 pose(orig:=and_left _ _ _ family).
 pose(tree:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
   (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)body(eq_reflexivity _ _))orig).
 pose(canonical:=VariableSelection.from_tree _ _ _ _ _ _ _ _ _ raw tags_model tree).
 pose(wires:=TaggerFunction.unique _ _ _ _ _ _ _ _ tags_model
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ family)))(and_left _ _ _ canonical)).
 exact(at_full q ay X hy gy h k z M N md span paid digit hp hq chosen body scope_model dst room scope qw (and_left _ _ _ wires)).
Qed.
End Site.
Print Assumptions selected.
Print Assumptions from_formation.
