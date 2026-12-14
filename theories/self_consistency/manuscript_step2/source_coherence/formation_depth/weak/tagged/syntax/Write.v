(** Install the full-tag offset at the original and emitted proof keys.
    Rank agreement is used only at a product. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallArguments
 ArithmeticBinaryConstructors ArithmeticAdditionCancellation.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutPlan MeasuredGraft.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagInduction.
From ManuscriptShiftNodes Require Space Node Physical Edges Guards Endpoint Children.
From ManuscriptShiftInduction Require SiteRows Emit.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftSyntax Require Ports Child.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(ArithmeticCheckerFacts.model W R(Succ W)).
Local Abbreviation slots:=Children.slots.
Lemma in_slots op a i (sel:In i(TagInduction.selected op)): i<length(slots op a).
Proof. destruct op;cbn [TagInduction.selected In]in sel;
 try contradiction;repeat destruct sel as [<-|sel];try contradiction;cbn;lia. Qed.

Lemma original G e v op a ps (source:CutPlan.source_children G e v ps(slots op a)):
 Children.stored G(e 1)(e 2)op a ps.
Proof. intros i h;exact(fst(source i(in_slots op a i h))). Qed.
Lemma fresh G W R op b qs (rows:MeasuredGraft.written G W R qs(slots op b)):
 Children.stored G W R op b qs.
Proof. intros i h;exact(SiteRows.written G W R qs(slots op b)i(in_slots op b i h)rows). Qed.

Theorem at_node G e v op a b ps qs l r k amt x m y n
 (models:derives G(Models.models e))(old:derives G(raw(e 1)(e 2)))(new:derives G(raw(e 5)(e 6)))
 (inc:le G(e 1)(e 5))(guard:derives G(RuleGraph.guard(e 1)(e 2)(TaggedReplay.instruction op)a))
 (ranks:Endpoint.retained G op a b)
 (source:CutPlan.source_children G e v ps(slots op a))(written:MeasuredGraft.written G(e 5)(e 6)qs(slots op b))
 (links:Emit.children G Schema.K e(TaggedReplay.instruction op)a b ps qs)
 (left:Physical.children G(Storage.ceiling(e 1))(e 21)op ps l)
 (right:Physical.children G(Storage.ceiling(e 5))(e 22)op qs r)
 (tag:derives G(Schema.tag e true(Node.key op a ps)x m))
 (mark:derives G(Schema.tag e false(Node.key op b qs)y n))
 (lx:derives G(Eq(Node.full op a l)x))(ry:derives G(Eq(Node.full op b r)y))
 (arity:length ps=kids op)(cap:le G(Add k(Node.key op a ps))(e 5))(amount:le G amt(e 5))
 (wire:derives G(Schema.edge e k amt(Ports.subject op a)(Ports.subject op b))):
 derives G(Schema.edge e k amt x y).
Proof.
 pose(graph:=Models.graph G e models).
 pose(st:=Models.table G e k amt models
  (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)cap)amount).
 pose(ih:=Child.from_parent G e op a b ps qs l r k amt graph links(original _ _ _ _ _ _ source)
  (fresh _ _ _ _ _ _ written)left right arity cap amount inc wire).
 pose(lo:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ lx)
  (transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1 tag)(Space.original _ (e 1)(e 5)))).
 pose(hi:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ ry)
  (transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1 mark)(Space.target _ (e 1)(e 5)))).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact lx|exact ry|].
 pose(nums:=Guards.numbers _ _ _ _ _ op a old new inc guard).
 destruct op;try exact ih.
 - exact(Edges.full _ _ _ _ _ _ _ _ product_case a b l r st lo hi nums ranks ih).
 - exact(Edges.join _ _ _ _ _ _ _ _ LamNode _ _ _ _ st lo hi(fst ih)(snd ih)).
 - exact(Edges.join _ _ _ _ _ _ _ _ AppNode _ _ _ _ st lo hi(fst ih)(snd ih)).
Qed.
Print Assumptions at_node.
