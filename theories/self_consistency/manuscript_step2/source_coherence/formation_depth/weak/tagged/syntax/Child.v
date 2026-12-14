(** Pay a child call, including one more binder, from the old serialized
    parent. The two tag rows give the four full and mark bounds. *)
From Stdlib Require Import List Lia.
From ManuscriptShiftSchema Require Schema Query.
From ManuscriptShiftNodes Require Node Children Physical Edges Endpoint.
From ManuscriptShiftSyntax Require Ports.
From ManuscriptShiftInduction Require Emit SiteRows.
From ManuscriptFormationGraph Require RuleGraph TaggedReplay CutPlan MeasuredGraft GraftBudget.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags TagInduction Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeOrigins ArithmeticTypedSourceTreeViews
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation slot:=CutPlan.at_slot.
Definition lift (young:bool) k:=if young then Succ k else k.
Lemma pay G op a ps i k W young (inside:i<length ps)(cap:le G(Add k(Node.key op a ps))W):
 le G(Add(lift young k)(slot ps i))W.
Proof.
 pose(low:=ArithmeticTypedSourceGradeOrigins.code_field ps i G inside).
 assert(strict:le G(Succ(slot ps i))(Node.key op a ps)).
 { unfold Node.key,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node.
   eapply transitive;[exact low|].
   eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 eapply transitive;[|exact cap]. destruct young;unfold lift.
 - eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply left_equality;[apply arithmetic,addition_successor|]. apply ArithmeticAdditionOrder.right_monotone,strict.
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,strict.
Qed.
Local Abbreviation labels op a := (Children.slots op a).

Lemma one G e op a b ps qs k amt i young j l r d C s T d' C' t A
 (chosen:In i(TagInduction.selected op))(inside:i<length ps)(index:i<length(labels op b))
 (lo:slot(labels op a)i=tj d C s T)(hi:slot(labels op b)i=tj d' C' t A)
 (src:Children.stored G(e 1)(e 2)op a ps)(dst:Children.stored G(e 5)(e 6)op b qs)
 (links:Emit.children G Schema.K e(TaggedReplay.instruction op)a b ps qs)
 (oldtag:Physical.row_at G(Storage.ceiling(e 1))(e 21)ps i l j)
 (newtag:Physical.row_at G(Storage.ceiling(e 5))(e 22)qs i r j)
 (cap:le G(Add k(Node.key op a ps))(e 5))(amount:le G amt(e 5))(inc:le G(e 1)(e 5))
 (wire:derives G(Schema.edge e(lift young k)amt s t)):
 derives G(Schema.edge e(lift young k)amt(l j)(r j)).
Proof.
 pose proof(src i chosen)as original. pose proof(dst i chosen)as fresh.
 pose proof(SiteRows.observed G Schema.K e _ a b ps qs i index links(Children.typed G op a i chosen))as ih.
 change(derives G(fact(e 2)(Succ(e 1))Tree[slot ps i;slot(labels op a)i]))in original.
 change(derives G(fact(e 6)(Succ(e 5))Tree[slot qs i;slot(labels op b)i]))in fresh.
 change(derives G(ManuscriptPassRounds.RoundLogic.call Schema.K
   [slot ps i;slot(labels op a)i;slot qs i;slot(labels op b)i]e))in ih.
 rewrite lo in original,ih;rewrite hi in fresh,ih.
 exact(Query.at_child G e _ _ d C s T d' C' t A (lift young k) amt _ _ _ _ ih inc original fresh
  oldtag newtag wire(pay G op a ps i k(e 5)young inside cap)amount).
Qed.

Theorem from_parent G e op a b ps qs l r k amt
 (model:derives G(Edges.graph(e 5)(e 6)(e 23)(e 24)))
 (links:Emit.children G Schema.K e(TaggedReplay.instruction op)a b ps qs)
 (src:Children.stored G(e 1)(e 2)op a ps)(dst:Children.stored G(e 5)(e 6)op b qs)
 (left:Physical.children G(Storage.ceiling(e 1))(e 21)op ps l)
 (right:Physical.children G(Storage.ceiling(e 5))(e 22)op qs r)
 (arity:length ps=kids op)(cap:le G(Add k(Node.key op a ps))(e 5))
 (amount:le G amt(e 5))(inc:le G(e 1)(e 5))
 (parent:derives G(Schema.edge e k amt(Ports.subject op a)(Ports.subject op b))):
 Endpoint.inputs G(e 23)(e 24)k amt op a b l r.
Proof.
 pose(raw:=Ports.from_parent G(e 23)(e 6)(Succ(e 5))(e 24)k amt op a b model parent).
 destruct op;[exact parent|exact parent|split|split|split|].
 - exact(one G e product_case a b ps qs k amt 0 false 0 l r
    (a 0)(a 1)(a 4)(unary TSort(a 6))
    (b 0)(b 1)(b 4)(unary TSort(b 6))
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (fst left) (fst right) cap amount inc (fst raw)).
 - exact(one G e product_case a b ps qs k amt 1 true 2 l r
    (a 3)(binary GExtend(a 1)(a 4))(a 5)(unary TSort(a 7))
    (b 3)(binary GExtend(b 1)(b 4))(b 5)(unary TSort(b 7))
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (snd left) (snd right) cap amount inc (snd raw)).
 - exact(one G e lambda_case a b ps qs k amt 0 false 0 l r
    (a 0)(a 1)(a 4)(unary TSort(a 7))
    (b 0)(b 1)(b 4)(unary TSort(b 7))
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (fst left) (fst right) cap amount inc (fst raw)).
 - exact(one G e lambda_case a b ps qs k amt 2 true 2 l r
    (a 3)(binary GExtend(a 1)(a 4))(a 6)(a 5)
    (b 3)(binary GExtend(b 1)(b 4))(b 6)(b 5)
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (snd left) (snd right) cap amount inc (snd raw)).
 - exact(one G e application_case a b ps qs k amt 0 false 0 l r
    (a 0)(a 1)(a 6)(binary TPi(a 4)(a 5))
    (b 0)(b 1)(b 6)(binary TPi(b 4)(b 5))
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (fst left) (fst right) cap amount inc (fst raw)).
 - exact(one G e application_case a b ps qs k amt 1 false 2 l r
    (a 0)(a 1)(a 7)(a 4)
    (b 0)(b 1)(b 7)(b 4)
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links (snd left) (snd right) cap amount inc (snd raw)).
 - exact(one G e conversion_case a b ps qs k amt 0 false 0 l r
    (a 0)(a 1)(a 4)(a 5)
    (b 0)(b 1)(b 4)(b 5)
    ltac:(cbn;auto) ltac:(rewrite arity;cbn;lia) ltac:(cbn;lia) eq_refl eq_refl
    src dst links left right cap amount inc raw).
Qed.
Print Assumptions one.
Print Assumptions from_parent.
