(** Codomain #0. Invert the left physical cut and write the other cut on
    the changed argument. The original equality child supplies the cast. *)
From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptMeasuredCongruence Require Bank Board Rows Children Join.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph CutCollect CutEmit CutState CutRequests GraftBudget.
From ManuscriptFormationHeight Require Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticSubstitutionConstructors ArithmeticSubstitutionVariableValues
 ArithmeticSerializationBounds ArithmeticScopeSerialization ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallArguments
 ArithmeticCallBounds ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation root a p r:=(RuleGraph.digit node a[p;r]).
Definition fresh:=unary TVar Zero.
Lemma serialize G z:le G(ArithmeticSerializationBounds.limit z)(Workspace.price z).
Proof.
 change(ArithmeticSerializationBounds.limit z)with(subst_term(fun _=>z)(ArithmeticSerializationBounds.limit(Var 0))).
 eapply transitive;[apply(ArithmeticTermTowerBounds.expression_bound _ G (fun _=>z)z);intros;apply reflexive|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Section Concrete.
Context {G W R lo out a p r} (source:derives G(model W R(Succ W)))
 (parent:derives G(fact R(Succ W)Tree[root a p r;RuleGraph.label node a]))
 (gd:derives G(Rows.src W R a))(fund:derives G(Ports.ticket W R lo out node a[p;r])).
Context {e z dest}(D:Board.world G e z dest)(inc:le G(Workspace.price lo)z).
Context {g j} (domain:derives G(Eq(a 4)(U g)))(body:derives G(Eq(a 5)fresh))
 (num:derives G(fact R(Succ W)Natural[g;j])).
Local Notation t:=(Children.child_height p r).
Local Notation low:=(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G lo)inc).
Local Notation wz:=(transitive _ _ _ _ (and_left _ _ _ fund)low).
Local Notation zq:=(snd(fst(Board.input _ _ _ _ D))).
Local Notation wq:=(transitive _ _ _ _ wz zq).
Local Notation dst:=(Board.raw _ _ _ _ D).
Local Notation guards:=(Children.guards source gd fund D low).
Local Notation bound i:=(transitive _ _ _ _ (Rows.bounded _ _ _ _ gd i ltac:(lia)ltac:(lia))wz).

Theorem at_number:derives G(PacketSchedule.packet Joint.joint dest(root a p r)(RuleGraph.label node a)).
Proof.
 assert(zeroN:derives G(row e Natural[Zero;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact dst|].
   exact(transitive _ _ _ _ (Workspace.pay G(invoke Natural[Zero;Zero])(fun _=>Zero)lo ltac:(vm_compute;lia)(fun _=>zero G lo))
     (transitive _ _ _ _ inc zq)). }
 pose(actual:=Rows.old_cut _ _ _ _ guards).
 pose(at0:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)(eq_reflexivity _ _)body(eq_reflexivity _ _)actual).
 pose(eqT:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ dst zeroN at0).
 pose(donor:=ArithmeticScopeSerialization.scope_code G W R(e 5)(e 6)(a 2)(a 9)source dst
  (transitive _ _ _ _ (serialize G W)(transitive _ _ _ _(ArithmeticTermTowerBounds.monotone 256 _ _ _ (and_left _ _ _ fund))
   (transitive _ _ _ _ inc zq))) (Rows.scope_arg _ _ _ _ true gd)).
 assert(next:derives G(Rows.sub(e 5)(e 6)(a 9)(a 5)(a 9))).
 { eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ body)|apply eq_reflexivity|].
   apply(ArithmeticSubstitutionConstructors.selected G _ _ Zero(a 9)Zero dst donor zeroN).
   eapply transitive;[exact(Workspace.pay G(invoke Substitute[Zero;Var 0;fresh;Var 0])(fun _=>a 9)z
     ltac:(vm_compute;lia)(fun _=>bound 9))|exact(Board.rawroom _ _ _ _ D)]. }
 pose(port:=Ports.child G W R lo out node a[p;r]1 eq_refl ltac:(cbn;lia)fund).
 pose(tr:=and_left _ _ _ port).
 pose(tree:=ArithmeticModelCarrier.original_fact G W(e 5)R(e 6)Tree[r;ej(a 0)(a 1)(a 8)(a 9)(a 4)]wq source dst tr).
 pose(T:=Board.tables D).
 pose(depth:=Original.from_tree _ _ _ _ _ _ _ dst(and_left _ _ _(and_right _ _ _ T))
   (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ T))))tree).
 pose(hroom:=transitive _ _ _ _ (Children.height_room parent fund)low).
 pose(one:=ArithmeticCallBounds.forget_successor _ _ _ hroom).
 pose(hs:=ArithmeticCallBounds.forget_successor _ _ _ one).
 assert(mem:derives G(CutState.answer e(ej(a 0)(a 1)(a 8)(a 9)(a 4))t)).
 { refine(CutState.put _ _ _ _ r r _ (snd(Children.slots G p r))(transitive _ _ _ _ hs zq)).
   apply and_intro;[apply GraftBudget.raw|exact(and_intro _ _ _ tree depth)].
   eapply transitive;[exact(snd(Children.slots G p r))|];eapply transitive;[exact hs|];
   eapply transitive;[exact(Board.loc D)|apply ArithmeticTermTowerBounds.increasing]. }
 assert(small:Workspace.small G(Rows.rev a)(e 7)).
 { intros [|[|[|[|[|[|[|i]]]]]]];unfold Rows.rev;cbn[nth];first[apply zero|destruct i;apply zero|
   eapply transitive;[exact(bound 0)||exact(bound 1)||exact(bound 2)||exact(bound 8)||exact(bound 9)||exact(bound 4)|exact(Board.loc D)]]. }
 assert(sym:derives G(CutState.answer e(ej(a 0)(a 1)(a 9)(a 8)(a 4))(Succ t))).
 { apply(CutEmit.replay _ _ RuleGraph.symmetry(Rows.rev a)t(Succ t)T small(reflexive _ _)
   (transitive _ _ _ _ one(Board.clock D))(Rows.symmetry _ _ _ _ guards)(eq_reflexivity _ _)).
   intros [|i] label slot;[inversion slot;subst;exact mem|destruct i;discriminate]. }
 assert(label:derives G(Eq(ej(a 0)(a 1)(a 9)(a 8)(a 4))(ej(a 0)(a 1)(a 9)(a 10)(U g)))).
 { unfold ej,unary;repeat first[apply eq_reflexivity|exact domain|exact(ArithmeticEquality.symmetry _ _ _ eqT)|apply ArithmeticCallCongruence.pair_equal]. }
 pose(family:=CutRequests.retarget _ _ _ _ _ _ label(reflexive _ _)(transitive _ _ _ _ one zq)sym).
 exact(Join.finish source parent gd fund D inc (a 9)g j(Succ t)(bound 9)
  (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 num)wz)(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 num)wz)
  next (Rows.scope_arg _ _ _ _ true guards)
  (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ eqT)(Rows.scope_arg _ _ _ _ false guards))
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq source dst num)
  (reflexive _ _)(Children.charge G a p r)family).
Qed.
End Concrete.
Print Assumptions at_number.
