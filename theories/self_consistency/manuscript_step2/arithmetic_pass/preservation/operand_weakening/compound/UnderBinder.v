(** Lift a classifier lookup across an internal binder. The lookup produced
    for the prefix is read in the final receiver, and the new head is written
    into that same receiver. Its address is priced from visible fields. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftReverseCompletion ArithmeticLookupConstructors
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticLookupFunctionality ArithmeticCallArguments.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptOperandWeakening Require Install Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ext:=(binary GExtend).
Lemma square G a k t t' h h' (F:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (inside:derives G(graph(a 6)(a 7)k t t'))(outside:derives G(graph(a 6)(a 7)(Succ k)h h'))
 (lift:derives G(graph(a 2)(a 3)Zero t h)):derives G(graph(a 8)(a 9)Zero t' h').
Proof.
 eapply(ArithmeticShiftReverseCompletion.shift_complete G(a 8)(a 9)k Zero t t' h h'
 (target_raw _ _ (base _ _ F))(zero _ _)(to_end _ _ _ _ F inside)(to_end _ _ _ _ F outside)(old_end _ _ _ _ F lift)).
 pose(v:=fun j=>nth j[t';h']Zero).
 pose proof(Workspace.pay G(invoke Shift[Zero;Var 0;Var 1])v(a 6)ltac:(vm_compute;lia)
  ltac:(apply Install.at_field,Conversion.cons_fit;[exact(ShiftFrame.field _ _ _ _ _ 2 inside)|apply Conversion.cons_fit;[exact(ShiftFrame.field _ _ _ _ _ 2 outside)|apply Conversion.nil_fit]]))as b.
 rewrite ArithmeticCallSyntax.invoke_subst in b;exact(transitive _ _ _ _ b room).
Qed.
Lemma address G a D A i h (newest:bool)(fit:Install.fit G(a 6)[D;A;i;h])(room:derives G(Le(Workspace.price(a 6))(a 8))):
 derives G(Le(invoke Lookup[ext D A;if newest then Zero else Succ i;h])(a 8)).
Proof.
 pose proof(Workspace.pay G(invoke Lookup[ext(Var 0)(Var 1);if newest then Zero else Succ(Var 2);Var 3])_ _ ltac:(destruct newest;vm_compute;lia)(Install.at_field _ _ _ fit))as b.
 rewrite ArithmeticCallSyntax.invoke_subst in b;cbn[map]in b;rewrite ArithmeticContextInsertionSyntax.binary_subst in b;destruct newest;exact(transitive _ _ _ _ b room).
Qed.
Theorem newest G a k C D t t' h h' (F:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (ctx:derives G(Le D(a 6)))(coded:derives G(raw(a 8)(a 9)Code[D]))
 (inside:derives G(graph(a 6)(a 7)k t t'))(outside:derives G(graph(a 6)(a 7)(Succ k)h h'))
 (lookup:derives G(raw(a 2)(a 3)Lookup[ext C t;Zero;h])):
 derives G(raw(a 8)(a 9)Lookup[ext D t';Zero;h']).
Proof.
 pose(M:=base _ _ F);apply ArithmeticLookupConstructors.zero;[exact(target_raw _ _ M)|exact coded| |].
 - eapply square;[exact F|exact room|exact inside|exact outside|exact(VariableContext.head_type _ _ _ _ _ _ (source_raw _ _ M)lookup)].
 - apply(address _ _ _ _ Zero _ true);[|exact room];repeat apply Conversion.cons_fit;first[assumption|apply zero|exact(ShiftFrame.field _ _ _ _ _ 2 inside)|exact(ShiftFrame.field _ _ _ _ _ 2 outside)|apply Conversion.nil_fit].
Qed.
Theorem older G a k C A D A' i j t t' h h' (F:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (visible:Install.fit G(a 6)[D;A';j])(coded:derives G(raw(a 8)(a 9)Code[A']))
 (inside:derives G(graph(a 6)(a 7)k t t'))(outside:derives G(graph(a 6)(a 7)(Succ k)h h'))
 (before:derives G(raw(a 2)(a 3)Lookup[C;i;t]))(after:derives G(raw(a 8)(a 9)Lookup[D;j;t']))
 (lookup:derives G(raw(a 2)(a 3)Lookup[ext C A;Succ i;h])):
 derives G(raw(a 8)(a 9)Lookup[ext D A';Succ j;h']).
Proof.
 pose(M:=base _ _ F);apply(ArithmeticLookupConstructors.successor _ _ _ _ _ _ _ _ (target_raw _ _ M)coded after).
 - eapply square;[exact F|exact room|exact inside|exact outside|].
   eapply(VariableContext.tail_type _ _ _ _ _ _ _ _ (source_raw _ _ M)lookup).
   intros J f m s prior shift;rewrite graph_ren.
   pose proof(m _ before)as known;unfold ShiftFrame.raw in known;rewrite fact_rename in known.
   pose proof(m _ (source_raw _ _ M))as r;rewrite model_rename in r.
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(ArithmeticLookupFunctionality.lookup_unique _ _ _ _ _ _ _ r prior known)|apply eq_reflexivity|exact shift].
 - apply(address _ _ _ _ j _ false);[|exact room];repeat apply Conversion.cons_fit;first[apply visible;cbn[In];tauto|exact(ShiftFrame.field _ _ _ _ _ 2 outside)|apply Conversion.nil_fit].
Qed.
Print Assumptions newest.
Print Assumptions older.
