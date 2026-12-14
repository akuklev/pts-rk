(** The family and its operand each bind one variable. Crossing the family
    binder raises the free index in the operand from one to two. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptSourceAssignments Require ProductTags.
From ManuscriptSourceCoherence Require SubstituteNodes.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticSubstitutionConstructors
 ArithmeticSubstitutionBinaryConstructors ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Abbreviation var:=(unary TVar).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
(** Registers 0,1 are the sort codes i,k. Registers 2,3 and 4,5 are
    the rank codes of the outer and inner products. Registers 6,7 encode
    the two variable indices. *)
Definition operand (a:nat->term) idx:=prod(a 4)(a 5)(sort(a 1))(var idx).
Definition family (a:nat->term) t:=prod(a 2)(a 3)(sort(a 0))t.
Section Build.
Context G W R B (a:nat->term)
 (raw:derives G(model W R(Succ W)))(room:derives G(Le(Workspace.price B)W))(fit:Workspace.small G a B).
Local Ltac pay template:=
 eapply transitive;[exact(Workspace.pay G template a B ltac:(vm_compute;lia) fit)|exact room].
Local Ltac size template:=exact(Workspace.pay G template a B ltac:(vm_compute;lia) fit).
Variables vi vk da db ua ub:term.
Context (i_nat:derives G(row W R Natural[a 0;vi]))(k_nat:derives G(row W R Natural[a 1;vk]))
 (da_nat:derives G(row W R Natural[a 2;da]))(db_nat:derives G(row W R Natural[a 3;db]))
 (ua_nat:derives G(row W R Natural[a 4;ua]))(ub_nat:derives G(row W R Natural[a 5;ub]))
 (first:derives G(row W R Natural[a 6;one]))(second:derives G(row W R Natural[a 7;two])).
Local Abbreviation U:=(operand a(a 6)).
Local Abbreviation X:=(operand a(a 7)).
Local Abbreviation oldU:=(operand Var(Var 6)).
Local Abbreviation newU:=(operand Var(Var 7)).
Theorem lift:derives G(row W R Shift[Zero;U;X]).
Proof.
 eapply (ArithmeticShiftConstructors.node G PiNode);[exact raw| | |pay(invoke Shift[Zero;oldU;newU])].
 - eapply(ArithmeticShiftConstructors.node G AppNode);[exact raw| | |pay(invoke Shift[Zero;ap(ap(sort(Var 4))(sort(Var 5)))(sort(Var 1));ap(ap(sort(Var 4))(sort(Var 5)))(sort(Var 1))])].
   + eapply(ArithmeticShiftConstructors.node G AppNode);[exact raw| | |pay(invoke Shift[Zero;ap(sort(Var 4))(sort(Var 5));ap(sort(Var 4))(sort(Var 5))])].
     * exact(ArithmeticShiftConstructors.copy G false W R Zero _ _ raw ua_nat(eq_reflexivity _ _)ltac:(pay(invoke Shift[Zero;sort(Var 4);sort(Var 4)]))).
     * exact(ArithmeticShiftConstructors.copy G false W R Zero _ _ raw ub_nat(eq_reflexivity _ _)ltac:(pay(invoke Shift[Zero;sort(Var 5);sort(Var 5)]))).
   + exact(ArithmeticShiftConstructors.copy G false W R Zero _ _ raw k_nat(eq_reflexivity _ _)ltac:(pay(invoke Shift[Zero;sort(Var 1);sort(Var 1)]))).
 - exact(ArithmeticShiftConstructors.above G W R one _ one _ raw first second(reflexive _ _)ltac:(pay(invoke Shift[one;var(Var 6);var(Var 7)]))).
Qed.
Theorem cut (serialized:derives G(row W R Code[U]))(raised_serialized:derives G(row W R Code[X])):
 derives G(row W R Substitute[Zero;U;family a(var(a 6));family a X]).
Proof.
 pose(sort_cut:=ArithmeticSubstitutionConstructors.copy G false W R Zero U(a 0)vi raw serialized i_nat(eq_reflexivity _ _)
  ltac:(pay(invoke Substitute[Zero;oldU;sort(Var 0);sort(Var 0)]))).
 pose(var_cut:=ArithmeticSubstitutionConstructors.selected G W R one X(a 6)raw raised_serialized first
  ltac:(pay(invoke Substitute[one;newU;var(Var 6);newU]))).
 eapply (ArithmeticSubstitutionConstructors.node G PiNode);[exact raw|exact lift| |exact var_cut|
 pay(invoke Substitute[Zero;oldU;family Var(var(Var 6));family Var newU])].
 eapply(ArithmeticSubstitutionConstructors.node G AppNode);[exact raw|apply eq_reflexivity| |exact sort_cut|
 pay(invoke Substitute[Zero;oldU;ap(ap(sort(Var 2))(sort(Var 3)))(sort(Var 0));ap(ap(sort(Var 2))(sort(Var 3)))(sort(Var 0))])].
 eapply(ArithmeticSubstitutionConstructors.node G AppNode);[exact raw|apply eq_reflexivity| | |
 pay(invoke Substitute[Zero;oldU;ap(sort(Var 2))(sort(Var 3));ap(sort(Var 2))(sort(Var 3))])].
 - exact(ArithmeticSubstitutionConstructors.copy G false W R Zero U _ _ raw serialized da_nat(eq_reflexivity _ _)
 ltac:(pay(invoke Substitute[Zero;oldU;sort(Var 2);sort(Var 2)]))).
 - exact(ArithmeticSubstitutionConstructors.copy G false W R Zero U _ _ raw serialized db_nat(eq_reflexivity _ _)
 ltac:(pay(invoke Substitute[Zero;oldU;sort(Var 3);sort(Var 3)]))).
Qed.
End Build.
Print Assumptions lift.
Print Assumptions cut.
