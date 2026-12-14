(** Lift and then substitute the full tag of the chosen operand. The
    principal rank codes on each side need only decode to the same numbers. *)
From Stdlib Require Import List.
From ManuscriptCompoundWeak Require Readback.
From ManuscriptFullTagActions Require Product.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require SubstituteNodes.
From ManuscriptSourceAssignments Require ProductTags.
From ManuscriptAssignmentWeakening Require ShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticShiftConstructors
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticEquality ArithmeticOrderDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation U:=(unary TSort).
Local Abbreviation v:=(unary TVar).
Local Abbreviation pi:=(binary TPi).

Section Receiver.
Context {G:list formula}{W R B:term}(raw:derives G(model W R(Succ W)))
 (room:derives G(Le(Workspace.price B)W)).
Theorem shift k a b c d i j s l r F F'
 (left:Readback.reference G(pi(U s)(v l))F(prod a b(U s)(v l)))
 (right:Readback.reference G(pi(U s)(v r))F'(prod c d(U s)(v r)))
 (step:derives G(row W R Shift[k;pi(U s)(v l);pi(U s)(v r)]))
 (na:derives G(row W R Natural[a;i]))(nc:derives G(row W R Natural[c;i]))
 (nb:derives G(row W R Natural[b;j]))(nd:derives G(row W R Natural[d;j]))
 (cutoff:derives G(Le k B))(lf:derives G(Le F B))(rf:derives G(Le F' B)):
 derives G(row W R Shift[k;F;F']).
Proof.
 pose(L:=Readback.identifies _ _ _ _ left). pose(N:=Readback.identifies _ _ _ _ right).
 pose(children:=ShiftNodes.named G ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ raw step).
 pose(action:=Product.shift raw room cutoff _ _ _ _ _ _ _ _ _ _ na nc nb nd
   (and_left _ _ _ children)(and_right _ _ _ children)
   (left_equality _ _ _ _ L lf)(left_equality _ _ _ _ N rf)).
 exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
   (ArithmeticEquality.symmetry _ _ _ L)(ArithmeticEquality.symmetry _ _ _ N)action).
Qed.

Theorem substitute k s old new F F' A a b c d i j u lift t
 (family:Readback.reference G old F(prod a b(U s)(v t)))
 (result:Readback.reference G new F'(prod c d(U s)lift))
 (raised:derives G(row W R Shift[Zero;u;lift]))
 (code:derives G(row W R Code[u]))(code_lift:derives G(row W R Code[lift]))
 (na:derives G(row W R Natural[a;i]))(nc:derives G(row W R Natural[c;i]))
 (nb:derives G(row W R Natural[b;j]))(nd:derives G(row W R Natural[d;j]))
 (ns:derives G(row W R Natural[s;A]))(index:derives G(row W R Natural[t;Succ k]))
 (cutoff:derives G(Le(Succ k)B))(fu:derives G(Le u B))
 (old_size:derives G(Le F B))(new_size:derives G(Le F' B)):
 derives G(row W R Substitute[k;u;F;F']).
Proof.
 pose(L:=Readback.identifies _ _ _ _ family). pose(N:=Readback.identifies _ _ _ _ result).
 pose(lf:=left_equality _ _ _ _ L old_size). pose(rf:=left_equality _ _ _ _ N new_size).
 destruct(ProductTags.components G B TPi _ _ lf)as [prefix var_size].
 pose(sort_size:=snd(ProductTags.components G B TApp _ _ prefix)).
 pose(lift_size:=snd(ProductTags.components G B TPi _ _ rf)).
 pose(ck:=ArithmeticCallBounds.forget_successor _ _ _ cutoff).
 pose(dom:=ArithmeticSubstitutionConstructors.copy G false W R k u s A raw code ns(eq_reflexivity _ _)
    (SubstituteNodes.address _ _ _ _ _ _ _ ck fu sort_size sort_size room)).
 pose(body:=ArithmeticSubstitutionConstructors.selected G W R(Succ k)lift t raw code_lift index
   (SubstituteNodes.address _ _ _ _ _ _ _ cutoff lift_size var_size lift_size room)).
 pose(action:=ProductTags.product G W R B k u raw room ck fu code _ _ _ _ _ _ _ _ _ _ _ na nc nb nd raised dom body lf rf).
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)
  (ArithmeticEquality.symmetry _ _ _ L)(ArithmeticEquality.symmetry _ _ _ N)action).
Qed.
End Receiver.
Print Assumptions shift.
Print Assumptions substitute.
