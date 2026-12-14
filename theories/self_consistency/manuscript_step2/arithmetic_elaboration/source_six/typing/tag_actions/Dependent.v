(** The replacement is an application of an open variable to itself. *)
From Stdlib Require Import List Lia.
From ManuscriptFullTagActions Require Product.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticNumericConstructors ArithmeticShiftConstructors ArithmeticSubstitutionConstructors
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeSerialization ArithmeticSerializationBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition index i:=var(nc i).
Definition operand:=ap(index 0)(index 0).
Definition lifted:=ap(index 1)(index 1).
Definition family:=ap(index 1)(index 0).
Definition pi A F:=prod(nc 1)(nc 0)A F.
Definition source:=pi(index 0)family.
Definition weakened:=pi(index 1)(ap(index 2)(index 0)).
Definition result:=pi operand(ap lifted(index 0)).
Definition small:=Workspace.price Zero.
Definition width:=Workspace.price small.
Definition evidence R:=And(row width R Shift[Zero;operand;lifted])
 (And(row width R Shift[Zero;source;weakened])(row width R Substitute[Zero;operand;source;result])).
Section Tables.
Context (G:list formula)(O R:term)(old:derives G(model small O(Succ small)))(raw:derives G(model width R(Succ width))).
Let grow:=ArithmeticTermTowerBounds.increasing 256 G small.
Local Ltac pay t:=exact(Workspace.pay G t(fun _=>Zero)Zero ltac:(vm_compute;lia)(fun _=>reflexive G Zero)).
Local Ltac address t:=eapply transitive;[pay t|exact grow].
Local Ltac digits n:=exact(ChurchScope.digit G Zero small O old (reflexive _ _)n ltac:(lia)).
Let num i (hi:i<=3):=ChurchScope.digit G small width R raw(reflexive _ _)i hi.
Lemma codes i (ok:i<=1):derives G(row width R Code[ap(index i)(index i)]).
Proof.
 pose(n:=numeral(S i)).
 assert(scope:derives G(row small O Scope[n;index i])).
 { destruct i as [|[|i]];try lia.
   - apply(ArithmeticScopeConstructors.leaf G true small O (numeral 1)(nc 0)Zero old);[digits 0|apply reflexive|pay(invoke Scope[numeral 1;index 0])].
   - apply(ArithmeticScopeConstructors.leaf G true small O (numeral 2)(nc 1)(numeral 1)old);[digits 1|apply reflexive|pay(invoke Scope[numeral 2;index 1])]. }
 assert(app:derives G(row small O Scope[n;ap(index i)(index i)])).
 { apply(ArithmeticScopeConstructors.node G AppNode small O n _ _ old scope scope).
   destruct i as [|[|i]];try lia;[pay(invoke Scope[numeral 1;operand])|pay(invoke Scope[numeral 2;lifted])]. }
 eapply(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ old raw);[|exact app].
 pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>small)small ltac:(vm_compute;lia)(fun _=>reflexive _ _))as bill.
 rewrite ArithmeticSerializationBounds.limit_subst in bill;exact bill.
Qed.
Theorem run:derives G(evidence R).
Proof.
 pose(d0:=num 0 ltac:(lia));pose(d1:=num 1 ltac:(lia));pose(d2:=num 2 ltac:(lia)).
 assert(up0:derives G(row width R Shift[Zero;index 0;index 1])).
 { apply(ArithmeticShiftConstructors.above G width R Zero(nc 0)Zero(nc 1)raw d0 d1(reflexive _ _)).
   address(invoke Shift[Zero;index 0;index 1]). }
 assert(up1:derives G(row width R Shift[numeral 1;index 1;index 2])).
 { apply(ArithmeticShiftConstructors.above G width R(numeral 1)(nc 1)(numeral 1)(nc 2)raw d1 d2(reflexive _ _)).
   address(invoke Shift[numeral 1;index 1;index 2]). }
 assert(bound:derives G(row width R Shift[numeral 1;index 0;index 0])).
 { apply(ArithmeticShiftConstructors.copy G true width R(numeral 1)(nc 0)Zero raw d0(reflexive _ _)).
   address(invoke Shift[numeral 1;index 0;index 0]). }
 assert(lift:derives G(row width R Shift[Zero;operand;lifted])).
 { apply(ArithmeticShiftConstructors.node G AppNode width R Zero _ _ _ _ raw up0 up0).
   address(invoke Shift[Zero;operand;lifted]). }
 apply and_intro;[exact lift|];apply and_intro.
 - eapply(Product.shift raw(reflexive G width)(zero G small) _ _ _ _ _ _ _ _ _ _ d1 d1 d0 d0 up0).
   + apply(ArithmeticShiftConstructors.node G AppNode width R(numeral 1)_ _ _ _ raw up1 bound).
     address(invoke Shift[numeral 1;family;ap(index 2)(index 0)]).
   + pay source.
   + pay weakened.
 - pose(u:=codes 0 ltac:(lia));pose(v:=codes 1 ltac:(lia)).
   eapply(Product.substitute G width R small Zero operand raw(reflexive _ _)(zero _ _)ltac:(pay operand)u
     _ _ _ _ _ _ _ _ _ _ lifted d1 d1 d0 d0 lift).
   + apply(ArithmeticSubstitutionConstructors.selected G width R Zero operand(nc 0)raw u d0).
     address(invoke Substitute[Zero;operand;index 0;operand]).
   + eapply(ArithmeticSubstitutionConstructors.node G AppNode width R(numeral 1)lifted lifted _ _ _ _ raw(eq_reflexivity _ _)).
     * apply(ArithmeticSubstitutionConstructors.selected G width R(numeral 1)lifted(nc 1)raw v d1).
       address(invoke Substitute[numeral 1;lifted;index 1;lifted]).
     * apply(ArithmeticSubstitutionConstructors.copy G true width R(numeral 1)lifted(nc 0)Zero raw v d0(reflexive _ _)).
       address(invoke Substitute[numeral 1;lifted;index 0;index 0]).
     * address(invoke Substitute[numeral 1;lifted;family;ap lifted(index 0)]).
   + pay source.
   + pay result.
Qed.
End Tables.
Print Assumptions run.
