(** The free variable of the operand crosses its own product binder.
    Both ordinary and decorated cuts are written in the caller's raw table. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticShiftConstructors ArithmeticScopeConstructors
 ArithmeticSubstitutionConstructors ArithmeticScopeSerialization ArithmeticSerializationBounds ArithmeticTermTowerBounds
 ArithmeticNumeralDeductions ArithmeticBinaryConstructors.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition X i:=var(nc i).
Definition U:=sort(nc 0).
Definition product (full:bool) b A B:=binary TPi (if full then ap(ap U(sort(nc b)))A else A) B.
Definition operand f:=product f 0 U(X 1).
Definition raised f:=product f 0 U(X 2).
Definition family f:=product f 1 U(X 1).
Definition result f:=product f 1 U(raised f).
Definition floor:=Workspace.price Zero.
Section Construction.
Context (G:list formula)(S O W R:term)(old:derives G(model S O(Succ S)))(dst:derives G(model W R(Succ W)))
 (sf:derives G(Le floor S))(wf:derives G(Le(Workspace.price S)W)).
Let sw:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G S)wf.
Local Ltac pay t:=exact(transitive _ _ _ _
 (Workspace.pay G t(fun _=>Zero)Zero ltac:(vm_compute;lia)(fun _=>reflexive G Zero))sf).
Local Ltac destpay t:=eapply transitive;[pay t|exact sw].
Local Ltac digit n:=exact(ChurchScope.digit G Zero S O old sf n ltac:(lia)).
Local Ltac digitW n:=exact(ChurchScope.digit G S W R dst wf n ltac:(lia)).
Local Ltac scope_t :=
 lazymatch goal with
 | |- derives _ (row _ _ Scope[?n;binary ?tag ?l ?r]) =>
    let k:=lazymatch tag with TPi=>constr:(PiNode)|TApp=>constr:(AppNode)end in
    apply(ArithmeticScopeConstructors.node G k S O n l r old);[scope_t|cbn[next];scope_t|pay(invoke Scope[n;binary tag l r])]
 | |- derives _ (row _ _ Scope[?n;unary TSort (nc ?i)]) =>
    apply(ArithmeticScopeConstructors.leaf G false S O n(nc i)(numeral i)old);[digit i|apply eq_reflexivity|pay(invoke Scope[n;unary TSort(nc i)])]
 | |- derives _ (row _ _ Scope[?n;unary TVar (nc ?i)]) =>
    apply(ArithmeticScopeConstructors.leaf G true S O n(nc i)(numeral i)old);[digit i|apply reflexive|pay(invoke Scope[n;unary TVar(nc i)])]
 end.
Lemma codes f:
 derives G(And(row W R Code[operand f])(row W R Code[raised f])).
Proof.
 assert(serial:derives G(Le(ArithmeticSerializationBounds.limit S)W)).
 { pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>S)S ltac:(vm_compute;lia)(fun _=>reflexive G S))as p.
   rewrite ArithmeticSerializationBounds.limit_subst in p;exact(transitive _ _ _ _ p wf). }
 apply and_intro;[apply(ArithmeticScopeSerialization.scope_code G S O W R(numeral 1)_ old dst serial)|
 apply(ArithmeticScopeSerialization.scope_code G S O W R(numeral 2)_ old dst serial)].
 all:destruct f;unfold operand,raised,product,U,X,prod,ap,sort,var;scope_t.
Qed.
Local Ltac shift_t :=
 lazymatch goal with
 | |- derives _ (row _ _ Shift[?k;binary ?tag ?l ?r;binary ?tag ?l' ?r']) =>
    let q:=lazymatch tag with TPi=>constr:(PiNode)|TApp=>constr:(AppNode)end in
    apply(ArithmeticShiftConstructors.node G q W R k l r l' r' dst);[shift_t|cbn[next];shift_t|destpay(invoke Shift[k;binary tag l r;binary tag l' r'])]
 | |- derives _ (row _ _ Shift[?k;unary TSort (nc ?i);?v]) =>
    apply(ArithmeticShiftConstructors.copy G false W R k(nc i)(numeral i)dst);[digitW i|apply eq_reflexivity|destpay(invoke Shift[k;v;v])]
 | |- derives _ (row _ _ Shift[?k;unary TVar (nc 1);unary TVar (nc 2)]) =>
    apply(ArithmeticShiftConstructors.above G W R k(nc 1)(numeral 1)(nc 2)dst);[digitW 1|digitW 2|apply reflexive|destpay(invoke Shift[k;unary TVar(nc 1);unary TVar(nc 2)])]
 end.
Lemma lift f:derives G(row W R Shift[Zero;operand f;raised f]).
Proof. destruct f;unfold operand,raised,product,U,X,prod,ap,sort,var;shift_t. Qed.
Theorem cut f:derives G(row W R Substitute[Zero;operand f;family f;result f]).
Proof.
 pose(u:=and_left _ _ _(codes f));pose(v:=and_right _ _ _(codes f));pose(lifted:=lift f).
 apply(ArithmeticSubstitutionConstructors.node G PiNode W R Zero(operand f)(raised f)
 (if f then ap(ap U(sort(nc 1)))U else U)(X 1)
 (if f then ap(ap U(sort(nc 1)))U else U)(raised f)dst lifted).
 - destruct f;unfold ap,U,sort.
   all:repeat lazymatch goal with
   | |- derives _ (row _ _ Substitute[?k;?p;binary TApp ?a ?b;_])=>
     apply(ArithmeticSubstitutionConstructors.node G AppNode W R k p p a b a b dst(eq_reflexivity _ _));[|cbn[next]|destpay(invoke Substitute[k;p;binary TApp a b;binary TApp a b])]
   | |- derives _ (row _ _ Substitute[?k;?p;unary TSort(nc ?i);_])=>
     apply(ArithmeticSubstitutionConstructors.copy G false W R k p(nc i)(numeral i)dst u);[digitW i|apply eq_reflexivity|destpay(invoke Substitute[k;p;unary TSort(nc i);unary TSort(nc i)])]
   end.
 - apply(ArithmeticSubstitutionConstructors.selected G W R(numeral 1)(raised f)(nc 1)dst v);[digitW 1|].
   destruct f;[destpay(invoke Substitute[numeral 1;raised true;X 1;raised true])|destpay(invoke Substitute[numeral 1;raised false;X 1;raised false])].
 - destruct f;[destpay(invoke Substitute[Zero;operand true;family true;result true])|destpay(invoke Substitute[Zero;operand false;family false;result false])].
Qed.
End Construction.
Print Assumptions lift.
Print Assumptions cut.
