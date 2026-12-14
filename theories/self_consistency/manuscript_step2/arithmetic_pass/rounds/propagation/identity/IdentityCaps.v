From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallArguments ArithmeticDiscreteOrder ArithmeticMaximumFunctionality
 ArithmeticNaturalFunctionality ArithmeticSubstitutionVariableValues ArithmeticShiftCancellation.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction TypingViews.
From ManuscriptArithmeticPass Require DegreeProgram PassRows PassFunction LinkFunction Workspace.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptPassPreservation Require Frozen.
From ManuscriptDegreeDescent Require DegreeCaps Rehead.
From ManuscriptRoundPropagation Require Actions Site Room.
From ManuscriptIdentityRound Require Export IdentityEdge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Abbreviation var:=TypingProgram.var. Local Abbreviation lam:=TypingProgram.lam. Local Abbreviation ap:=TypingProgram.ap.

Local Abbreviation src:=DegreeCaps.cap.
Local Abbreviation fn:=DegreeProgram.form.
Definition shape i:=match i with
 | DegreeCaps.sort_node=>DegreeProgram.universe | DegreeCaps.var_node=>DegreeProgram.index
 | DegreeCaps.product_node=>DegreeProgram.pi | DegreeCaps.lambda_node=>DegreeProgram.lambda | DegreeCaps.app_node=>DegreeProgram.app end.
Definition subject_form i a:Rehead.subject i a=fn(shape i)(a 2)(a 3).
Proof. destruct i;reflexivity. Defined.
Lemma cap_ren V D s h C k f:rename_formula f(src V D s h C k)=src(rn f V)(rn f D)(rn f s)(rn f h)(rn f C)(rn f k).
Proof. unfold src;rewrite fact_rename;reflexivity. Qed.
Lemma table_ren V W R D f:rename_formula f(DegreeCaps.table V W R D)=DegreeCaps.table(rn f V)(rn f W)(rn f R)(rn f D).
Proof. unfold DegreeCaps.table;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition repack (C k:term)(a:nat->term)i:=match i with 0=>C|1=>k|S(S j)=>a(S(S j))end.
Lemma leaf_fields i sh a C k (same:shape i=Frozen.shape_of sh):
 DegreeCaps.fields i(repack C k a)=[Rehead.subject i a;Rehead.marks i a;C;k].
Proof. destruct i,sh;discriminate||reflexivity. Qed.
Lemma install_leaf G V W R D i sh a s h C k (same:shape i=Frozen.shape_of sh)
 (M:derives G(DegreeCaps.table V W R D))(bounds:forall j,j<DegreeCaps.arity i->derives G(Le(a j)V))
 (S:derives G(Eq(Rehead.subject i a)s))(H:derives G(Eq(Rehead.marks i a)h))
 (pay:derives G(Le(invoke Tree[s;h;C;k])V)):derives G(src V D s h C k).
Proof.
 assert(head:derives G(Eq(invoke Tree[Rehead.subject i a;Rehead.marks i a;C;k])(invoke Tree[s;h;C;k]))).
 { apply ArithmeticCallArguments.call_equal;[reflexivity|intros [|[|[|[|j]]]] hj;try lia;first[exact S|exact H|apply eq_reflexivity]]. }
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Rehead.subject i a;Rehead.marks i a;C;k]);[exact(S,(H,(eq_reflexivity _ _,(eq_reflexivity _ _,tt))))|].
 rewrite <-(leaf_fields i sh a C k same);apply(DegreeCaps.install_locals _ _ _ _ _ i (repack C k a)M).
 - intros [|[|j]] hj;[exact(transitive _ _ _ _ (ArithmeticCallBounds.call_field G Tree[s;h;C;k]2)pay)|
   exact(transitive _ _ _ _ (ArithmeticCallBounds.call_field G Tree[s;h;C;k]3)pay)|apply bounds,hj].
 - destruct i,sh;try discriminate;exact tt.
 - destruct i,sh;try discriminate;exact tt.
 - destruct i,sh;try discriminate;apply eq_reflexivity.
 - rewrite leaf_fields with(sh:=sh) by exact same;eapply left_equality;[apply symmetry;exact head|exact pay].
Qed.
Lemma leaf G V W R D sh z t h head peak C k
 (M:derives G(DegreeCaps.table V W R D))(P:derives G(src V D(fn(Frozen.shape_of sh)z t)h head peak))
 (pay:derives G(Le(invoke Tree[fn(Frozen.shape_of sh)z t;h;C;k])V)):derives G(src V D(fn(Frozen.shape_of sh)z t)h C k).
Proof.
 eapply(DegreeCaps.inspect_locals _ _ _ _ _ _ _ _ _ _ M P);intros i J f a m bounds E test rec orig.
 pose proof(E 0)as eq;change(derives J(Eq(Rehead.subject i a)(rn f(fn(Frozen.shape_of sh)z t)))) in eq;rewrite RawViews.form_ren in eq.
 destruct(PassRows.same (DegreeProgram.frozen(shape i))(DegreeProgram.frozen(Frozen.shape_of sh)))as [same|diff].
 - injection same as ok. rewrite cap_ren,RawViews.form_ren.
   pose proof(m _ M)as mm;rewrite table_ren in mm. pose proof(m _ pay)as pay';cbn [rename_formula] in pay';rewrite ArithmeticCallSyntax.invoke_rename in pay';cbn [map] in pay';rewrite RawViews.form_ren in pay'.
   exact(install_leaf _ _ _ _ _ _ sh a _ _ _ _ ok mm bounds eq(E 1) pay').
 - rewrite subject_form in eq;apply false_elim;apply(LinkFunction.different J(shape i)(Frozen.shape_of sh)(a 2)(a 3)(rn f z)(rn f t));[congruence|exact eq].
Qed.
Lemma operand G V W R D f0 u label h head peak C k sh z t (U:u=fn(Frozen.shape_of sh)z t)
 (M:derives G(DegreeCaps.table V W R D))(P:derives G(src V D(ap f0 u)(ap label h)head peak))
 (pay:derives G(Le(invoke Tree[u;h;C;k])V)):derives G(src V D u h C k).
Proof.
 subst u;eapply(DegreeCaps.inspect _ _ _ _ _ _ _ _ _ _ M P);intros i J f a m E test rec orig.
 pose proof(E 0)as full;change(derives J(Eq(Rehead.subject i a)(rn f(ap f0(fn(Frozen.shape_of sh)z t)))))in full.
 rewrite subject_form in full;unfold ap in full;rewrite ArithmeticBinaryConstructors.binary_rename,RawViews.form_ren in full.
 destruct i.
 1-4:apply false_elim.
 1:exact(LinkFunction.different J DegreeProgram.universe DegreeProgram.app (a 2)(a 3)_ _ ltac:(discriminate) full).
 1:exact(LinkFunction.different J DegreeProgram.index DegreeProgram.app (a 2)(a 3)_ _ ltac:(discriminate) full).
 1:exact(LinkFunction.different J DegreeProgram.pi DegreeProgram.app (a 2)(a 3)_ _ ltac:(discriminate) full).
 1:exact(LinkFunction.different J DegreeProgram.lambda DegreeProgram.app (a 2)(a 3)_ _ ltac:(discriminate) full).
 pose proof(E 1)as marks;cbn [DegreeCaps.fields nth]in marks;unfold ap in marks;rewrite ArithmeticBinaryConstructors.binary_rename in marks.
 pose proof(m _ M)as mm;rewrite table_ren in mm.
 rewrite cap_ren,RawViews.form_ren.
 eapply(leaf _ _ _ _ _ sh (rn f z)(rn f t) _ (a 6)(a 1) _ _ mm).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 3;a 5;a 6;a 1]);[|exact(rec 1 _ _ eq_refl)].
   exact(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ full,(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ marks,(eq_reflexivity _ _,(eq_reflexivity _ _,tt)))).
 - pose proof(m _ pay)as pay';cbn [rename_formula] in pay';rewrite ArithmeticCallSyntax.invoke_rename in pay';cbn [map] in pay';rewrite RawViews.form_ren in pay';exact pay'.
Qed.
Definition joint p bank v q x y c k:=And(IdentityEdge.paid p bank v q x y c)(src(bank 6)(bank 7)x y(p 5)k).
Theorem frozen G p v bank H k a b A B sh z t q tag h x y c
 (prior:Actions.prior G p v(IdentityTyping.certificate a b A B(fn(Frozen.shape_of sh)z t)q)k
 (IdentityEdge.subject A(fn(Frozen.shape_of sh)z t))(IdentityEdge.marks tag h)x y c)
 (site:derives G(Actions.local p v bank H(IdentityTyping.certificate a b A B(fn(Frozen.shape_of sh)z t)q)k
 (IdentityEdge.subject A(fn(Frozen.shape_of sh)z t))(IdentityEdge.marks tag h)x y c))(pos:derives G(Le(Succ Zero)c)):
 derives G(joint p bank v q x y c k).
Proof.
 pose(u:=fn(Frozen.shape_of sh)z t).
 pose(ret:=IdentityEdge.frozen _ _ _ _ _ _ _ _ _ _ sh z t _ _ _ _ _ _ prior site pos).
 apply and_intro;[exact ret|]. destruct prior as [old bm fit E w R R' history covered raw sx sy actual].
 pose(P:=IdentityEdge.operand_pair _ _ _ _ _ _ _ _ _ _ _ _ bm(l _ _ _ E)).
 pose(typedw:=l _ _ _ (r _ _ _ fit));pose(markw:=l _ _ _ (r _ _ _ (r _ _ _ fit)));pose(capw:=r _ _ _ (r _ _ _ (r _ _ _ fit))).
 pose(ub:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 (l _ _ _ P))typedw).
 pose(hb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 (r _ _ _ P))markw).
 pose(cb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 (r _ _ _ E))capw).
 pose(kb:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 (r _ _ _ E))capw)).
 pose(F:=l _ _ _ site);pose(mm:=l _ _ _ (r _ _ _ site));pose(hist:=r _ _ _ (r _ _ _ site)).
 pose(ev:=r _ _ _ (r _ _ _ (r _ _ _ hist)));pose(caps:=r _ _ _ (r _ _ _ (r _ _ _ mm))).
 assert(pay:derives G(Le(invoke Tree[u;h;p 5;k])(bank 6))).
 { eapply right_equality;[apply symmetry;exact(r _ _ _ (r _ _ _ (r _ _ _ F)))|].
   eapply transitive;[|apply(ArithmeticTermTowerBounds.height_monotone 256 1792);lia].
   pose(env:=fun i=>nth i[u;h;p 5;k]Zero).
   pose proof(Workspace.pay G(invoke Tree[Var 0;Var 1;Var 2;Var 3])env v ltac:(vm_compute;lia)
     ltac:(intros [|[|[|[|j]]]];first[exact ub|exact hb|exact cb|exact kb|destruct j;apply zero]))as price.
   rewrite ArithmeticCallSyntax.invoke_subst in price;exact price. }
 pose(cap:=operand _ _ _ _ _ _ u _ h _ _ (p 5)k sh z t eq_refl caps (r _ _ _ ev) pay).
 pose(wires:=IdentityWires.positive _ _ _ _ _ _ _ Zero _ _ _ _ _ _ (l _ _ _ hist)(l _ _ _ mm)(IdentityEdge.selected _ _ _ F mm)
   (IdentityWires.frozen _ _ _ _ _ _ sh z t h)(l _ _ _ (r _ _ _ hist))pos).
 eapply(ArithmeticFactTransport.transport _ _ _ _ [u;h;p 5;k]);[|exact cap].
 exact(symmetry _ _ _ (l _ _ _ wires),(symmetry _ _ _ (l _ _ _ (r _ _ _ wires)),(eq_reflexivity _ _,(eq_reflexivity _ _,tt)))).
Qed.
Print Assumptions operand.
Print Assumptions frozen.

