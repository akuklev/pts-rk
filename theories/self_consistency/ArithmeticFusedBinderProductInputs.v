(** Project the actual product substitution into its two child substitutions
    in the same table and at the same bound, including the lifted operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticSubstitutionNodeView ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticFactTransport ArithmeticDiscreteOrder ArithmeticSourceModelWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedBinderProductInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation tab:=ArithmeticProjectedRawInput.table. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation scope:=ArithmeticProjectedRawInput.scoped. Local Abbreviation node:=ArithmeticSubstitutionNodeView.point.
Local Abbreviation raw R W k u a b:=(fact R(Succ W)Substitute[k;u;a;b]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Definition component G W R n k u t y (mr:derives G(model(iterate 153 W)R(Succ(iterate 153 W))))(sub:derives G(raw R(iterate 153 W)k u t y))(sc:scope G n y):
 val G W n k u t y.
Proof.
 exact(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R mr sub sc(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;t;y]3 sub))).
Qed.
Definition children G W R n k u A B y a b lifted (mr:derives G(model(iterate 153 W)R(Succ(iterate 153 W))))
 (sc:scope G n y)(part:derives G(node ArithmeticBinaryConstructors.PiNode R(Succ(iterate 153 W))k u A B y a b lifted)):
 (val G W n k u A a * val G W(Succ n)(Succ k)lifted B b)%type.
Proof.
 destruct sc as [I[S[ms sy]]]. pose(eq:=and_left _ _ _ part).
 assert(sp:derives G(fact S(Succ I)Scope[n;pi a b]))by(eapply ArithmeticFactTransport.transport;[|exact sy];eqs).
 pose(kids:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode I S n a b ms sp).
 split;eapply(component G W R);[exact mr|eapply and_left;do 2 eapply and_right;exact part|exists I,S;split;[exact ms|exact(and_left _ _ _ kids)]|
 exact mr|do 3 eapply and_right;exact part|exists I,S;split;[exact ms|exact(and_right _ _ _ kids)]].
Qed.
Theorem split_input G W n k u A B y X (whole:val G W n k u(pi A B)y)
 (go:forall J f lifted a b,mv G J f->derives J(Eq(rn f y)(pi a b))->
 derives J(fact(rn f(tab _ _ _ _ _ _ _ whole))(Succ(iterate 153(rn f W)))Shift[Zero;rn f u;lifted])->
 val J(rn f W)(rn f n)(rn f k)(rn f u)(rn f A)a->val J(rn f W)(Succ(rn f n))(Succ(rn f k))lifted(rn f B)b->derives J(rename_formula f X)):derives G X.
Proof.
 pose(R:=tab _ _ _ _ _ _ _ whole).
 pose(mr:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ whole). pose(sc:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ whole).
 pose(view:=ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode(iterate 153 W)R k u A B y mr(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ whole)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(iterate 153 W)H);pose proof(here L H)as part end.
 pose(f:=fun j=>3+j). pose proof(m _ mr)as model0;rewrite model_rename,iterate_rename in model0.
 match type of part with derives ?J _=>change(derives J (node ArithmeticBinaryConstructors.PiNode(rn f R)(Succ(rn f(iterate 153 W)))(rn f k)(rn f u)(rn f A)(rn f B)(rn f y)(Var 2)(Var 1)(Var 0)))in part end.
 rewrite iterate_rename in part.
 destruct(children _ (rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f A)(rn f B)(rn f y)(Var 2)(Var 1)(Var 0) model0
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sc)part)as[left right].
 eapply(go _ f(Var 0)(Var 2)(Var 1)m);[exact(and_left _ _ _ part)|exact(and_left _ _ _(and_right _ _ _ part))|exact left|exact right].
Qed.
End ArithmeticFusedBinderProductInputs.
Print Assumptions ArithmeticFusedBinderProductInputs.split_input.
