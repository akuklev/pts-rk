(** The first erased edge of the pass for a principal variable body.
    Both endpoints come from the joint Code relation. The input equation
    is a literal fired pass link, with arbitrary labels on the operator. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticSourceModelWitnesses ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticWitnessAssignments ArithmeticClauseAssignments.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace.
From ManuscriptPassPreservation Require FamilyStep Firing.
From ManuscriptPassSubstitution Require VariableErasure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Lemma variable G V R m H n i x (M:derives G(TypingProgram.model V R m H))(P:derives G(erases V H n(var i)x)):
 derives G(Eq(var i)x).
Proof.
 eapply(inspect_shape G V R m H n evar (fun _=>i) x _ M P).
 intros J f a mv N I O _;cbn [rename_formula];unfold var;rewrite ArithmeticArgumentPruning.unary_rename.
 exact(transitivity _ _ _ _ (symmetry _ _ _ I) O).
Qed.
Lemma abstraction G V R m H n A i x (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n(lam A(var i))x)):derives G(Eq(lam dummy(var i))x).
Proof.
 eapply(inspect_shape G V R m H n elam (fun k=>nth k [Zero;A;var i]Zero) x _ M P).
 intros J f a v N I O [C _];pose proof(v _ M)as mm;rewrite model_ren in mm.
 pose proof(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ I)as src.
 change(derives J(Eq(a 2)(rn f(var i))))in src;unfold var in src;rewrite ArithmeticArgumentPruning.unary_rename in src.
 pose(child:=transport_input _ _ _ _ _ _ _ _ (successor _ _ _ N) src (C 1 _ _ eq_refl)).
 pose proof(variable _ _ _ _ _ _ _ _ mm child)as b.
 cbn [rename_formula];unfold lam,var;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply transitivity;[|exact O];apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact b].
Qed.
Definition open_redex G V R m H n A i u x Z (M:derives G(TypingProgram.model V R m H))(P:derives G(erases V H n(ap(lam A(var i))u)x))
 (use:forall J f,moves G J f->forall w,derives J(erases(rn f V)(rn f H)(rn f n)(rn f u)w)->
   derives J(Eq(ap(lam dummy(var(rn f i)))w)(rn f x))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect_shape G V R m H n eapp (fun k=>nth k [Zero;lam A(var i);u]Zero)x _ M P).
 intros J f a v N I O [C _];pose proof(v _ M)as mm;rewrite model_ren in mm.
 pose proof(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ I)as l.
 change(derives J(Eq(a 1)(rn f(lam A(var i)))))in l;unfold lam,var in l;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in l.
 pose proof(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ I)as r.
 pose(left:=transport_input _ _ _ _ _ _ _ _ N l (C 0 _ _ eq_refl)).
 apply(use J f v (a 4));[exact(transport_input _ _ _ _ _ _ _ _ N r (C 1 _ _ eq_refl))|].
 eapply transitivity;[|exact O];apply ArithmeticBinaryConstructors.binary_equal;[eapply abstraction;[exact mm|exact left]|apply eq_reflexivity].
Qed.
Record redex:=parameters {width:term;history:term;service:term;raw:term;seed:term;source:term;
 depth:term;domain:term;index:term;operand:term;subject:term;before:term}.
Definition act f p:=parameters(f(width p))(f(history p))(f(service p))(f(raw p))(f(seed p))(f(source p))
 (f(depth p))(f(domain p))(f(index p))(f(operand p))(f(subject p))(f(before p)).
Definition setup p:=And(TypingProgram.model(width p)(raw p)(Succ(service p))(history p))
 (And(model(service p)(raw p)(Succ(service p)))(And(model(seed p)(source p)(Succ(seed p)))
 (And(Le(Workspace.price(service p))(width p))(And(Le(seed p)(service p))
 (And(Le(ArithmeticRawSubstitutionModelSyntax.target(seed p))(service p))
 (And(sc(seed p)(source p)(depth p)(before p))
 (erases(width p)(history p)(depth p)(ap(lam(domain p)(var(index p)))(operand p))(before p)))))))).
Definition entry p w z:=And(erases(width p)(history p)(depth p)(operand p)w)
 (And(erases(width p)(history p)(depth p)(subject p)z)(fact(history p)(Succ(width p))Context
 [depth p;FamilyStep.beta dummy(var(index p))w;before p;z])).
Definition result p:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (service p)(entry(act(up 2)p)(Var 1)(Var 0)).
Definition full_sub p:=fact(raw p)(Succ(service p)) Substitute[Zero;operand p;var(index p);subject p].
Lemma setup_ren p f:rename_formula f(setup p)=setup(act(rn f)p).
Proof. unfold setup,Workspace.price,ap,lam,var;cbn [rename_formula];rewrite model_ren,!model_rename,
 ArithmeticTermTowerBounds.iterate_rename,ArithmeticRawSubstitutionModelSyntax.target_rename,sc_ren,erases_ren,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma entry_ren p w z f:rename_formula f(entry p w z)=entry(act(rn f)p)(rn f w)(rn f z).
Proof. unfold entry,FamilyStep.beta,var;cbn [rename_formula];rewrite !erases_ren,fact_rename;cbn [map];
 repeat first[rewrite ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticCallSyntax.pair_rename];reflexivity. Qed.
Lemma entry_sub p w z f:subst_formula f(entry p w z)=entry(act(subst_term f)p)(subst_term f w)(subst_term f z).
Proof. unfold entry,FamilyStep.beta,var,erases;cbn [subst_formula];rewrite !fact_subst;cbn [map];
 repeat first[rewrite ArithmeticTypedVariable.unary_subst|rewrite ArithmeticCallSyntax.pair_subst];reflexivity. Qed.
Lemma result_ren p f:rename_formula f(result p)=result(act(rn f)p).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,entry_ren.
 f_equal;f_equal;destruct p;unfold act;cbn [width history service raw seed source depth domain index operand subject before];
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma sub_ren p f:rename_formula f(full_sub p)=full_sub(act(rn f)p).
Proof. unfold full_sub,var;rewrite fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma pack G p w z (W:derives G(Le w(service p)))(Z:derives G(Le z(service p)))(P:derives G(entry p w z)):derives G(result p).
Proof.
 pose(a:=fun i:nat=>match i with 0=>z|_=>w end).
 eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ a);[intros [|j] _;[exact Z|exact W]|].
 rewrite entry_sub. replace(act (subst_term(ArithmeticLocalAssignments.assign 2 a))(act(up 2)p))with p.
 - exact P.
 - destruct p;unfold act;cbn [width history service raw seed source depth domain index operand subject before];rewrite !ArithmeticLocalAssignments.assign_up;reflexivity.
Qed.

Definition frame p w:=VariableErasure.parameters(width p)(history p)(service p)(raw p)(depth p) dummy (index p)(operand p)w(subject p).
Lemma known G p w (S:derives G(setup p))(U:derives G(full_sub p))(E:derives G(erases(width p)(history p)(depth p)(operand p)w))
 (X:derives G(Eq(ap(lam dummy(var(index p)))w)(before p))):derives G(result p).
Proof.
 pose(q:=frame p w).
 pose(mt:=and_left _ _ _ S). pose(s1:=and_right _ _ _ S).
 pose(mr:=and_left _ _ _ s1). pose(s2:=and_right _ _ _ s1).
 pose(ms:=and_left _ _ _ s2). pose(s3:=and_right _ _ _ s2).
 pose(price:=and_left _ _ _ s3). pose(s4:=and_right _ _ _ s3).
 pose(incl:=and_left _ _ _ s4). pose(s5:=and_right _ _ _ s4).
 pose(target:=and_left _ _ _ s5). pose(s6:=and_right _ _ _ s5).
 assert(scoped:derives G(sc(seed p)(source p)(depth p)(ap(lam dummy(var(index p)))w))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [depth p;before p]);[|exact(and_left _ _ _ s6)].
   split;[apply eq_reflexivity|split;[apply symmetry,X|exact tt]]. }
 pose proof(ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (seed p)(source p)(depth p)(lam dummy(var(index p)))w ms scoped)as sides.
 pose proof(and_right _ _ _ sides)as sw.
 pose proof(ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode (seed p)(source p)(depth p) dummy(var(index p))
  ms (and_left _ _ _ sides))as lam_scopes.
 pose proof(and_left _ _ _ lam_scopes)as sd;pose proof(and_right _ _ _ lam_scopes)as sb.
 pose(send:=fun n t (F:derives G(sc(seed p)(source p)n t))=>ArithmeticModelCarrier.original_fact
  G (seed p)(service p)(source p)(raw p) Scope [n;t] incl ms mr F).
 assert(common:derives G(VariableErasure.common q)).
 { apply and_intro;[exact mr|apply and_intro;[exact mt|apply and_intro;[exact price|]]]. apply and_intro;[exact E|apply and_intro;[exact U|]].
   apply and_intro;[exact(send _ _ sd)|apply and_intro;[exact(send _ _ sb)|exact(send _ _ sw)]]. }
 pose proof(VariableErasure.generate G q (seed p)(source p) common ms target sw sb)as generated.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact generated].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G (service p) A);
   pose(terms:=here J A)end.
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
 eapply(pack _ _ (up 1 w)(Var 0));[exact(m _ (Workspace.field _ _ _ _ _ 1 (send _ _ sw)))|
 apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia|].
 apply and_intro;[pose proof(m _ E)as ew;rewrite erases_ren in ew;exact ew|apply and_intro;[exact(and_left _ _ _ terms)|]].
 pose proof(m _ X)as equal;cbn [rename_formula] in equal;unfold ap,lam,var in equal;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in equal.
 eapply(ArithmeticFactTransport.transport _ _ _ _ [up 1(depth p);FamilyStep.beta dummy(var(up 1(index p)))(up 1 w);
  ap(lam dummy(var(up 1(index p))))(up 1 w);Var 0]);[|exact(and_right _ _ _ terms)].
 repeat split;first[apply eq_reflexivity|exact equal|exact tt].
Qed.
Theorem from_substitution G p (S:derives G(setup p))(U:derives G(full_sub p)):derives G(result p).
Proof.
 eapply(open_redex G (width p)(raw p)(Succ(service p))(history p)(depth p)(domain p)(index p)(operand p)(before p) _
  ltac:(pick S) ltac:(pick S)).
 intros J f m w E X;rewrite result_ren;pose proof(m _ S)as s;rewrite setup_ren in s.
 pose proof(m _ U)as u;rewrite sub_ren in u;exact(known J (act(rn f)p)w s u E X).
Qed.
Definition firing p V H d tag b v y:=link V H d (lam(domain p)(var(index p)))(lam tag b)(operand p)v(subject p)y(Succ Zero).
Theorem from_link G p V H d tag b v y (S:derives G(setup p))(M:derives G(table V(service p)(raw p)H))
 (P:derives G(firing p V H d tag b v y)):derives G(result p).
Proof.
 eapply(from_substitution _ _ S). exact(and_left _ _ _ (Firing.fired G V (service p)(raw p) H d
  (domain p)(var(index p))tag b (operand p)v(subject p)y M P)).
Qed.
Definition parameters_at:=parameters (Var 18)(Var 17)(Var 16)(Var 15)(Var 14)(Var 13)(Var 12)(Var 11)(Var 10)(Var 9)(Var 8)(Var 7).
Definition sentence:=let p:=parameters_at in ArithmeticQuantifierBlocks.alls 19
 (Imp(setup p)(Imp(table(Var 6)(service p)(raw p)(Var 5))
 (Imp(firing p(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0))(result p)))).
Theorem uniform:derives [] sentence.
Proof. do 19 apply all_intro;do 3 apply imp_intro;eapply from_link;[apply under,under,here|apply under,here|apply here]. Qed.
Print Assumptions uniform.
