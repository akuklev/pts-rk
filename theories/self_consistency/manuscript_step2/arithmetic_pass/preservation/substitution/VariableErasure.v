(** Erasure of a fired variable body. Generate the erased substitution
    from scopes, then identify its endpoint with the erasure of the actual
    full output. The written contextual edge uses the same raw beta rule
    as every other conversion in the six-rule table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticScopeViews
 ArithmeticSubstitutionVariableValues ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax ArithmeticModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticSortedLookupExtension ArithmeticQuantifierBlocks ArithmeticCallSyntax ArithmeticTypedVariable
 ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews PassRows BetaRows Workspace.
From ManuscriptPassPreservation Require VariableOutput EquationStorage FamilyStep Firing.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation subst0 R W u t x:=(fact R(Succ W) Substitute[Zero;u;t;x]).
Local Abbreviation er H V n u v:=(fact H(Succ V) Code[n;u;v]).
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Record frame:=parameters {width:term; history:term; service:term; raw:term; depth:term; annotation:term;
 index:term; operand:term; erased:term; subject:term}.
Definition act f p:=parameters(f(width p))(f(history p))(f(service p))(f(raw p))(f(depth p))(f(annotation p))
 (f(index p))(f(operand p))(f(erased p))(f(subject p)).
Definition term_body p:=var(index p).
Definition edge p z:=fact(history p)(Succ(width p)) Context [depth p;FamilyStep.beta(annotation p)(term_body p)(erased p);
 binary TApp(binary TLam(annotation p)(term_body p))(erased p);z].
Definition entry p z:=And(er(history p)(width p)(depth p)(subject p)z)(edge p z).
Definition packet p:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (service p)(entry(act(up 1)p)(Var 0)).
Definition common p:=And(model(service p)(raw p)(Succ(service p)))
 (And(TypingProgram.model(width p)(raw p)(Succ(service p))(history p))
 (And(Le(Workspace.price(service p))(width p))
 (And(er(history p)(width p)(depth p)(operand p)(erased p))
 (And(subst0 (raw p)(service p)(operand p)(term_body p)(subject p))
 (And(sc(service p)(raw p)(depth p)(annotation p))
 (And(sc(service p)(raw p)(Succ(depth p))(term_body p))(sc(service p)(raw p)(depth p)(erased p)))))))).
Lemma common_ren p f:rename_formula f(common p)=common(act(rn f)p).
Proof. unfold common,Workspace.price,term_body,var;cbn [rename_formula];rewrite model_rename,model_ren,
 ArithmeticTermTowerBounds.iterate_rename,!fact_rename,!sc_ren;cbn [map];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma entry_ren p z f:rename_formula f(entry p z)=entry(act(rn f)p)(rn f z).
Proof. unfold entry,edge,FamilyStep.beta,term_body,var;cbn [rename_formula];rewrite !fact_rename;cbn [map];
 repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticCallSyntax.pair_rename];reflexivity. Qed.
Lemma entry_sub p z f:subst_formula f(entry p z)=entry(act(subst_term f)p)(subst_term f z).
Proof. unfold entry,edge,FamilyStep.beta,term_body,var;cbn [subst_formula];rewrite !fact_subst;cbn [map];
 repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|rewrite ArithmeticCallSyntax.pair_subst];reflexivity. Qed.
Lemma packet_ren p f:rename_formula f(packet p)=packet(act(rn f)p).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,entry_ren.
 f_equal;f_equal;destruct p;unfold act;cbn [width history service raw depth annotation index operand erased subject];
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G p z (B:derives G(Le z(service p)))(P:derives G(entry p z)):derives G(packet p).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>z));[intros;exact B|].
 rewrite entry_sub. replace(act (subst_term(ArithmeticLocalAssignments.assign 1(fun _=>z)))(act(up 1)p))with p.
 - exact P.
 - destruct p;unfold act;cbn [width history service raw depth annotation index operand erased subject];rewrite !ArithmeticLocalAssignments.assign_up;reflexivity.
Qed.
Lemma written G p z (C:derives G(common p))(Z:derives G(subst0(raw p)(service p)(erased p)(term_body p)z)):
 derives G(edge p z).
Proof.
 pose(a:=fun i=>nth i [depth p;annotation p;term_body p;erased p;z]Zero).
 assert(S:Workspace.small G a(service p)).
 { assert(A:derives G(sc(service p)(raw p)(depth p)(annotation p)))by(pick C).
   intros [|[|[|[|[|j]]]]];unfold a;cbn [nth];
   first[exact(Workspace.field _ _ _ _ _ 0 A)|exact(Workspace.field _ _ _ _ _ 1 A)|
   exact(Workspace.field _ _ _ _ _ 1 Z)|exact(Workspace.field _ _ _ _ _ 2 Z)|exact(Workspace.field _ _ _ _ _ 3 Z)|destruct j;apply ArithmeticOrderDeductions.zero]. }
 apply(fst(EquationStorage.store G (width p)(raw p)(Succ(service p))(history p)(service p) EquationProgram.contract a
  ltac:(pick C) S ltac:(pick C) (eq_reflexivity _ Zero)
  ltac:(do 3 (apply and_intro;[pick C|]);apply and_intro;[exact Z|apply eq_reflexivity]))).
Qed.
Lemma variable_row G p j i (C:derives G(common p))(N:derives G(fact(raw p)(Succ(service p))Natural[j;i]))
 (I:derives G(Le(Succ i)(depth p))):derives G(er(history p)(width p)(depth p)(var j)(var j)).
Proof.
 pose(a:=fun k=>nth k [depth p;j;i]Zero).
 assert(S:Workspace.small G a (service p)).
 { assert(A:derives G(sc(service p)(raw p)(depth p)(annotation p)))by(pick C).
   intros [|[|[|k]]];unfold a;cbn [nth];first[exact(Workspace.field _ _ _ _ _ 0 A)|exact(Workspace.field _ _ _ _ _ 0 N)|
    exact(Workspace.field _ _ _ _ _ 1 N)|destruct k;apply ArithmeticOrderDeductions.zero]. }
 eapply(TypingRows.install _ _ _ _ _ erase_var a);[pick C| |apply eq_reflexivity|apply and_intro;[exact N|apply eq_reflexivity]|exact I|].
 - intros k _;eapply ArithmeticOrderDeductions.transitive;[apply S|eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticTermTowerBounds.increasing|pick C]].
 - pose proof(Workspace.pay G (invoke Code[Var 0;var(Var 1);var(Var 1)]) a (service p) ltac:(vm_compute;lia) S)as paid.
   rewrite ArithmeticCallSyntax.invoke_subst in paid;unfold var in paid;cbn [map] in paid;rewrite !ArithmeticTypedVariable.unary_subst in paid.
   eapply ArithmeticOrderDeductions.transitive;[exact paid|pick C].
Qed.

Lemma selected G p z (C:derives G(common p))(Z:derives G(subst0(raw p)(service p)(erased p)(term_body p)z))
 (N:derives G(fact(raw p)(Succ(service p)) Natural[index p;Zero])):
 derives G(er(history p)(width p)(depth p)(subject p)z).
Proof.
 pose proof(ArithmeticSubstitutionVariableValues.selected_value G (service p)(raw p) Zero (operand p)(index p)(subject p) ltac:(pick C) N ltac:(pick C))as x.
 pose proof(ArithmeticSubstitutionVariableValues.selected_value G (service p)(raw p) Zero (erased p)(index p)z ltac:(pick C) N Z)as y.
 eapply(ArithmeticFactTransport.transport _ _ _ _ [depth p;operand p;erased p]);[|pick C].
 repeat split;first[apply eq_reflexivity|apply symmetry;assumption|exact tt].
Qed.
Lemma positive G p i z (C:derives G(common p))(Z:derives G(subst0(raw p)(service p)(erased p)(term_body p)z))
 (N:derives G(fact(raw p)(Succ(service p)) Natural[index p;Succ i])):
 derives G(er(history p)(width p)(depth p)(subject p)z).
Proof.
 pose proof(ArithmeticScopeViews.variable_bound G (service p)(raw p)(Succ(depth p))(index p)(Succ i) ltac:(pick C) ltac:(pick C) N)as guard0.
 pose proof(ArithmeticDiscreteOrder.reflects _ _ _ guard0)as guard.
 eapply(VariableOutput.predecessor G (service p)(raw p)(operand p)(index p)i(subject p) _ ltac:(pick C) N ltac:(pick C)).
 intros J f mv j N' X;rewrite fact_rename.
 pose proof(mv _ C)as c;rewrite common_ren in c.
 pose proof(mv _ Z)as sub;rewrite fact_rename in sub;cbn [map] in sub;unfold term_body,var in sub;rewrite ArithmeticArgumentPruning.unary_rename in sub.
 pose proof(mv _ N)as nn;rewrite fact_rename in nn.
 pose proof(ArithmeticSubstitutionVariableValues.above_value J (rn f(service p))(rn f(raw p)) Zero (rn f(erased p))(rn f(index p))(rn f i)j(rn f z)
  ltac:(pick c) nn N' (ArithmeticOrderDeductions.zero _ _) sub)as Y.
 pose proof(variable_row J (act(rn f)p)j(rn f i)c N' (mv _ guard))as E.
 eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f(depth p);var j;var j]);[|exact E].
 repeat split;first[apply eq_reflexivity|exact X|apply symmetry;exact Y|exact tt].
Qed.
Lemma decoded G p i z (C:derives G(common p))(Z:derives G(subst0(raw p)(service p)(erased p)(term_body p)z))
 (N:derives G(fact(raw p)(Succ(service p)) Natural[index p;i])): derives G(er(history p)(width p)(depth p)(subject p)z).
Proof.
 eapply(ArithmeticSortedLookupExtension.split_index G i);[intros J f v e|intros J f j v e].
 all:rewrite fact_rename;pose proof(v _ C)as c;rewrite common_ren in c;pose proof(v _ N)as nn;rewrite fact_rename in nn;
 pose proof(v _ Z)as sub;rewrite fact_rename in sub;cbn [map] in sub;unfold term_body,var in sub;rewrite ArithmeticArgumentPruning.unary_rename in sub.
 - apply(selected _ _ _ c sub);eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f(index p);rn f i]);[|exact nn].
   split;[apply eq_reflexivity|split;[exact e|exact tt]].
 - eapply(positive _ _ j _ c sub);eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f(index p);rn f i]);[|exact nn].
   split;[apply eq_reflexivity|split;[exact e|exact tt]].
Qed.
Lemma endpoint G p z (C:derives G(common p))(Z:derives G(subst0(raw p)(service p)(erased p)(term_body p)z)):derives G(entry p z).
Proof.
 apply and_intro;[|exact(written _ _ _ C Z)].
 eapply(RawViews.open_scope G (service p)(raw p)(Succ(depth p))(term_body p) _ ltac:(pick C) ltac:(pick C)).
 intros J f m q a i e n;unfold term_body,var in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 destruct q;try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact e];discriminate].
 rewrite fact_rename;pose proof(m _ C)as c;rewrite common_ren in c.
 pose proof(m _ Z)as sub;rewrite fact_rename in sub;cbn [map] in sub;unfold term_body,var in sub;rewrite ArithmeticArgumentPruning.unary_rename in sub.
 eapply(decoded _ _ i _ c sub);eapply(ArithmeticFactTransport.transport _ _ _ _ [a;i]);[|exact n].
 split;[exact(ArithmeticTreeDeductions.unary_injective _ _ _ _ e)|split;[apply eq_reflexivity|exact tt]].
Qed.
Theorem generate G p B S (C:derives G(common p))(M:derives G(model B S (Succ B)))
 (F:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)(service p)))
 (U:derives G(sc B S(depth p)(erased p)))(T:derives G(sc B S(Succ(depth p))(term_body p))):derives G(packet p).
Proof.
 eapply ex_elim;[exact(ArithmeticExistingRawSubstitution.construct G B S (service p)(raw p)(depth p) Zero (erased p)(term_body p)
  M ltac:(pick C) F U T (ArithmeticOrderDeductions.zero _ _))|].
 unfold shift_formula;rewrite packet_ren.
 match goal with |-derives (?A::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 pose proof(m _ C)as c;rewrite common_ren in c. eapply(pack _ _ (Var 0));[eapply and_left,here|].
 apply(endpoint _ _ _ c). unfold term_body,var;cbn [act index].
 match goal with |-derives (?A::?J) _=>pose proof(and_right _ _ _ (here J A))as sub end.
 unfold shift_term,term_body,var in sub;rewrite ArithmeticArgumentPruning.unary_rename in sub;exact sub.
Qed.
